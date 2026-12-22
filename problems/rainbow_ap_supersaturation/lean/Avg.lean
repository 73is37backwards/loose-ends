module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace RainbowAmplification
open Finset
noncomputable def avg (L : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (∑ i ∈ range L, f (x+i)) / L

noncomputable def avgit (L : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k+1, f => avg L (avgit L k f)

def per (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x, f (x+m)=f x

lemma per_add_mul (m : ℕ) (f : ℕ → ℝ) (hp : per m f) (x t : ℕ) :
    f (x+m*t)=f x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc, hp, ih]

lemma sum_shift_period {m : ℕ} {f : ℕ → ℝ} (hp : per m f) (x : ℕ) :
    (∑ i ∈ range m, f (x+i)) = ∑ i ∈ range m, f i := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 := sum_range_succ (fun i => f (x+i)) m
    have h2 := sum_range_succ' (fun i => f (x+i)) m
    have he : (∑ i ∈ range m, f (x+1+i)) = ∑ i ∈ range m, f (x+(i+1)) := by
      apply sum_congr rfl
      intro i _
      congr 1
      omega
    rw [he]
    rw [hp] at h1
    simp only [Nat.add_zero] at h2
    rw [← ih]
    linarith

lemma sum_period_blocks {m : ℕ} {f : ℕ → ℝ} (hp : per m f) (hc : ∑ i ∈ range m, f i = 0)
    (x t : ℕ) : ∑ i ∈ range (m*t), f (x+i) = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    calc
      (∑ i ∈ range m, f (x+(m*t+i))) = ∑ i ∈ range m, f (x+m*t+i) := by
        apply sum_congr rfl; intro i _; congr 1; omega
      _ = ∑ i ∈ range m, f i := sum_shift_period hp _
      _ = 0 := hc

lemma avg_period {m L : ℕ} {f : ℕ → ℝ} (hp : per m f) :
    per m (avg L f) := by
  intro x
  unfold avg
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show x+m+i=x+i+m by omega, hp]

lemma avg_center {m L : ℕ} {f : ℕ → ℝ} (hp : per m f)
    (hc : ∑ i ∈ range m, f i = 0) : ∑ i ∈ range m, avg L f i = 0 := by
  unfold avg
  rw [←sum_div, sum_comm]
  have he : (∑ j ∈ range L, ∑ i ∈ range m, f (i+j)) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [show (∑ i ∈ range m, f (i+j)) = ∑ i ∈ range m, f (j+i) by
      apply sum_congr rfl; intro i _; rw [Nat.add_comm]]
    exact (sum_shift_period hp j).trans hc
  rw [he, zero_div]

lemma avg_contract {m L : ℕ} {f : ℕ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hp : per m f) (hc : ∑ i ∈ range m, f i = 0)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (x : ℕ) :
    |avg L f x| ≤ (m : ℝ) / L * C := by
  have hdiv : L = m*(L/m)+L%m := by
    calc
      L = L%m+m*(L/m) := (Nat.mod_add_div _ _).symm
      _ = _ := Nat.add_comm _ _
  have hrem := Nat.mod_lt L hm
  have hs : ∑ i ∈ range L, f (x+i) = ∑ i ∈ range (L%m), f (x+(m*(L/m)+i)) := by
    conv_lhs => rw [hdiv, sum_range_add, sum_period_blocks hp hc, zero_add]
  unfold avg
  rw [hs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (L:ℝ))]
  have hh : |∑ i ∈ range (L%m), f (x+(m*(L/m)+i))| ≤ (m:ℝ)*C := by
    calc
      _ ≤ ∑ i ∈ range (L%m), |f (x+(m*(L/m)+i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (L%m), C := sum_le_sum (fun i _ => hf _)
      _ = ((L%m : ℕ):ℝ)*C := by simp
      _ ≤ (m:ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hrem.le) hC
  apply (div_le_iff₀ (by exact_mod_cast hL : 0 < (L:ℝ))).mpr
  calc
    _ ≤ (m:ℝ)*C := hh
    _ = ((m:ℝ)/L*C)*L := by field_simp

lemma avgit_contract {m L : ℕ} {f : ℕ → ℝ} (hm : 0 < m) (hL : 0 < L)
    (hp : per m f) (hc : ∑ i ∈ range m, f i = 0)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (k : ℕ) :
    per m (avgit L k f) ∧ (∑ i ∈ range m, avgit L k f i = 0) ∧
    ∀ x, |avgit L k f x| ≤ ((m:ℝ)/L)^k*C := by
  induction k with
  | zero => simpa [avgit] using And.intro hp (And.intro hc hf)
  | succ k ih =>
    obtain ⟨hp',hc',hf'⟩ := ih
    refine ⟨avg_period hp',avg_center hp' hc',?_⟩
    intro x
    rw [avgit]
    exact (avg_contract hm hL hp' hc' _ (by positivity) hf' x).trans_eq (by rw [pow_succ]; ring)

end RainbowAmplification
