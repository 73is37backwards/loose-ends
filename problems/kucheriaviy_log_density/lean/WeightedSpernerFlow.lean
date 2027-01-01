module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset

def pref (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), a j

theorem pref_zero (a : ℕ → ℝ) : pref a 0 = a 0 := by simp [pref]

theorem pref_succ (a : ℕ → ℝ) (n : ℕ) :
    pref a (n+1) = pref a n + a (n+1) := by
  simp [pref, sum_range_succ]

theorem pref_pos {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    0 < pref a n := by
  rw [pref]
  exact sum_pos (fun i _ => ha i) ⟨0, by simp⟩

theorem ratio_antitone {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) :
    Antitone (fun i => a (i+1) / a i) := by
  apply antitone_nat_of_succ_le
  intro i
  apply (div_le_div_iff₀ (ha (i+1)) (ha i)).2
  simpa [pow_two, mul_comm] using hlc i

theorem shifted_cross {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) {j i : ℕ} (hji : j ≤ i) (d : ℕ) :
    a (i+d) * a j ≤ a i * a (j+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := ratio_antitone ha hlc (Nat.add_le_add_right hji d)
    have hcross := (div_le_div_iff₀ (ha (i+d)) (ha (j+d))).1 h
    apply le_of_mul_le_mul_right _ (ha (j+d))
    calc
      a (i+(d+1)) * a j * a (j+d)
          = (a (i+d+1) * a (j+d)) * a j := by
            rw [show i+(d+1)=i+d+1 by omega]; ring
      _ ≤ (a (j+d+1) * a (i+d)) * a j := mul_le_mul_of_nonneg_right hcross (ha j).le
      _ = a (j+d+1) * (a (i+d) * a j) := by ring
      _ ≤ a (j+d+1) * (a i * a (j+d)) := mul_le_mul_of_nonneg_left ih (ha (j+d+1)).le
      _ = a i * a (j+(d+1)) * a (j+d) := by
            rw [show j+(d+1)=j+d+1 by omega]; ring

/-- Prefix-sum cross inequality for positive log-concave sequences. -/
theorem pref_cross {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) {i n : ℕ} (hin : i ≤ n) :
    a (n+1) * pref a i ≤ a (i+1) * pref a n := by
  let d := n-i
  have hd : i+d=n := Nat.add_sub_of_le hin
  have hsum : ∑ j ∈ range (i+1), a (j+d) ≤ pref a n := by
    have hinj : Function.Injective (fun j : ℕ => j+d) := by intro x y h; change x+d=y+d at h; omega
    rw [← sum_image (f := a) (g := fun j : ℕ => j+d) (fun x _ y _ h => hinj h)]
    unfold pref
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      simp only [mem_range] at hj ⊢
      omega
    · intro x _ _
      exact (ha x).le
  unfold pref at *
  rw [mul_sum, mul_sum]
  calc
    ∑ j ∈ range (i+1), a (n+1) * a j
        ≤ ∑ j ∈ range (i+1), a (i+1) * a (j+d) := by
          apply sum_le_sum
          intro j hj
          simp only [mem_range] at hj
          have h := shifted_cross ha hlc (j:=j) (i:=i+1) (by omega) d
          simpa [show i+1+d=n+1 by omega] using h
    _ = a (i+1) * ∑ j ∈ range (i+1), a (j+d) := by rw [mul_sum]
    _ ≤ a (i+1) * ∑ j ∈ range (n+1), a j := mul_le_mul_of_nonneg_left hsum (ha (i+1)).le
    _ = ∑ j ∈ range (n+1), a (i+1) * a j := by rw [mul_sum]

theorem pref_logconcave {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) (n : ℕ) :
    pref a n * pref a (n+2) ≤ pref a (n+1)^2 := by
  have h := pref_cross ha hlc (i:=n) (n:=n+1) (by omega)
  rw [pref_succ a (n+1)]
  rw [pref_succ a n] at h ⊢
  nlinarith

def up (a : ℕ → ℝ) (n i : ℕ) : ℝ :=
  (1 / pref a n - 1 / pref a (n+1)) * pref a i

def stay (a : ℕ → ℝ) (n i : ℕ) : ℝ :=
  a i / pref a n - up a n i

theorem up_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (n i : ℕ) :
    0 ≤ up a n i := by
  unfold up
  apply mul_nonneg _ (pref_pos ha i).le
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (pref_pos ha n)
  rw [pref_succ]
  linarith [ha (n+1)]

theorem transport_le {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) {n i : ℕ} (hi : i ≤ n) :
    up a n i ≤ a i / pref a n := by
  have hp := pref_pos ha n
  have hq := pref_pos ha (n+1)
  have hc : a (n+1) * pref a i ≤ a i * pref a (n+1) := by
    cases i with
    | zero =>
      rw [pref_zero]
      have h := pref_pos ha n
      rw [pref_succ]
      nlinarith [mul_pos (ha 0) h]
    | succ i =>
      have h := pref_cross ha hlc (i:=i) (n:=n) (by omega)
      rw [pref_succ a i, pref_succ a n]
      nlinarith
  unfold up
  apply (le_div_iff₀ hp).2
  have he : (1 / pref a n - 1 / pref a (n+1)) * pref a i * pref a n =
      a (n+1) * pref a i / pref a (n+1) := by
    field_simp [hp.ne', hq.ne']
    rw [pref_succ a n]
    ring
  rw [he]
  exact (div_le_iff₀ hq).2 hc

theorem stay_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hlc : ∀ i, a i * a (i+2) ≤ a (i+1)^2) {n i : ℕ} (hi : i ≤ n) :
    0 ≤ stay a n i := sub_nonneg.mpr (transport_le ha hlc hi)

theorem stay_up (a : ℕ → ℝ) (n i : ℕ) :
    stay a n i + up a n i = a i / pref a n := by simp [stay]

theorem stay_zero (a : ℕ → ℝ) (n : ℕ) :
    stay a n 0 = a 0 / pref a (n+1) := by
  rw [stay, up, pref_zero]; ring

theorem stay_succ_up_prev (a : ℕ → ℝ) (n i : ℕ) :
    stay a n (i+1) + up a n i = a (i+1) / pref a (n+1) := by
  rw [stay, up, up, pref_succ a i]; ring

theorem up_last {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (n : ℕ) :
    up a n n = a (n+1) / pref a (n+1) := by
  unfold up
  have hp := (pref_pos ha n).ne'
  have hq := (pref_pos ha (n+1)).ne'
  field_simp [hp, hq]
  rw [pref_succ a n]
  ring

end
end Kucheriaviy.WeightedSperner
