module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 1000000
noncomputable section
namespace SullivanMean
open Finset

/-- Positive inner summand with positive m and t. -/
def term (q t : ℕ) : ℝ := 1 / ((q:ℝ)*t*((q:ℝ)*t+1))
def inner (q : ℕ) : ℝ := ∑' i : ℕ, term q (i+1)
def outer (q : ℕ) : ℝ := (q.totient:ℝ)/(q:ℝ)^2 * inner q
def Cmean : ℝ := ∑' i : ℕ, outer (i+2)

theorem term_nonneg (q t : ℕ) : 0≤term q t := by unfold term; positivity

theorem telescope_bound (f g : ℕ→ℝ) (hg : ∀ i, 0≤g i)
    (h : ∀ i, f i≤g i-g (i+1)) (n : ℕ) :
    ∑ i∈range n,f i ≤ g 0 := by
  calc
    ∑ i∈range n,f i ≤ ∑ i∈range n,(g i-g (i+1)) :=
      sum_le_sum (fun i _=>h i)
    _ = g 0-g n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,ih]; ring
    _ ≤ g 0 := sub_le_self _ (hg n)

theorem telescope_summable (f g : ℕ→ℝ) (hf : ∀ i, 0≤f i) (hg : ∀ i, 0≤g i)
    (h : ∀ i, f i≤g i-g (i+1)) : Summable f :=
  summable_of_sum_range_le hf (telescope_bound f g hg h)

theorem telescope_tsum_bound (f g : ℕ→ℝ) (hf : ∀ i, 0≤f i) (hg : ∀ i, 0≤g i)
    (h : ∀ i, f i≤g i-g (i+1)) : ∑' i, f i ≤ g 0 :=
  Real.tsum_le_of_sum_range_le hf (telescope_bound f g hg h)

theorem inner_telescopes (q T i : ℕ) (hq : 0<q) (hT : 0<T) :
    term q (i+T+1) ≤ 1/((q:ℝ)^2*(i+T))-1/((q:ℝ)^2*(i+1+T)) := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have htr : (0:ℝ)<T := by exact_mod_cast hT
  let z : ℝ := (i:ℝ)+T
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : 0<z+1 := by positivity
  have hden : 0<(q:ℝ)*(z+1)*((q:ℝ)*(z+1)+1) := by positivity
  have hden' : 0<(q:ℝ)^2*z*(z+1) := by positivity
  have hdenle : (q:ℝ)^2*z*(z+1)≤(q:ℝ)*(z+1)*((q:ℝ)*(z+1)+1) := by
    have hh : (q:ℝ)*z ≤ (q:ℝ)*(z+1)+1 := by linarith
    calc
      (q:ℝ)^2*z*(z+1) = ((q:ℝ)*(z+1))*((q:ℝ)*z) := by ring
      _ ≤ ((q:ℝ)*(z+1))*((q:ℝ)*(z+1)+1) := mul_le_mul_of_nonneg_left hh (by positivity)
  have heq : 1/((q:ℝ)^2*z)-1/((q:ℝ)^2*(z+1))=1/((q:ℝ)^2*z*(z+1)) := by
    field_simp
    ring
  unfold term
  push_cast
  change 1/((q:ℝ)*(z+1)*((q:ℝ)*(z+1)+1)) ≤ 1/((q:ℝ)^2*z)-1/((q:ℝ)^2*((i:ℝ)+1+T))
  rw [show (i:ℝ)+1+T=z+1 by dsimp [z];ring,heq]
  exact one_div_le_one_div_of_le hden' hdenle

theorem inner_tail (q T : ℕ) (hq : 0<q) (hT : 0<T) :
    ∑' i : ℕ, term q (T+i+1) ≤ 1/((q:ℝ)^2*T) := by
  have h := telescope_tsum_bound (fun i=>term q (i+T+1))
    (fun i=>1/((q:ℝ)^2*((i:ℝ)+T))) (fun i=>term_nonneg _ _) (fun _=>by positivity)
    (fun i=>by simpa only [Nat.cast_add,Nat.cast_one] using inner_telescopes q T i hq hT)
  have hh : (fun i : ℕ=>term q (T+i+1))=(fun i=>term q (i+T+1)) := by
    funext i; rw [Nat.add_comm T i]
  rw [hh]
  simpa only [Nat.cast_zero,zero_add] using h

theorem inner_summable (q : ℕ) (hq : 0<q) : Summable (fun i : ℕ=>term q (i+1)) := by
  apply (summable_nat_add_iff 1).mp
  exact telescope_summable (fun i=>term q (i+1+1))
    (fun i=>1/((q:ℝ)^2*((i:ℝ)+1))) (fun i=>term_nonneg _ _) (fun _=>by positivity)
    (fun i=>by simpa using inner_telescopes q 1 i hq (by decide))

theorem inner_upper (q T : ℕ) (hq : 0<q) (hT : 0<T) :
    inner q ≤ (∑ i∈range T, term q (i+1)) + 1/((q:ℝ)^2*T) := by
  unfold inner
  rw [← (inner_summable q hq).sum_add_tsum_nat_add T]
  have hh : (fun i : ℕ=>term q (i+T+1))=(fun i=>term q (T+i+1)) := by
    funext i; rw [Nat.add_comm T i]
  rw [hh]
  exact add_le_add (le_refl _) (inner_tail q T hq hT)

theorem inner_coarse (q : ℕ) (hq : 0<q) : inner q≤2/(q:ℝ)^2 := by
  have h := inner_upper q 1 hq (by decide)
  simp only [sum_range_one,zero_add,Nat.cast_one,mul_one] at h
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hh : term q 1≤1/(q:ℝ)^2 := by
    unfold term
    simp only [Nat.cast_one,mul_one]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  calc
    inner q ≤ term q 1+1/(q:ℝ)^2 := h
    _ ≤ 1/(q:ℝ)^2+1/(q:ℝ)^2 := add_le_add hh (le_refl _)
    _ = 2/(q:ℝ)^2 := by ring

theorem outer_nonneg (q : ℕ) : 0≤outer q := by
  unfold outer inner
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _=>term_nonneg _ _))

theorem outer_coarse (q : ℕ) (hq : 0<q) : outer q≤2/(q:ℝ)^3 := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hphi : (q.totient:ℝ)≤q := by exact_mod_cast Nat.totient_le q
  unfold outer
  calc
    (q.totient:ℝ)/(q:ℝ)^2*inner q ≤ (q.totient:ℝ)/(q:ℝ)^2*(2/(q:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (inner_coarse q hq) (by positivity)
    _ ≤ (q:ℝ)/(q:ℝ)^2*(2/(q:ℝ)^2) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hphi (by positivity)) (by positivity)
    _ = 2/(q:ℝ)^3 := by field_simp

theorem outer_telescopes (Q i : ℕ) (hQ : 0<Q) :
    outer (i+Q+1) ≤ 1/((i:ℝ)+Q)^2-1/((i:ℝ)+1+Q)^2 := by
  apply (outer_coarse _ (by omega)).trans
  push_cast
  let z : ℝ := (i:ℝ)+Q
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : 0<z+1 := by positivity
  rw [show (i:ℝ)+1+Q=z+1 by dsimp [z];ring]
  change 2/(z+1)^3 ≤ 1/z^2-1/(z+1)^2
  field_simp
  nlinarith

theorem outer_tail (Q : ℕ) (hQ : 0<Q) :
    ∑' i : ℕ, outer (Q+i+1) ≤ 1/(Q:ℝ)^2 := by
  have h := telescope_tsum_bound (fun i=>outer (i+Q+1))
    (fun i=>1/((i:ℝ)+Q)^2) (fun i=>outer_nonneg _)
    (fun _=>by positivity) (fun i=>by simpa only [Nat.cast_add,Nat.cast_one] using outer_telescopes Q i hQ)
  have hh : (fun i : ℕ=>outer (Q+i+1))=(fun i=>outer (i+Q+1)) := by
    funext i; rw [Nat.add_comm Q i]
  rw [hh]
  simpa only [Nat.cast_zero,zero_add] using h

theorem outer_summable : Summable (fun i : ℕ=>outer (i+2)) := by
  exact telescope_summable (fun i=>outer (i+2)) (fun i=>1/((i:ℝ)+1)^2)
    (fun _=>outer_nonneg _) (fun _=>by positivity)
    (fun i=>by
      have h := outer_telescopes 1 i (by decide)
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_assoc,show 1+1=2 by decide] using h)

theorem Cmean_upper (Q T : ℕ) (hQ : 2≤Q) (hT : 0<T) :
    Cmean ≤ (∑ i∈range (Q-1), ((i+2).totient:ℝ)/((i+2:ℕ):ℝ)^2 *
      ((∑ j∈range T, term (i+2) (j+1)) + 1/(((i+2:ℕ):ℝ)^2*T))) + 1/(Q:ℝ)^2 := by
  unfold Cmean
  rw [← outer_summable.sum_add_tsum_nat_add (Q-1)]
  have htail : ∑' i : ℕ, outer (i+(Q-1)+2) ≤ 1/(Q:ℝ)^2 := by
    simp only [show ∀ i : ℕ, i+(Q-1)+2=Q+i+1 from fun i=>by omega]
    exact outer_tail Q (by omega)
  apply add_le_add _ htail
  apply sum_le_sum
  intro i _
  unfold outer
  exact mul_le_mul_of_nonneg_left (inner_upper (i+2) T (by omega) hT) (by positivity)

end SullivanMean
