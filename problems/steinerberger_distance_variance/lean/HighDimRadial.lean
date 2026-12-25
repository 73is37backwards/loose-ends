module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 1000000
noncomputable section
namespace DistanceVariance.HighDimRadial
open Real MeasureTheory intervalIntegral Set

def Z (L : ℝ) : ℝ := 1-Real.exp (-L)
theorem Z_pos {L : ℝ} (h : 0<L) : 0<Z L := by
  dsimp [Z]; have := Real.exp_lt_exp.mpr (show -L<0 by linarith); simpa using this

theorem exp_neg_int (L : ℝ) : (∫ t in (0:ℝ)..L, Real.exp (-t))= Z L := by
  have hh : ∀ t∈uIcc (0:ℝ) L, HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t := by
    intro t ht
    convert (((hasDerivAt_id t).neg.exp).neg) using 1
    · rfl
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).intervalIntegrable _ _)]
  simp [Z]; ring

theorem exp_mul_t_int (L : ℝ) :
    (∫ t in (0:ℝ)..L, t*Real.exp (-t))=1-(L+1)*Real.exp (-L) := by
  have hh : ∀ t∈uIcc (0:ℝ) L, HasDerivAt (fun t => -(t+1)*Real.exp (-t)) (t*Real.exp (-t)) t := by
    intro t ht
    have d := (((hasDerivAt_id t).add_const 1).neg.mul ((hasDerivAt_id t).neg.exp))
    convert d using 1
    · rfl
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh ((by fun_prop : Continuous (fun t : ℝ => t*Real.exp (-t))).intervalIntegrable _ _)]
  simp; ring

theorem exp_mul_t_sq_int (L : ℝ) :
    (∫ t in (0:ℝ)..L, t^2*Real.exp (-t))=2-(L^2+2*L+2)*Real.exp (-L) := by
  have hh : ∀ t∈uIcc (0:ℝ) L, HasDerivAt (fun t => -(t^2+2*t+2)*Real.exp (-t)) (t^2*Real.exp (-t)) t := by
    intro t ht
    have d := ((((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 2)).add_const 2).neg.mul ((hasDerivAt_id t).neg.exp)
    convert d using 1
    · rfl
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh ((by fun_prop : Continuous (fun t : ℝ => t^2*Real.exp (-t))).intervalIntegrable _ _)]
  simp; ring

def moment (L : ℝ) (k : ℕ) := (∫ t in (0:ℝ)..L, t^k*Real.exp (-t))/Z L

theorem mean_formula {L : ℝ} (h : 0<L) :
    moment L 1 = 1-L/(Real.exp L-1) := by
  have he : Real.exp L-1≠0 := by
    have := Real.exp_lt_exp.mpr h; rw [Real.exp_zero] at this; linarith
  have hz := (Z_pos h).ne'
  simp only [moment,pow_one,exp_mul_t_int]
  dsimp [Z] at hz ⊢
  rw [Real.exp_neg] at hz ⊢
  field_simp [Real.exp_ne_zero,he,hz]
  ring

theorem variance_formula {L : ℝ} (h : 0<L) :
    moment L 2-(moment L 1)^2 = 1-L^2*Real.exp L/(Real.exp L-1)^2 := by
  have he : Real.exp L-1≠0 := by
    have := Real.exp_lt_exp.mpr h; rw [Real.exp_zero] at this; linarith
  have hz := (Z_pos h).ne'
  rw [mean_formula h]
  simp only [moment,exp_mul_t_sq_int]
  dsimp [Z] at hz ⊢
  rw [Real.exp_neg] at hz ⊢
  field_simp [Real.exp_ne_zero,he,hz]
  ring

/-- Uniform radial moments of all polynomial orders: elementary integral majorants
for the exponential law, including a half-rate exponential weight. -/
theorem exp_moment_bound (k : ℕ) (t : ℝ) (ht : 0≤t) :
    t^k * Real.exp (-t) ≤ (2:ℝ)^k * (k.factorial:ℝ) * Real.exp (-t/2) := by
  have h := Real.pow_div_factorial_le_exp (t/2) (by positivity) k
  have hf : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp := (div_le_iff₀ hf).mp h
  rw [div_pow] at hp
  have hp' := (div_le_iff₀ (show 0<(2:ℝ)^k by positivity)).mp hp
  have hm := mul_le_mul_of_nonneg_right hp' (Real.exp_pos (-t)).le
  rw [show -t/2 = t/2 + -t by ring,Real.exp_add]
  convert hm using 1; ring

theorem exp_neg_mul_int (L c : ℝ) (hc : 0<c) :
    (∫ t in (0:ℝ)..L, Real.exp (-c*t))=(1-Real.exp (-c*L))/c := by
  let F : ℝ→ℝ := fun t => -Real.exp (-c*t)/c
  have hh : ∀ t∈uIcc (0:ℝ) L, HasDerivAt F (Real.exp (-c*t)) t := by
    intro t ht
    have d := (((((hasDerivAt_id t).const_mul (-c)).exp).neg).div_const c)
    convert d using 1
    · rfl
    · simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-c*t))).intervalIntegrable _ _)]
  dsimp [F]; simp; ring

theorem weighted_point_bound (t r : ℝ) (k : ℕ) (ht : 0≤t) (hr : r≤1/2) :
    t^k*Real.exp (r*t)*Real.exp (-t) ≤ (4:ℝ)^k*(k.factorial:ℝ)*Real.exp (-t/4) := by
  have hf : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have he := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (t/4) (by positivity) k)
  rw [div_pow] at he
  have he' := (div_le_iff₀ (show 0<(4:ℝ)^k by positivity)).mp he
  have h1 := mul_le_mul_of_nonneg_right he' (Real.exp_pos (r*t-t)).le
  have h2 : t/4+(r*t-t)≤ -t/4 := by nlinarith
  calc
    _ = t^k*Real.exp (r*t-t) := by rw [Real.exp_sub,Real.exp_neg]; ring
    _ ≤ _ := h1
    _ = (4:ℝ)^k*(k.factorial:ℝ)*Real.exp (t/4+(r*t-t)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity)

theorem weighted_moment_bound {δ L r : ℝ} (hδ : 0<δ) (hL : δ≤L) (hr : r≤1/2) (k : ℕ) :
    (∫ t in (0:ℝ)..L, t^k*Real.exp (r*t)*Real.exp (-t))/Z L ≤
      (4:ℝ)^(k+1)*(k.factorial:ℝ)/Z δ := by
  have hl : 0<L := hδ.trans_le hL
  have hZ : 0<Z L := Z_pos hl
  have hd : 0<Z δ := Z_pos hδ
  have hZL : Z δ≤Z L := by dsimp [Z]; have := Real.exp_le_exp.mpr (neg_le_neg hL); linarith
  have hi := intervalIntegral.integral_mono_on (μ := volume) hl.le
    ((show Continuous (fun t : ℝ => t^k*Real.exp (r*t)*Real.exp (-t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => (4:ℝ)^k*(k.factorial:ℝ)*Real.exp (-t/4)) by fun_prop).intervalIntegrable _ _)
    (fun t ht => weighted_point_bound t r k ht.1 hr)
  have he : (∫ t in (0:ℝ)..L, Real.exp (-t/4))≤4 := by
    have hh := exp_neg_mul_int L (1/4) (by norm_num)
    have hrewrite : (fun t : ℝ => Real.exp (-t/4)) = (fun t : ℝ => Real.exp (-(1/4)*t)) := by
      funext t; congr 1; ring
    change (∫ t in (0:ℝ)..L, (fun t : ℝ => Real.exp (-t/4)) t) ≤ 4
    rw [hrewrite,hh]
    have := Real.exp_pos (-(1/4)*L)
    linarith
  have hfin : (∫ t in (0:ℝ)..L, t^k*Real.exp (r*t)*Real.exp (-t))≤(4:ℝ)^(k+1)*(k.factorial:ℝ) := by
    rw [intervalIntegral.integral_const_mul] at hi
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(4:ℝ)^k*(k.factorial:ℝ) by positivity)]
  exact (div_le_div_of_nonneg_right hfin hZ.le).trans (div_le_div_of_nonneg_left (by positivity) hd hZL)

#print axioms weighted_moment_bound
#print axioms exp_neg_int
#print axioms mean_formula
#print axioms variance_formula
#print axioms exp_moment_bound
end DistanceVariance.HighDimRadial
