module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimAngular
open MeasureTheory Set

theorem sqrt_even_remainder (x : ℝ) (hx : |x|≤1) :
    0 ≤ (1-x^2/8-5*x^4/128) - (Real.sqrt (1-x)+Real.sqrt (1+x))/2 ∧
    (1-x^2/8-5*x^4/128) - (Real.sqrt (1-x)+Real.sqrt (1+x))/2 ≤ x^6 := by
  let y := x^2
  have hy : 0≤y := sq_nonneg x
  have hy1 : y≤1 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    dsimp [y]; nlinarith [mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)]
  let s := Real.sqrt (1-y)
  let q := (Real.sqrt (1-x)+Real.sqrt (1+x))/2
  let u := 1-y/2-y^2/8
  let p := 1-y/8-5*y^2/128
  have hy2 : y^2≤y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hy3 : y^3≤y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1)]
  have hy4 : y^4≤y^3 := by nlinarith [mul_nonneg (pow_nonneg hy 3) (sub_nonneg.mpr hy1)]
  have hus : 3/8≤u := by dsimp [u]; linarith
  have hps : 3/4≤p := by dsimp [p]; linarith
  have hs : 0≤s := Real.sqrt_nonneg _
  have hq : 0≤q := by dsimp [q]; positivity
  have hss : s^2=1-y := Real.sq_sqrt (sub_nonneg.mpr hy1)
  have hqq : q^2=(1+s)/2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    dsimp [q]
    have hm : Real.sqrt (1-x) * Real.sqrt (1+x)=s := by
      rw [←Real.sqrt_mul (by linarith : 0≤1-x)]
      congr 1; dsimp [s,y]; ring
    nlinarith [Real.sq_sqrt (show 0≤1-x by linarith),
      Real.sq_sqrt (show 0≤1+x by linarith)]
  have hdiffU : u^2-s^2=y^3/8+y^4/64 := by rw [hss]; dsimp [u]; ring
  have hUs : s≤u := by
    by_contra hn
    have := sq_lt_sq' (show -s<u by linarith) (lt_of_not_ge hn)
    nlinarith [pow_nonneg hy 3,pow_nonneg hy 4]
  have hUsBound : u-s≤3*y^3/8 := by
    have hh := mul_le_mul_of_nonneg_left (show 3/8≤u+s by linarith) (sub_nonneg.mpr hUs)
    nlinarith
  have hdiffP : p^2-q^2=(u-s)/2+5*y^3/512+25*y^4/16384 := by
    rw [hqq]
    dsimp [p,u]; ring
  have hPq : q≤p := by
    by_contra hn
    have := sq_lt_sq' (show -q<p by linarith) (lt_of_not_ge hn)
    nlinarith [pow_nonneg hy 3,pow_nonneg hy 4]
  have hBound : p-q≤y^3 := by
    have := mul_le_mul_of_nonneg_left (show 3/4≤p+q by linarith) (sub_nonneg.mpr hPq)
    nlinarith
  constructor
  · have eq : p=1-x^2/8-5*x^4/128 := by dsimp [p,y]; ring
    rw [←eq]; exact sub_nonneg.mpr hPq
  · have hh : y^3=x^6 := by dsimp [y]; ring
    have eq : p=1-x^2/8-5*x^4/128 := by dsimp [p,y]; ring
    rw [←hh,←eq]; exact hBound

/-- Uniform in every c≥1, including the angular endpoint z=±1. -/
theorem angular_scaled (c z : ℝ) (hc : 1≤c) (hz : |z|≤1) :
    let p := 1 - z^2/(8*c^2)-5*z^4/(128*c^4)
    0 ≤ p - (Real.sqrt (c-z)+Real.sqrt (c+z))/(2*Real.sqrt c) ∧
    p - (Real.sqrt (c-z)+Real.sqrt (c+z))/(2*Real.sqrt c) ≤ z^6/c^6 := by
  have hp : 0<c := by linarith
  have hzc : |z/c|≤1 := by rw [abs_div,abs_of_pos hp,div_le_one hp]; linarith
  have h := sqrt_even_remainder (z/c) hzc
  have hm : Real.sqrt (c-z) = Real.sqrt c * Real.sqrt (1-z/c) := by
    rw [←Real.sqrt_mul hp.le]; congr 1; field_simp
  have hn : Real.sqrt (c+z) = Real.sqrt c * Real.sqrt (1+z/c) := by
    rw [←Real.sqrt_mul hp.le]; congr 1; field_simp
  have hs : Real.sqrt c≠0 := (Real.sqrt_pos.mpr hp).ne'
  simp only [hm,hn,←mul_add,mul_comm (2:ℝ),mul_div_mul_left _ _ hs,div_pow] at *
  convert h using 2 <;> ring

theorem power_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ z ∂ν, |z|≤1) (k : ℕ) :
    Integrable (fun z : ℝ => z^k) ν := by
  apply Integrable.of_bound (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^k) ν) 1
  filter_upwards [hs] with z hz
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hz

/-- Integrated uniform remainder for any symmetric angular law on [-1,1].
The expectation may be taken in any dimension once the three even moments are known. -/
theorem angular_expectation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ z ∂ν, |z|≤1) (c : ℝ) (hc : 1≤c)
    (hSym : (∫ z, Real.sqrt (c-z) ∂ν) = ∫ z, Real.sqrt (c+z) ∂ν) :
    let p := 1 - (∫ z, z^2 ∂ν)/(8*c^2)-5*(∫ z, z^4 ∂ν)/(128*c^4)
    0 ≤ p - (∫ z, Real.sqrt (c-z) ∂ν)/Real.sqrt c ∧
    p - (∫ z, Real.sqrt (c-z) ∂ν)/Real.sqrt c ≤ (∫ z, z^6 ∂ν)/c^6 := by
  have hc' : 0<c := by linarith
  let P : ℝ→ℝ := fun z => 1-z^2/(8*c^2)-5*z^4/(128*c^4)
  let H : ℝ→ℝ := fun z => (Real.sqrt (c-z)+Real.sqrt (c+z))/(2*Real.sqrt c)
  let R : ℝ→ℝ := fun z => z^6/c^6
  have i2 := power_integrable ν hs 2
  have i4 := power_integrable ν hs 4
  have i6 := power_integrable ν hs 6
  have iP : Integrable P ν := ((integrable_const 1).sub (i2.div_const _)).sub ((i4.const_mul _).div_const _)
  have iR : Integrable R ν := i6.div_const _
  have iHpm (b : Bool) : Integrable (fun z => Real.sqrt (c+(if b then z else -z))) ν := by
    refine Integrable.of_bound (by cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> fun_prop) (Real.sqrt (c+1)) ?_
    filter_upwards [hs] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    cases b <;> simp <;> linarith
  have iHm : Integrable (fun z => Real.sqrt (c-z)) ν := by simpa [sub_eq_add_neg] using iHpm false
  have iHp : Integrable (fun z => Real.sqrt (c+z)) ν := by simpa using iHpm true
  have iH : Integrable H ν := (iHm.add iHp).div_const _
  have iE : Integrable (fun z => P z-H z) ν := iP.sub iH
  have h := hs.mono (fun z hz => angular_scaled c z hc hz)
  have h0 := integral_nonneg_of_ae (h.mono fun z hz => hz.1)
  have h1 := integral_mono_ae iE iR (h.mono fun z hz => hz.2)
  have eP : (∫ z, P z ∂ν) = 1-(∫ z,z^2 ∂ν)/(8*c^2)-5*(∫ z,z^4 ∂ν)/(128*c^4) := by
    have I : Integrable (fun z : ℝ => 1-z^2/(8*c^2)) ν := (integrable_const 1).sub (i2.div_const _)
    have J : Integrable (fun z : ℝ => 5*z^4/(128*c^4)) ν := (i4.const_mul _).div_const _
    rw [show (∫ z, P z ∂ν) = (∫ z, 1-z^2/(8*c^2) ∂ν)-(∫ z,5*z^4/(128*c^4) ∂ν) from integral_sub I J]
    rw [show (∫ z : ℝ, 1-z^2/(8*c^2) ∂ν) = (∫ _ : ℝ, (1:ℝ) ∂ν)-(∫ z : ℝ,z^2/(8*c^2) ∂ν) from integral_sub (integrable_const 1) (i2.div_const _)]
    simp [integral_div,integral_const_mul]
  have eH : (∫ z, H z ∂ν) = (∫ z,Real.sqrt (c-z) ∂ν)/Real.sqrt c := by
    simp only [H,integral_div,integral_add iHm iHp,←hSym]
    ring
  have eR : (∫ z,R z ∂ν)=(∫ z,z^6 ∂ν)/c^6 := by simp [R,integral_div]
  change 0 ≤ ∫ z, P z-H z ∂ν at h0
  rw [integral_sub iP iH,eP,eH] at h0 h1
  rw [eR] at h1
  exact ⟨h0,h1⟩

#print axioms angular_expectation
#print axioms sqrt_even_remainder
#print axioms angular_scaled
end DistanceVariance.HighDimAngular
