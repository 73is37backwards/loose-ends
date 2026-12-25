module

public import problems.steinerberger_distance_variance.lean.HighDimExpectation
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Tactic

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimRadius
open Real MeasureTheory Set intervalIntegral HighDimRadial HighDimLaw
open scoped ENNReal

def outer (d : ℕ) (L : ℝ) : ℝ := Real.exp (-Real.log (Z L)/(d:ℝ))
def radius (d : ℕ) (L t : ℝ) : ℝ := outer d L*Real.exp (-t/(d:ℝ))
def inner (d : ℕ) (L : ℝ) := radius d L L

theorem outer_pos (d : ℕ) (L : ℝ) : 0<outer d L := Real.exp_pos _
theorem radius_pos (d : ℕ) (L t : ℝ) : 0<radius d L t := mul_pos (outer_pos d L) (Real.exp_pos _)
theorem inner_pos (d : ℕ) (L : ℝ) : 0< inner d L := radius_pos d L L

theorem radius_cont (d : ℕ) (L : ℝ) : Continuous (radius d L) := by unfold radius; fun_prop
theorem inner_lt_outer {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) : inner d L<outer d L := by
  dsimp [inner,radius]
  apply mul_lt_of_lt_one_right (outer_pos d L)
  rw [←Real.exp_zero]
  exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hl) (by exact_mod_cast hd))

theorem outer_pow {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) : (outer d L)^d=1/Z L := by
  dsimp [outer]
  rw [←Real.exp_nat_mul,show (d:ℝ)*(-Real.log (Z L)/(d:ℝ))= -Real.log (Z L) by field_simp [Nat.cast_ne_zero.mpr hd.ne']]
  rw [Real.exp_neg,Real.exp_log (Z_pos hl),one_div]

theorem radius_pow {d : ℕ} (hd : 0<d) (L t : ℝ) : (radius d L t)^d=(outer d L)^d*Real.exp (-t) := by
  dsimp [radius]
  rw [mul_pow,←Real.exp_nat_mul,show (d:ℝ)*(-t/(d:ℝ))= -t by field_simp [Nat.cast_ne_zero.mpr hd.ne']]

theorem shell_volume_power {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) :
    (outer d L)^d-(inner d L)^d=1 := by
  rw [show inner d L=radius d L L from rfl,radius_pow hd,outer_pow hd hl]
  have hZ := (Z_pos hl).ne'
  field_simp [hZ]
  unfold Z; ring

/-- Monotone substitution r=b exp(-t/d), valid for every real test function. -/
theorem radial_change_variable {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) (f : ℝ→ℝ) :
    (d:ℝ)*(∫ r in inner d L..outer d L, f r*r^(d-1))=
      (∫ t in (0:ℝ)..L, f (radius d L t)*Real.exp (-t))/Z L := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hder (t : ℝ) : HasDerivAt (radius d L) (-(radius d L t)/(d:ℝ)) t := by
    have H := (((hasDerivAt_id t).neg.div_const (d:ℝ)).exp.const_mul (outer d L))
    convert H using 1
    · rfl
    · change -(outer d L*Real.exp (-t/(d:ℝ)))/(d:ℝ)=outer d L*(Real.exp (-t/(d:ℝ))*(-1/(d:ℝ))); ring
  have H := integral_comp_mul_deriv_of_deriv_nonpos
    (radius_cont d L).continuousOn (fun t _=>hder t)
    (fun t _=>div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (radius_pos d L t).le) hd'.le)
    (g := fun r => f r*r^(d-1)) (a:=0) (b:=L)
  have he : radius d L 0=outer d L := by simp [radius]
  rw [he,show radius d L L=inner d L from rfl] at H
  have Hsym : (∫ r in outer d L..inner d L,f r*r^(d-1))=-(∫ r in inner d L..outer d L,f r*r^(d-1)) := intervalIntegral.integral_symm _ _
  rw [Hsym] at H
  have hh : (∫ t in (0:ℝ)..L, (f (radius d L t)*Real.exp (-t))* (-(1/(Z L*(d:ℝ))))) =
      ∫ t in (0:ℝ)..L, ((fun r => f r*r^(d-1)) ∘ radius d L) t * (-(radius d L t)/(d:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hn : d-1+1=d := Nat.sub_add_cancel hd
    have hp : (radius d L t)^(d-1)*radius d L t=(1/Z L)*Real.exp (-t) := by
      rw [←pow_succ,hn,radius_pow hd,outer_pow hd hl]
    simp only [Function.comp_apply]
    have hz := (Z_pos hl).ne'
    calc
      _ = -f (radius d L t)*((1/Z L)*Real.exp (-t))/(d:ℝ) := by field_simp [hd'.ne',hz]
      _ = _ := by rw [←hp]; ring
  rw [←hh,intervalIntegral.integral_mul_const] at H
  have hz := (Z_pos hl).ne'
  field_simp [hd'.ne',hz] at H ⊢
  linarith

def radiusDensity (d : ℕ) (L : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (inner d L) (outer d L))).withDensity
    (fun r => ENNReal.ofReal ((d:ℝ)*r^(d-1)))

theorem radiusDensity_integral {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) (f : ℝ→ℝ) :
    (∫ r,f r ∂radiusDensity d L) =
      (d:ℝ)*(∫ r in inner d L..outer d L, f r*r^(d-1)) := by
  rw [radiusDensity,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) f]
  rw [intervalIntegral.integral_of_le (inner_lt_outer hd hl).le,←MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=inner d L) (b:=outer d L))] with r hr
  have hr0 : 0≤r := (inner_pos d L).le.trans hr.1.le
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

theorem radiusDensity_prob {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) :
    IsProbabilityMeasure (radiusDensity d L) := by
  have H := radiusDensity_integral hd hl (fun _=> (1:ℝ))
  rw [radial_change_variable hd hl] at H
  simp only [one_mul] at H
  rw [exp_neg_int,div_self (Z_pos hl).ne',MeasureTheory.integral_const,smul_eq_mul,mul_one] at H
  exact isProbabilityMeasure_iff_real.mpr H

theorem radiusLaw_integral {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) (f : ℝ→ℝ) :
    (∫ r,f r ∂radiusDensity d L)=(∫ t,f (radius d L t) ∂radLaw L) := by
  rw [radiusDensity_integral hd hl,radial_change_variable hd hl,rad_integral hl]

/-- Equality of the concrete normalized power-radius law and the transported
truncated exponential law, not just a moment identity. -/
theorem radiusLaw_eq_map {d : ℕ} (hd : 0<d) {L : ℝ} (hl : 0<L) :
    radiusDensity d L=(radLaw L).map (radius d L) := by
  let _ : IsProbabilityMeasure (radLaw L) := rad_prob hl
  let _ : IsProbabilityMeasure (radiusDensity d L) := radiusDensity_prob hd hl
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [radiusLaw_integral hd hl,integral_map (radius_cont d L).measurable.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x:ℝ=>f x) ((radLaw L).map (radius d L)))]

/-- Every equal-volume positive-inner-radius annulus corresponds to one finite L. -/
theorem radius_parameters {d : ℕ} (hd : 0<d) {a b : ℝ} (ha : 0<a) (hab : a<b)
    (hvol : b^d-a^d=1) :
    ∃ L>0, inner d L=a ∧ outer d L=b := by
  let s := a^d
  let L := Real.log ((s+1)/s)
  have hs : 0<s := pow_pos ha _
  have hs1 : 1<(s+1)/s := (lt_div_iff₀ hs).mpr (by linarith)
  have hL : 0<L := Real.log_pos hs1
  have hratio : 0<(s+1)/s := zero_lt_one.trans hs1
  have he : Z L=1/(s+1) := by
    dsimp [Z,L]; rw [Real.exp_neg,Real.exp_log hratio]
    field_simp [hs.ne',show s+1≠0 by linarith]
    ring
  have hb : 0<b := ha.trans hab
  have hB : outer d L^d=b^d := by
    rw [outer_pow hd hL,he]
    rw [one_div_div,div_one]; dsimp [s]; linarith
  have hA := shell_volume_power hd hL
  rw [hB] at hA
  have hA' : inner d L^d=a^d := by linarith
  exact ⟨L,hL,(pow_left_inj₀ (inner_pos d L).le ha.le hd.ne').mp hA',
    (pow_left_inj₀ (outer_pos d L).le hb.le hd.ne').mp hB⟩

theorem profile_length_eq_log_ratio {d : ℕ} (hd : 0<d) (L : ℝ) :
    (d:ℝ)*Real.log (outer d L/inner d L)=L := by
  have hb : outer d L≠0 := (outer_pos d L).ne'
  have he : outer d L/inner d L=Real.exp (L/(d:ℝ)) := by
    unfold inner radius
    rw [show -L/(d:ℝ)=-(L/(d:ℝ)) by ring,Real.exp_neg]
    field_simp [hb,Real.exp_ne_zero]
  rw [he,Real.log_exp]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']

#print axioms radius_parameters
#print axioms radiusLaw_eq_map
#print axioms radial_change_variable
end DistanceVariance.HighDimRadius
