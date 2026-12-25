module

public import problems.fu_li_reverse_rogozin.lean.ALCDF
public import problems.fu_li_reverse_rogozin.lean.SplitPeak

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Real

theorem exp_weighted {C:ℝ} (hC:0<C) (u v r:ℝ) :
    (C*Real.exp u)^(1-r)*(C*Real.exp v)^r =
      C*Real.exp ((1-r)*u+r*v) := by
  rw [Real.mul_rpow hC.le (Real.exp_pos _).le,Real.mul_rpow hC.le (Real.exp_pos _).le]
  rw [mul_mul_mul_comm,←Real.rpow_add hC,show 1-r+r=1 by ring,Real.rpow_one,
    ←Real.exp_mul,←Real.exp_mul,←Real.exp_add]
  congr 2
  ring

theorem signedGamma_zero_pos {c:ℝ} (hc:0<c) (x:ℝ) :
    signedGamma 0 c x=if 0≤x then (1/c)*Real.exp (-x/c) else 0 := by
  unfold signedGamma gamma
  rw [abs_of_pos hc]
  by_cases hx:0≤x
  · rw [ite_eq_left hx,ite_eq_left (div_nonneg hx hc.le)]
    norm_num
    rw [neg_div];ring
  · rw [ite_eq_right hx,ite_eq_right (not_le.mpr (div_neg_of_neg_of_pos (lt_of_not_ge hx) hc)),zero_div]

theorem signedGamma_zero_neg {c:ℝ} (hc:0<c) (x:ℝ) :
    signedGamma 0 (-c) x=if x≤0 then (1/c)*Real.exp (x/c) else 0 := by
  rw [signedGamma_neg 0 c x,signedGamma_zero_pos hc]
  simp

theorem signedGamma_zero_lc_pos {c:ℝ} (hc:0<c) : LogConcave (signedGamma 0 c) := by
  intro x y r hr hr1
  simp only [signedGamma_zero_pos hc]
  by_cases hx:0≤x <;> by_cases hy:0≤y
  · rw [ite_eq_left hx,ite_eq_left hy,ite_eq_left (by positivity : 0≤(1-r)*x+r*y),
        exp_weighted (one_div_pos.mpr hc)]
    have H : (1-r)*(-x/c)+r*(-y/c)=-((1-r)*x+r*y)/c := by ring
    rw [H]
  · rw [ite_eq_right hy,Real.zero_rpow hr.ne',mul_zero]
    split_ifs <;> positivity
  · rw [ite_eq_right hx,Real.zero_rpow (sub_pos.mpr hr1).ne',zero_mul]
    split_ifs <;> positivity
  · rw [ite_eq_right hx,Real.zero_rpow (sub_pos.mpr hr1).ne',zero_mul]
    split_ifs <;> positivity

theorem signedGamma_zero_lc_neg {c:ℝ} (hc:0<c) : LogConcave (signedGamma 0 (-c)) := by
  intro x y r hr hr1
  simp only [signedGamma_neg]
  have H := signedGamma_zero_lc_pos hc (-x) (-y) r hr hr1
  convert H using 2 ; ring

theorem alDensity_both_pos {a b:ℝ} (ha:0<a) (hb:0<b) (x:ℝ) :
    alDensity a b x = (1/(a+b))*Real.exp (min (-x/a) (x/b)) := by
  unfold alDensity
  rw [ite_eq_right ha.ne',ite_eq_right hb.ne']
  by_cases hx:0≤x
  · rw [ite_eq_left hx,min_eq_left (by
      have H1: -x/a≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ha.le
      exact H1.trans (div_nonneg hx hb.le))]
    ring
  · have hx' : x≤0 := le_of_lt (lt_of_not_ge hx)
    rw [ite_eq_right hx,min_eq_right (by
      have H1 : x/b≤0:=div_nonpos_of_nonpos_of_nonneg hx' hb.le
      exact H1.trans (div_nonneg (neg_nonneg.mpr hx') ha.le))]
    ring

theorem alDensity_lc {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) : LogConcave (alDensity a b) := by
  by_cases ha0:a=0
  · subst a
    have H : alDensity 0 b=signedGamma 0 (-b) := by funext x; simp [alDensity]
    rw [H]
    exact signedGamma_zero_lc_neg (by linarith)
  · by_cases hb0:b=0
    · subst b
      have H : alDensity a 0=signedGamma 0 a := by funext x; simp [alDensity,ha0]
      rw [H]
      exact signedGamma_zero_lc_pos (by linarith)
    · have ha' := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
      intro x y r hr hr1
      simp only [alDensity_both_pos ha' hb']
      rw [exp_weighted (one_div_pos.mpr hab)]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (one_div_nonneg.mpr hab.le)
      apply le_min
      · have H1:=mul_le_mul_of_nonneg_left (min_le_left (-x/a) (x/b)) (sub_nonneg.mpr hr1.le)
        have H2:=mul_le_mul_of_nonneg_left (min_le_left (-y/a) (y/b)) hr.le
        calc
          _ ≤ (1-r)*(-x/a)+r*(-y/a) := add_le_add H1 H2
          _ = -((1-r)*x+r*y)/a := by ring
      · have H1:=mul_le_mul_of_nonneg_left (min_le_right (-x/a) (x/b)) (sub_nonneg.mpr hr1.le)
        have H2:=mul_le_mul_of_nonneg_left (min_le_right (-y/a) (y/b)) hr.le
        calc
          _ ≤ (1-r)*(x/b)+r*(y/b) := add_le_add H1 H2
          _ = ((1-r)*x+r*y)/b := by ring

theorem alDensity_at_zero {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    alDensity a b 0=1/(a+b) := by
  by_cases ha0:a=0
  · subst a
    have H:0<b:=by linarith
    simp [alDensity,signedGamma_zero_neg H]
  · by_cases hb0:b=0
    · subst b
      have H:0<a:=by linarith
      simp [alDensity,ha0,signedGamma_zero_pos H]
    · simp [alDensity,ha0,hb0]

theorem alDensity_mode {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) (x:ℝ) :
    alDensity a b x≤alDensity a b 0 := by
  rw [alDensity_at_zero ha hb hab]
  by_cases ha0:a=0
  · subst a
    have H:0<b:=by linarith
    simp only [alDensity,ite_true,signedGamma_zero_neg H,zero_add]
    split_ifs with h
    · exact mul_le_of_le_one_right (one_div_nonneg.mpr H.le)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg h H.le))
    · positivity
  · by_cases hb0:b=0
    · subst b
      have H:0<a:=by linarith
      simp only [alDensity,ite_eq_right ha0,ite_true,signedGamma_zero_pos H,add_zero]
      split_ifs with h
      · exact mul_le_of_le_one_right (one_div_nonneg.mpr H.le)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) H.le))
      · positivity
    · have ha' := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
      rw [alDensity_both_pos ha' hb']
      apply mul_le_of_le_one_right (one_div_nonneg.mpr hab.le)
      apply Real.exp_le_one_iff.mpr
      by_cases hx:0≤x
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ha)
      · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hb)

def alModeDensity {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) : ModeDensity where
  f:=alDensity a b
  integrable:=al_integrable ha hb hab
  measurable:=alDensity_measurable _ _
  nonneg:=alDensity_nonneg ha hb
  normalized:=al_integral ha hb hab
  lc:=alDensity_lc ha hb hab
  m:=0
  mode:=alDensity_mode ha hb hab

end ReverseRogozin
#print axioms ReverseRogozin.alModeDensity
