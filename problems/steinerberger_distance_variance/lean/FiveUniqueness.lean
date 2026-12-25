module

public import problems.steinerberger_distance_variance.lean.FiveGlobal

@[expose] public section

noncomputable section
namespace DistanceVariance.FiveRatio
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments
open scoped ENNReal Pointwise
def numerator (q:ℝ) :=
  10*((1-q^11)/11-q^5*(1-q^6)/6)
  +20/7*((1-q^11)/11-q^7*(1-q^4)/4)
  -10/63*((1-q^11)/11-q^9*(1-q^2)/2)

lemma baseVar_identity {q:ℝ} (hq:0≤q) (h1:q<1) :
    10/7*(1-q^7)/(1-q^5)-(numerator q/(1-q^5)^2)^2=baseVar q := by
  have ha:=posA hq
  have hQ:0<1-q^5:=posQ hq h1
  unfold baseVar
  field_simp [hQ.ne',ha.ne']
  unfold numerator P A
  ring

lemma radius_determined {r b c:ℝ} (hr:0<r) (h1:r<1) (hb:0<b) (hc:0<c)
    (h:volume (band (E:=E) (b*r) b)=volume (band (E:=E) (c*r) c)) : b=c := by
  have H := congrArg ENNReal.toReal h
  change (volume:Measure E).real (band (b*r) b)=(volume:Measure E).real (band (c*r) c) at H
  have hb':b*r≤b:=by nlinarith [mul_le_mul_of_nonneg_left h1.le hb.le]
  have hc':c*r≤c:=by nlinarith [mul_le_mul_of_nonneg_left h1.le hc.le]
  rw [band_mass volume _ _ (mul_pos hb hr).le hb',band_mass volume _ _ (mul_pos hc hr).le hc',
    show dimension E=5 from finrank_euclideanSpace_fin,mul_pow,mul_pow] at H
  have hq:0<1-r^5:=posQ hr.le h1
  have H':b^5-c^5=0:= by
    have hh : unitvol (volume:Measure E)*((1-r^5)*(b^5-c^5))=0 := by linarith only [H]
    have hh' := (mul_eq_zero.mp hh).resolve_left (unitvol_pos volume).ne'
    exact (mul_eq_zero.mp hh').resolve_left hq.ne'
  exact (pow_left_inj₀ hb.le hc.le (by decide : (5:ℕ)≠0)).mp (sub_eq_zero.mp H')

/-- The isolated radius-ratio theorem literally implies uniqueness modulo translations
and null sets at equal volume. The width is not an extra parameter at prescribed volume. -/
theorem uniqueness_of_ratio {r:ℝ} (hr:0<r) (h1:r<1)
    (shape:∀ S:Set E, IsLebesgueMinimizer S → ∃ z:E,∃ R:ℝ,0<R ∧
       translateDomain S z =ᵐ[volume] band (R*r) R)
    {S T:Set E} (hS:IsLebesgueMinimizer S) (hT:IsLebesgueMinimizer T)
    (hST:volume S=volume T) :
    ∃ z:E, translateDomain S z =ᵐ[volume] T := by
  obtain ⟨z,b,hb,hbS⟩:=shape S hS
  obtain ⟨w,c,hc,hcT⟩:=shape T hT
  have hband: volume (band (E:=E) (b*r) b)=volume (band (E:=E) (c*r) c):=calc
    _=volume (translateDomain S z) := (measure_congr hbS).symm
    _=volume (translateDomain T w) := (translate_volume S z).trans (hST.trans (translate_volume T w).symm)
    _=_ := measure_congr hcT
  have hbc:=radius_determined hr h1 hb hc hband
  subst c
  have comp (A:Set E) (x y:E): translateDomain (translateDomain A x) y=translateDomain A (x+y):=by
    simp only [translateDomain,image_image,add_assoc]
  have H:=translateDomain_ae_congr_haar _ _ (-w) (hbS.trans hcT.symm)
  rw [comp,comp,add_neg_cancel] at H
  simpa [translateDomain] using (show ∃ u:E,translateDomain S u =ᵐ[volume] translateDomain T 0 from ⟨z+-w,H⟩)

end DistanceVariance.FiveRatio
#print axioms DistanceVariance.FiveRatio.baseVar_identity
#print axioms DistanceVariance.FiveRatio.uniqueness_of_ratio
