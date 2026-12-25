module

public import problems.fu_li_reverse_rogozin.lean.BoundLC
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The nonnegative part above a positive level. -/
def levelPart (g:ℝ→ℝ) (M:ℝ) (x:ℝ) : ℝ := max (g x-M) 0

private theorem geom_sub_lower {X Y M t:ℝ} (hM:0<M) (hx:M<X) (hy:M<Y) (ht:0<t) (ht1:t<1) :
    (X-M)^(1-t)*(Y-M)^t+M ≤ X^(1-t)*Y^t := by
  have hX:0<X := hM.trans hx
  have hY:0<Y := hM.trans hy
  have hA := Real.geom_mean_le_arith_mean2_weighted (show 0≤1-t by linarith) ht.le
      (div_nonneg (sub_nonneg.mpr hx.le) hX.le) (div_nonneg (sub_nonneg.mpr hy.le) hY.le) (by linarith)
  have hB := Real.geom_mean_le_arith_mean2_weighted (show 0≤1-t by linarith) ht.le
      (div_nonneg hM.le hX.le) (div_nonneg hM.le hY.le) (by linarith)
  have hrw : (1-t)*((X-M)/X)+t*((Y-M)/Y)+((1-t)*(M/X)+t*(M/Y))=1 := by
    field_simp [hX.ne',hY.ne']; ring
  have hsum : ((X-M)/X)^(1-t)*((Y-M)/Y)^t+(M/X)^(1-t)*(M/Y)^t≤1 := (add_le_add hA hB).trans_eq hrw
  have hP:0<X^(1-t)*Y^t := mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hY _)
  have hmul := mul_le_mul_of_nonneg_right hsum hP.le
  rw [Real.div_rpow (sub_nonneg.mpr hx.le) hX.le,Real.div_rpow (sub_nonneg.mpr hy.le) hY.le,
    Real.div_rpow hM.le hX.le,Real.div_rpow hM.le hY.le,add_mul,one_mul] at hmul
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_cancel₀ _ hP.ne',div_mul_cancel₀ _ hP.ne',
    ←Real.rpow_add hM,show 1-t+t=1 by ring,Real.rpow_one] at hmul
  exact hmul

/-- Subtracting a positive level and clipping to zero preserves log-concavity. -/
theorem levelPart_lc {g:ℝ→ℝ} (_hg:∀x,0≤g x) (hLC:LogConcave g) {M:ℝ} (hM:0<M) :
    LogConcave (levelPart g M) := by
  intro x y t ht ht1
  by_cases hx:M<g x
  · by_cases hy:M<g y
    · rw [levelPart,max_eq_left (sub_nonneg.mpr hx.le),levelPart,max_eq_left (sub_nonneg.mpr hy.le)]
      have H := (geom_sub_lower hM hx hy ht ht1).trans (hLC x y t ht ht1)
      exact (le_sub_iff_add_le.mpr H).trans (le_max_left _ _)
    · have hzero : levelPart g M y=0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))
      rw [hzero,Real.zero_rpow ht.ne',mul_zero]
      exact le_max_right _ _
  · have hzero : levelPart g M x=0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))
    rw [hzero,Real.zero_rpow (by linarith : 1-t≠0),zero_mul]
    exact le_max_right _ _

/-- The positive level is an interval (endpoints may or may not belong to it).
 Its left and right exterior tails lie on the appropriate monotone sides. -/
theorem mode_level_interval (g:ModeDensity) {M:ℝ} (hM:0<M) (hpos:M<g.M) :
    ∃ u w:ℝ, u≤g.m ∧ g.m≤w ∧
      (∀ y∈Ioo u w, M<g.f y) ∧
      (∀ y<u,g.f y≤M) ∧ (∀ y>w,g.f y≤M) := by
  let S : Set ℝ := {x | M<g.f x}
  have hm : g.m∈S := hpos
  have hne : S.Nonempty := ⟨g.m,hm⟩
  have hba : BddAbove S := by
    refine ⟨g.m+1/M,?_⟩
    intro x hx
    by_cases hxm:x≤g.m
    · exact hxm.trans (le_add_of_nonneg_right (by positivity))
    · have hmx:=le_of_not_ge hxm
      have hlo : ∀ t∈Icc g.m x,M≤g.f t := fun t ht=>
        (le_min hpos.le (le_of_lt hx)).trans (lc_quasiconcave g.nonneg g.lc ht.1 ht.2)
      have H:=lc_interval_mass_bound g.nonneg g.integrable g.normalized hmx hlo
      have HH : x-g.m≤1/M := (le_div_iff₀ hM).mpr (by nlinarith only [H])
      linarith
  have hbb : BddBelow S := by
    refine ⟨g.m-1/M,?_⟩
    intro x hx
    by_cases hmx:g.m≤x
    · exact (sub_le_self _ (by positivity : 0≤1/M)).trans hmx
    · have hxm:=le_of_not_ge hmx
      have hlo : ∀ t∈Icc x g.m,M≤g.f t := fun t ht=>
        (le_min (le_of_lt hx) hpos.le).trans (lc_quasiconcave g.nonneg g.lc ht.1 ht.2)
      have H:=lc_interval_mass_bound g.nonneg g.integrable g.normalized hxm hlo
      have HH : g.m-x≤1/M := (le_div_iff₀ hM).mpr (by nlinarith only [H])
      linarith
  refine ⟨sInf S,sSup S,csInf_le hbb hm,le_csSup hba hm,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hne hy.1
    obtain ⟨z,hz,hyz⟩ := exists_lt_of_lt_csSup hne hy.2
    exact (lt_min hx hz).trans_le (lc_quasiconcave g.nonneg g.lc hxy.le hyz.le)
  · intro y hy
    by_contra! h
    exact (not_lt_of_ge (csInf_le hbb (show y∈S from h))) hy
  · intro y hy
    by_contra! h
    exact (not_lt_of_ge (le_csSup hba (show y∈S from h))) hy

/-- The affine-rescaled positive level is log-concave, positive inside the
level interval and bounded/integrable on the compact normalized interval. -/
theorem affine_level_lc {g:ℝ→ℝ} (hg:∀x,0≤g x) (hLC:LogConcave g) {M:ℝ} (hM:0<M)
    (u s:ℝ) : LogConcave (fun y=>levelPart g M (u+s*y)) := by
  intro x y t ht ht1
  have H := levelPart_lc hg hLC hM (u+s*x) (u+s*y) t ht ht1
  rw [show (1-t)*(u+s*x)+t*(u+s*y)=u+s*((1-t)*x+t*y) by ring] at H
  exact H

#print axioms levelPart_lc
#print axioms mode_level_interval
#print axioms affine_level_lc
end ReverseRogozin.Heterogeneous
