module

public import problems.fu_li_reverse_rogozin.lean.EndpointSplit
public import problems.fu_li_reverse_rogozin.lean.WeightedSplit

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

/-- The endpoint replacement, with the normalized weighted split as the only
separately proved interface. All integrals are of actual densities and the
conclusion is intrinsic measure domination. -/
theorem al_endpoint_transfer_of_split (hsplit:WeightedSplitHyp) (g:ModeDensity) {a b C:ℝ}
    (ha:0≤a) (hb:0≤b) (hab:0<a+b) (hC:0≤C)
    (hdom:densityMeasure g.f ∗ alLaw a b≤ENNReal.ofReal C • volume) :
    densityMeasure g.f ∗ signedGammaLaw 0 (a+b)≤ENNReal.ofReal C • volume ∨
    densityMeasure g.f ∗ signedGammaLaw 0 (-(a+b))≤ENNReal.ofReal C • volume := by
  by_cases ha0:a=0
  · subst a; right; simpa only [zero_add,alLaw_right] using hdom
  by_cases hb0:b=0
  · subst b; left; simpa only [add_zero,alLaw_left] using hdom
  have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  let s := a+b
  have hs : 0<s := hab
  rw [← alLaw_left s,← alLaw_right s]
  by_contra! hboth
  obtain ⟨hl,hr⟩ := hboth
  rw [al_kernel_domination_iff g hs.le le_rfl (by simpa using hs) hC] at hl
  rw [al_kernel_domination_iff g le_rfl hs.le (by simpa using hs) hC] at hr
  push Not at hl hr
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  let M := (C+min (kernel g.f (alLaw s 0) x) (kernel g.f (alLaw 0 s) y))/2
  have hMC : C<M := by dsimp [M]; linarith [lt_min hx hy]
  have hM : 0<M := hC.trans_lt hMC
  have hxM : M<kernel g.f (alLaw s 0) x := by dsimp [M]; linarith [min_le_left (kernel g.f (alLaw s 0) x) (kernel g.f (alLaw 0 s) y)]
  have hyM : M<kernel g.f (alLaw 0 s) y := by dsimp [M]; linarith [min_le_right (kernel g.f (alLaw s 0) x) (kernel g.f (alLaw 0 s) y)]
  have hMmode : M<g.M := by
    let _ := al_probability s 0
    exact hxM.trans_le (kernel_le_mode g (alLaw s 0) x)
  obtain ⟨u,w,hu,hw,hpos,hlow,hhigh⟩ := mode_level_interval g hM hMmode
  have huw : u≤w := hu.trans hw
  have hPast : 0<past g M s x := by
    have H := kernel_al_left g M hs x
    have H' : 0<Real.exp (-x/s)*past g M s x := H ▸ mul_pos hs (sub_pos.mpr hxM)
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp H'
  have hFuture : 0<future g M s y := by
    have H := kernel_al_right g M hs y
    have H' : 0<Real.exp (y/s)*future g M s y := H ▸ mul_pos hs (sub_pos.mpr hyM)
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp H'
  have hPw := past_positive_at_right g hM.le hs huw hpos hlow hhigh hPast
  have hFu := future_positive_at_left g hM.le hs huw hpos hlow hhigh hFuture
  have huw' : u<w := by
    rcases huw.eq_or_lt with he|hlt
    · exfalso
      rw [← he,leftTail_identity g M u hs] at hPw
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Real.exp_pos _).le)
        (leftTailNorm_nonneg g hs hlow))) hPw
    · exact hlt
  have hLp : leftTailNorm g M u s<leftPrefix g M s u w := by
    rw [past_prefix_identity g hM.le hs huw le_rfl hpos] at hPw
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hs (Real.exp_pos _))).mp hPw)
  have hRp : rightTailNorm g M w s<rightPrefix g M s w u := by
    rw [future_prefix_identity g hM.le hs le_rfl huw hpos] at hFu
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hs (Real.exp_pos _))).mp hFu)
  obtain ⟨z,hz,hLz,hRz⟩ := weighted_split_actual hsplit g hM huw' ha' hb' hpos
  have hLt : leftTailNorm g M u a<leftPrefix g M a u z :=
    (leftTailNorm_mono g hM.le hu ha (by dsimp [s]; linarith)).trans_lt (hLp.trans_le hLz)
  have hRt : rightTailNorm g M w b<rightPrefix g M b w z :=
    (rightTailNorm_mono g hM.le hw hb (by dsimp [s]; linarith)).trans_lt (hRp.trans_le hRz)
  have hPz : 0<past g M a z := by
    rw [past_prefix_identity g hM.le ha' hz.1.le hz.2.le hpos]
    exact mul_pos (mul_pos ha' (Real.exp_pos _)) (sub_pos.mpr hLt)
  have hFz : 0<future g M b z := by
    rw [future_prefix_identity g hM.le hb' hz.1.le hz.2.le hpos]
    exact mul_pos (mul_pos hb' (Real.exp_pos _)) (sub_pos.mpr hRt)
  have H := kernel_al_both g hM.le ha' hb' z
  have H' : 0<s*(kernel g.f (alLaw a b) z-M) := H.symm ▸ add_pos (mul_pos (Real.exp_pos _) hPz) (mul_pos (Real.exp_pos _) hFz)
  have hzM : M<kernel g.f (alLaw a b) z := sub_pos.mp ((mul_pos_iff_of_pos_left hs).mp H')
  have hbound := (al_kernel_domination_iff g ha hb hab hC).mp hdom z
  exact (not_lt_of_ge hbound) (hMC.trans hzM)

/-- Actual unconditional asymmetric-Laplace endpoint transfer. -/
theorem al_endpoint_transfer (g:ModeDensity) {a b C:ℝ}
    (ha:0≤a) (hb:0≤b) (hab:0<a+b) (hC:0≤C)
    (hdom:densityMeasure g.f ∗ alLaw a b≤ENNReal.ofReal C • volume) :
    densityMeasure g.f ∗ signedGammaLaw 0 (a+b)≤ENNReal.ofReal C • volume ∨
    densityMeasure g.f ∗ signedGammaLaw 0 (-(a+b))≤ENNReal.ofReal C • volume :=
  al_endpoint_transfer_of_split weighted_split g ha hb hab hC hdom

#print axioms al_endpoint_transfer_of_split
#print axioms al_endpoint_transfer
end ReverseRogozin.Heterogeneous
