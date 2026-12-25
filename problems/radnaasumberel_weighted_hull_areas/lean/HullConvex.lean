module

public import problems.radnaasumberel_weighted_hull_areas.lean.GeometryStep
public import problems.radnaasumberel_weighted_hull_areas.lean.StrictApproxGeometry

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Pointwise
namespace Radnaasumberel

def horizontalSlice (K:Set P) (y:ℝ) : Set ℝ := {x | (x,y)∈K}

lemma horizontalSlice_compact {K:Set P} (hK:IsCompact K) (y:ℝ) :
    IsCompact (horizontalSlice K y) := by
  have he:horizontalSlice K y = Prod.fst '' (K∩Prod.snd ⁻¹' {y}) := by
    ext x;constructor
    · intro hx;exact ⟨(x,y),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change v=y at hv
      subst v;exact hu
  rw [he]
  exact (hK.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst

lemma horizontalSlice_convex {K:Set P} (hK:Convex ℝ K) (y:ℝ) :
    Convex ℝ (horizontalSlice K y) := by
  intro u hu v hv a b ha hb hab
  have H:=hK hu hv ha hb hab
  change (a*u+b*v,a*y+b*y)∈K at H
  rw [←add_mul,hab,one_mul] at H
  exact H

lemma compact_convex_eq_Icc {S:Set ℝ} (hS:IsCompact S) (hc:Convex ℝ S) (hne:S.Nonempty) :
    S=Icc (sInf S) (sSup S) := by
  have hl:=hS.sInf_mem hne
  have hh:=hS.sSup_mem hne
  have hll:∀x∈S,sInf S≤x:=fun x hx=>csInf_le hS.bddBelow hx
  have hhh:∀x∈S,x≤sSup S:=fun x hx=>le_csSup hS.bddAbove hx
  apply le_antisymm
  · intro x hx; exact ⟨hll x hx,hhh x hx⟩
  · rw [←segment_eq_Icc (hll _ hh)]
    exact hc.segment_subset hl hh

/-- A horizontal intermediate slice embeds into the two corresponding endpoint
    slices by convexly combining points at the same height. -/
lemma slice_combination {S:Set P} (hS:S.Nonempty) {p q:P} (hpq:p.2=q.2)
    {a b:ℝ} (_ha:0≤a) (_hb:0≤b) (hab:a+b=1) {y x:ℝ}
    (hx:x∈horizontalSlice (convexHull ℝ (insert (a • p+b • q) S)) y) :
    ∃ u∈horizontalSlice (convexHull ℝ (insert p S)) y,
      ∃ v∈horizontalSlice (convexHull ℝ (insert q S)) y, x=a*u+b*v := by
  change (x,y)∈convexHull ℝ (insert (a • p+b • q) S) at hx
  rw [convexHull_insert hS] at hx
  obtain ⟨z,hz,w,hw,hseg⟩:=mem_convexJoin.mp hx
  have hze:z=a • p+b • q:=hz
  subst z
  obtain ⟨l,r,hl,hr,hlr,he⟩:=hseg
  let u:P:=l • p+r • w
  let v:P:=l • q+r • w
  have hu:u∈convexHull ℝ (insert p S):=(convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (mem_insert _ _)) (convexHull_mono (subset_insert _ _) hw) hl hr hlr
  have hv:v∈convexHull ℝ (insert q S):=(convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (mem_insert _ _)) (convexHull_mono (subset_insert _ _) hw) hl hr hlr
  have he2:=congrArg Prod.snd he
  change l*(a*p.2+b*q.2)+r*w.2=y at he2
  rw [←hpq,←add_mul,hab,one_mul] at he2
  have huy:u.2=y:=he2
  have hvy:v.2=y:=by dsimp [v];simpa [←hpq] using he2
  have he1:=congrArg Prod.fst he
  change l*(a*p.1+b*q.1)+r*w.1=x at he1
  refine ⟨u.1,?_,v.1,?_,?_⟩
  · change (u.1,y)∈convexHull ℝ (insert p S)
    rw [←huy];exact hu
  · change (v.1,y)∈convexHull ℝ (insert q S)
    rw [←hvy];exact hv
  · change x=a*(l*p.1+r*w.1)+b*(l*q.1+r*w.1)
    linear_combination -he1-r*w.1*hab

lemma slice_area_le {S:Set P} (hS:S.Finite) (hne:S.Nonempty) {p q:P} (hpq:p.2=q.2)
    {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1) (y:ℝ) :
    (volume:Measure ℝ) (horizontalSlice (convexHull ℝ (insert (a • p+b • q) S)) y) ≤
      ENNReal.ofReal a * volume (horizontalSlice (convexHull ℝ (insert p S)) y) +
      ENNReal.ofReal b * volume (horizontalSlice (convexHull ℝ (insert q S)) y) := by
  let K:=horizontalSlice (convexHull ℝ (insert (a • p+b • q) S)) y
  let U:=horizontalSlice (convexHull ℝ (insert p S)) y
  let W:=horizontalSlice (convexHull ℝ (insert q S)) y
  change volume K≤ENNReal.ofReal a * volume U+ENNReal.ofReal b * volume W
  by_cases hk:K.Nonempty
  · obtain ⟨x,hx⟩:=hk
    obtain ⟨u,hu,v,hv,_⟩:=slice_combination hne hpq ha hb hab hx
    have hu' : U.Nonempty := ⟨u,hu⟩
    have hv' : W.Nonempty := ⟨v,hv⟩
    have hU:IsCompact U:=horizontalSlice_compact ((hS.insert p).isCompact_convexHull ℝ) _
    have hW:IsCompact W:=horizontalSlice_compact ((hS.insert q).isCompact_convexHull ℝ) _
    have heU:U=Icc (sInf U) (sSup U):=compact_convex_eq_Icc hU (horizontalSlice_convex (convex_convexHull ℝ _) _) hu'
    have heW:W=Icc (sInf W) (sSup W):=compact_convex_eq_Icc hW (horizontalSlice_convex (convex_convexHull ℝ _) _) hv'
    have hsub:K⊆Icc (a*sInf U+b*sInf W) (a*sSup U+b*sSup W) := by
      intro z hz
      obtain ⟨u,hu,v,hv,rfl⟩:=slice_combination hne hpq ha hb hab hz
      change u∈U at hu
      change v∈W at hv
      rw [heU] at hu;rw [heW] at hv
      refine ⟨add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb),
        add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)⟩
    apply (measure_mono hsub).trans_eq
    conv_rhs => rw [show volume U=volume (Icc (sInf U) (sSup U)) by rw [←heU],
      show volume W=volume (Icc (sInf W) (sSup W)) by rw [←heW]]
    rw [Real.volume_Icc,Real.volume_Icc,Real.volume_Icc]
    have hdu:0≤sSup U-sInf U:=sub_nonneg.mpr (le_csSup hU.bddAbove (hU.sInf_mem hu'))
    have hdw:0≤sSup W-sInf W:=sub_nonneg.mpr (le_csSup hW.bddAbove (hW.sInf_mem hv'))
    rw [show a*sSup U+b*sSup W-(a*sInf U+b*sInf W)=a*(sSup U-sInf U)+b*(sSup W-sInf W) by ring,
      ENNReal.ofReal_add (mul_nonneg ha hdu) (mul_nonneg hb hdw),ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
  · have he:K=∅:=not_nonempty_iff_eq_empty.mp hk
    simp [he]

/-- Fubini proves convexity of hull area when the additional point is moved
    horizontally, with *no* regularity assumptions on the finite fixed support. -/
theorem hullArea_horiz {S:Set P} (hS:S.Finite) {p q:P} (hpq:p.2=q.2)
    {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:a+b=1) :
    hullArea (insert (a • p+b • q) S)≤a*hullArea (insert p S)+b*hullArea (insert q S) := by
  by_cases hne:S.Nonempty
  · let K:=convexHull ℝ (insert (a • p+b • q) S)
    let U:=convexHull ℝ (insert p S)
    let W:=convexHull ℝ (insert q S)
    have hK:IsCompact K:=(hS.insert _).isCompact_convexHull ℝ
    have hU:IsCompact U:=(hS.insert _).isCompact_convexHull ℝ
    have hW:IsCompact W:=(hS.insert _).isCompact_convexHull ℝ
    have hmeasU:Measurable (fun y=> (volume:Measure ℝ) (horizontalSlice U y)) :=
      measurable_measure_prodMk_right hU.measurableSet
    have hmeasW:Measurable (fun y=> (volume:Measure ℝ) (horizontalSlice W y)) :=
      measurable_measure_prodMk_right hW.measurableSet
    have hvol : (volume:Measure P) K≤ENNReal.ofReal a * volume U+ENNReal.ofReal b * volume W := by
      change ((volume:Measure ℝ).prod volume) K≤ENNReal.ofReal a*((volume:Measure ℝ).prod volume) U+
        ENNReal.ofReal b*((volume:Measure ℝ).prod volume) W
      rw [Measure.prod_apply_symm hK.measurableSet,Measure.prod_apply_symm hU.measurableSet,Measure.prod_apply_symm hW.measurableSet]
      change ∫⁻ y, (volume:Measure ℝ) (horizontalSlice K y) ≤
        ENNReal.ofReal a * (∫⁻ y, (volume:Measure ℝ) (horizontalSlice U y))+
        ENNReal.ofReal b * (∫⁻ y, (volume:Measure ℝ) (horizontalSlice W y))
      rw [←lintegral_const_mul _ hmeasU,←lintegral_const_mul _ hmeasW,
        ←lintegral_add_left (hmeasU.const_mul _)]
      exact lintegral_mono (slice_area_le hS hne hpq ha hb hab)
    have htop : ENNReal.ofReal a * volume U+ENNReal.ofReal b * volume W≠⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.measure_lt_top.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.measure_lt_top.ne⟩
    have H:=ENNReal.toReal_mono htop hvol
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.measure_lt_top.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.measure_lt_top.ne),ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] at H
    exact H
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hne
    simp [he,hullArea,convexHull_singleton]
    change ((volume:Measure ℝ).prod volume).real {_} ≤ a*((volume:Measure ℝ).prod volume).real {p}+b*((volume:Measure ℝ).prod volume).real {q}
    simp [measureReal_def]

#print axioms hullArea_horiz
end Radnaasumberel
