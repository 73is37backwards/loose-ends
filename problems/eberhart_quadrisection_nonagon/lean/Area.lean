module

public import problems.eberhart_quadrisection_nonagon.lean.Crosses

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Eberhart

/-- The four closed sectors cover the body, with all overlaps on null
    separating lines. This gives exact additivity of their areas. -/
lemma sum_four_areas (K:Set P) (hK:MeasurableSet K) (t:ℝ) :
    (volume:Measure P) K =
    (volume (K∩Qpp t)+volume (K∩Qnp t))+
    (volume (K∩Qnn t)+volume (K∩Qpn t)) := by
  have hp:AEDisjoint (volume:Measure P) (K∩Qpp t) (K∩Qnp t):=by
    apply measure_mono_null ?_ (lineU_null t)
    intro p hp
    change u t p=0
    exact le_antisymm hp.2.2.1 hp.1.2.1
  have hn:AEDisjoint (volume:Measure P) (K∩Qnn t) (K∩Qpn t):=by
    apply measure_mono_null ?_ (lineU_null t)
    intro p hp
    change u t p=0
    exact le_antisymm hp.1.2.1 hp.2.2.1
  have hpn:AEDisjoint (volume:Measure P) ((K∩Qpp t)∪(K∩Qnp t)) ((K∩Qnn t)∪(K∩Qpn t)):=by
    apply measure_mono_null ?_ (lineV_null t)
    intro p hp
    change v t p=0
    have h1:0≤v t p:=hp.1.elim (fun h=>h.2.2) (fun h=>h.2.2)
    have h2:v t p≤0:=hp.2.elim (fun h=>h.2.2) (fun h=>h.2.2)
    exact le_antisymm h2 h1
  have cover:((K∩Qpp t)∪(K∩Qnp t))∪((K∩Qnn t)∪(K∩Qpn t))=K:=by
    ext p
    constructor
    · rintro ((hp|hp)|(hp|hp)) <;> exact hp.1
    · intro hp
      rcases le_total 0 (u t p) with hu|hu <;> rcases le_total 0 (v t p) with hv|hv
      · exact Or.inl (Or.inl ⟨hp,hu,hv⟩)
      · exact Or.inr (Or.inr ⟨hp,hu,hv⟩)
      · exact Or.inl (Or.inr ⟨hp,hu,hv⟩)
      · exact Or.inr (Or.inl ⟨hp,hu,hv⟩)
  conv_lhs => rw [←cover]
  rw [measure_union₀ ((hK.inter (Qnn_meas t)).union (hK.inter (Qpn_meas t))).nullMeasurableSet hpn,
    measure_union₀ (hK.inter (Qnp_meas t)).nullMeasurableSet hp,
    measure_union₀ (hK.inter (Qpn_meas t)).nullMeasurableSet hn]

lemma common_Qpp_zero : common∩Qpp 0=Icc (0:ℝ) 12 ×ˢ Icc (0:ℝ) 12 := by
  ext p
  change (((-12≤p.1∧p.1≤12)∧(-12≤p.2∧p.2≤12))∧p.1-p.2≤18∧p.2-p.1≤18∧ -p.1-p.2≤18) ∧ (0≤p.1+0*p.2 ∧ 0≤p.2-0*p.1) ↔
    (0≤p.1∧p.1≤12)∧(0≤p.2∧p.2≤12)
  constructor
  · intro h
    exact ⟨⟨by linarith [h.2.1],h.1.1.1.2⟩,⟨by linarith [h.2.2],h.1.1.2.2⟩⟩
  · rintro ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩⟩
    exact ⟨⟨⟨⟨by linarith,hx2⟩,⟨by linarith,hy2⟩⟩,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

lemma zero_slope : (0:ℝ)∈slopes := by unfold slopes;norm_num

lemma octagon_Qpp_zero_area : (volume:Measure P) (octagon∩Qpp 0)=126 := by
  have hO:oldCut⊆Qpp 0:=fun _ hp=>⟨(cut_pos zero_slope (Or.inl hp)).1.le,(cut_pos zero_slope (Or.inl hp)).2.le⟩
  have h:oldCut⊆common∩Qpp 0:=fun _ hp=>⟨hp.1,hO hp⟩
  rw [octagon_diff,diff_inter_eq,inter_eq_left.mpr hO,measure_sdiff h oldCut_meas.nullMeasurableSet (cut_finite _ (fun _ hp=>hp.1)),common_Qpp_zero,oldCut_area]
  change ((volume:Measure ℝ).prod volume) (Icc (0:ℝ) 12 ×ˢ Icc (0:ℝ) 12)-18=126
  rw [Measure.prod_prod,Real.volume_Icc]
  norm_num
  exact (ENNReal.eq_sub_of_add_eq' (by norm_num) (by norm_num : (126:ENNReal)+18=144)).symm

/-- Actual area of the rational nonagon. -/
theorem nonagon_area : (volume:Measure P) nonagon=504 := by
  have h:=sum_four_areas nonagon nonagon_closed.measurableSet 0
  rcases four_equal_areas 0 zero_slope with ⟨h1,h2,h3⟩
  rw [←h1,←h2,←h3,nonagon_pp 0 zero_slope,octagon_Qpp_zero_area] at h
  norm_num at h
  exact h

lemma finite_nonagon_pp (t:ℝ) : (volume:Measure P) (nonagon∩Qpp t)≠⊤ :=
  measure_ne_top_of_subset inter_subset_left nonagon_compact.measure_lt_top.ne

/-- Every part has exactly one quarter of the area, for every slope in
    the open interval. -/
theorem each_area_126 (t:ℝ) (ht:t∈slopes) :
    (volume:Measure P) (nonagon∩Qpp t)=126 ∧
    (volume:Measure P) (nonagon∩Qnp t)=126 ∧
    (volume:Measure P) (nonagon∩Qnn t)=126 ∧
    (volume:Measure P) (nonagon∩Qpn t)=126 := by
  have h:=sum_four_areas nonagon nonagon_closed.measurableSet t
  rcases four_equal_areas t ht with ⟨h1,h2,h3⟩
  rw [←h1,←h2,←h3,nonagon_area] at h
  have hfin:=finite_nonagon_pp t
  have hr:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩) (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩),
    ENNReal.toReal_add hfin hfin] at hr
  norm_num at hr
  have he:((volume:Measure P) (nonagon∩Qpp t)).toReal=126:=by linarith
  have h126:(volume:Measure P) (nonagon∩Qpp t)=126:=by
    apply (ENNReal.toReal_eq_toReal_iff' hfin (by norm_num : (126:ENNReal)≠⊤)).mp
    simpa using he
  exact ⟨h126,h1.symm.trans h126,h2.symm.trans h126,h3.symm.trans h126⟩

#print axioms sum_four_areas
#print axioms nonagon_area
#print axioms each_area_126
end Eberhart
