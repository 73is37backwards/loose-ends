module

public import problems.eberhart_quadrisection_nonagon.lean.CornerCuts
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Eberhart

/-- Two perpendicular coordinates, before rescaling by their common length. -/
def u (t:ℝ) (p:P) := p.1+t*p.2
def v (t:ℝ) (p:P) := p.2-t*p.1
def Qpp (t:ℝ) : Set P := {p | 0≤u t p ∧ 0≤v t p}
def Qnp (t:ℝ) : Set P := {p | u t p≤0 ∧ 0≤v t p}
def Qnn (t:ℝ) : Set P := {p | u t p≤0 ∧ v t p≤0}
def Qpn (t:ℝ) : Set P := {p | 0≤u t p ∧ v t p≤0}

lemma u_cont (t:ℝ) : Continuous (u t) := by unfold u;fun_prop
lemma v_cont (t:ℝ) : Continuous (v t) := by unfold v;fun_prop
lemma Qpp_meas (t:ℝ) : MeasurableSet (Qpp t) := (isClosed_le continuous_const (u_cont t)).measurableSet.inter
  (isClosed_le continuous_const (v_cont t)).measurableSet
lemma Qnp_meas (t:ℝ) : MeasurableSet (Qnp t) := (isClosed_le (u_cont t) continuous_const).measurableSet.inter
  (isClosed_le continuous_const (v_cont t)).measurableSet
lemma Qnn_meas (t:ℝ) : MeasurableSet (Qnn t) := (isClosed_le (u_cont t) continuous_const).measurableSet.inter
  (isClosed_le (v_cont t) continuous_const).measurableSet
lemma Qpn_meas (t:ℝ) : MeasurableSet (Qpn t) := (isClosed_le continuous_const (u_cont t)).measurableSet.inter
  (isClosed_le (v_cont t) continuous_const).measurableSet

def R (p:P) : P := (-p.2,p.1)
lemma R_preserves : MeasurePreserving R (volume:Measure P) volume := by
  change MeasurePreserving (Prod.map Neg.neg id ∘ Prod.swap) ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume)
  apply MeasurePreserving.comp _ measurePreserving_swap
  exact (Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id _)

lemma octagon_R_preimage : R ⁻¹' octagon=octagon := by
  ext p
  change R p∈octagon ↔ p∈octagon
  change ((-p.2∈Icc (-12:ℝ) 12 ∧ p.1∈Icc (-12:ℝ) 12) ∧ -p.2-p.1≤18 ∧ p.1-(-p.2)≤18 ∧ -(-p.2)-p.1≤18) ∧ -p.2+p.1≤18 ↔
    ((p.1∈Icc (-12:ℝ) 12 ∧ p.2∈Icc (-12:ℝ) 12) ∧ p.1-p.2≤18 ∧ p.2-p.1≤18 ∧ -p.1-p.2≤18) ∧ p.1+p.2≤18
  simp only [mem_Icc]
  constructor <;> intro h <;> rcases h with ⟨⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,h5,h6,h7⟩,h8⟩ <;>
    exact ⟨⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,by linarith,by linarith,by linarith⟩,by linarith⟩

lemma u_R (t:ℝ) (p:P) : u t (R p) = -v t p := by simp [u,v,R];ring
lemma v_R (t:ℝ) (p:P) : v t (R p) = u t p := by simp [u,v,R]

lemma Qnp_R (t:ℝ) : R ⁻¹' Qnp t=Qpp t := by
  ext p;change (u t (R p)≤0 ∧ 0≤v t (R p)) ↔ 0≤u t p ∧ 0≤v t p
  rw [u_R,v_R];constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
lemma Qnn_R (t:ℝ) : R ⁻¹' Qnn t=Qnp t := by
  ext p;change (u t (R p)≤0 ∧ v t (R p)≤0) ↔ u t p≤0 ∧ 0≤v t p
  rw [u_R,v_R];constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩
lemma Qpn_R (t:ℝ) : R ⁻¹' Qpn t=Qnn t := by
  ext p;change (0≤u t (R p)∧ v t (R p)≤0) ↔ u t p≤0 ∧ v t p≤0
  rw [u_R,v_R];constructor <;> intro h <;> exact ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

lemma equal_octagon_np (t:ℝ) : (volume:Measure P) (octagon∩Qpp t)=volume (octagon∩Qnp t) := by
  have h:=R_preserves.measure_preimage (octagon_closed.measurableSet.inter (Qnp_meas t)).nullMeasurableSet
  rwa [preimage_inter,octagon_R_preimage,Qnp_R] at h
lemma equal_octagon_nn (t:ℝ) : (volume:Measure P) (octagon∩Qnp t)=volume (octagon∩Qnn t) := by
  have h:=R_preserves.measure_preimage (octagon_closed.measurableSet.inter (Qnn_meas t)).nullMeasurableSet
  rwa [preimage_inter,octagon_R_preimage,Qnn_R] at h
lemma equal_octagon_pn (t:ℝ) : (volume:Measure P) (octagon∩Qnn t)=volume (octagon∩Qpn t) := by
  have h:=R_preserves.measure_preimage (octagon_closed.measurableSet.inter (Qpn_meas t)).nullMeasurableSet
  rwa [preimage_inter,octagon_R_preimage,Qpn_R] at h

def slopes : Set ℝ := Ioo (-1/4) (1/4)

/-- Both removed regions lie strictly in the same sector for an open interval
    of perpendicular directions. -/
lemma cut_pos {t:ℝ} (ht:t∈slopes) {p:P} (hp:p∈oldCut∨p∈newCut) :
    0<u t p ∧ 0<v t p := by
  rcases cut_in_square_small hp with ⟨hx1,hx2,hy1,hy2⟩
  have h1:=mul_lt_mul_of_pos_right ht.1 (by linarith : 0<p.2)
  have h2:=mul_lt_mul_of_pos_right ht.2 (by linarith : 0<p.1)
  unfold u v
  constructor <;> nlinarith

lemma diff_inter_eq (K C Q:Set P) : (K\C) ∩ Q=(K∩Q)\(C∩Q) := by
  ext p;simp only [mem_inter_iff,mem_sdiff];tauto
lemma cut_finite (C:Set P) (hc:C⊆common) : (volume:Measure P) C≠⊤ :=
  ne_top_of_le_ne_top common_finite (measure_mono hc)

lemma nonagon_pp (t:ℝ) (ht:t∈slopes) : (volume:Measure P) (nonagon∩Qpp t)=volume (octagon∩Qpp t) := by
  have ho:oldCut⊆Qpp t:=fun p hp=>⟨(cut_pos ht (Or.inl hp)).1.le,(cut_pos ht (Or.inl hp)).2.le⟩
  have hn:newCut⊆Qpp t:=fun p hp=>⟨(cut_pos ht (Or.inr hp)).1.le,(cut_pos ht (Or.inr hp)).2.le⟩
  have hO:oldCut⊆common∩Qpp t:=fun p hp=>⟨hp.1,ho hp⟩
  have hN:newCut⊆common∩Qpp t:=fun p hp=>⟨hp.1,hn hp⟩
  rw [nonagon_diff,octagon_diff,diff_inter_eq,diff_inter_eq,inter_eq_left.mpr hn,inter_eq_left.mpr ho,
    measure_sdiff hN newCut_meas.nullMeasurableSet (cut_finite _ (fun _ hp=>hp.1)),
    measure_sdiff hO oldCut_meas.nullMeasurableSet (cut_finite _ (fun _ hp=>hp.1)),
    oldCut_area,newCut_area]

lemma nonagon_other (Q:Set P) (hQ:∀p∈Q,¬(0<u t p ∧ 0<v t p)) (ht:t∈slopes) :
    nonagon∩Q=octagon∩Q := by
  have ho:oldCut∩Q=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hQ p hp.2 (cut_pos ht (Or.inl hp.1))
  have hn:newCut∩Q=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hQ p hp.2 (cut_pos ht (Or.inr hp.1))
  rw [nonagon_diff,octagon_diff,diff_inter_eq,diff_inter_eq,ho,hn]

lemma nonagon_np (t:ℝ) (ht:t∈slopes) : nonagon∩Qnp t=octagon∩Qnp t :=
  nonagon_other _ (fun _ hp H=>not_lt_of_ge hp.1 H.1) ht
lemma nonagon_nn (t:ℝ) (ht:t∈slopes) : nonagon∩Qnn t=octagon∩Qnn t :=
  nonagon_other _ (fun _ hp H=>not_lt_of_ge hp.1 H.1) ht
lemma nonagon_pn (t:ℝ) (ht:t∈slopes) : nonagon∩Qpn t=octagon∩Qpn t :=
  nonagon_other _ (fun _ hp H=>not_lt_of_ge hp.2 H.2) ht

/-- All four actual Lebesgue areas agree for every slope in the interval. -/
theorem four_equal_areas (t:ℝ) (ht:t∈slopes) :
    (volume:Measure P) (nonagon∩Qpp t)=volume (nonagon∩Qnp t) ∧
    (volume:Measure P) (nonagon∩Qpp t)=volume (nonagon∩Qnn t) ∧
    (volume:Measure P) (nonagon∩Qpp t)=volume (nonagon∩Qpn t) := by
  rw [nonagon_pp t ht,nonagon_np t ht,nonagon_nn t ht,nonagon_pn t ht]
  exact ⟨equal_octagon_np t,(equal_octagon_np t).trans (equal_octagon_nn t),
    ((equal_octagon_np t).trans (equal_octagon_nn t)).trans (equal_octagon_pn t)⟩

/-- The unordered pair of lines is the actual geometric cross, not an
    oriented or ordered parametrization. -/
def lineU (t:ℝ) : Set P := {p | u t p=0}
def lineV (t:ℝ) : Set P := {p | v t p=0}
def cross (t:ℝ) : Set (Set P) := {lineU t,lineV t}

lemma lineU_param (t:ℝ) : lineU t=range (fun q:ℝ=>(-t*q,q)) := by
  ext p;constructor
  · intro hp
    change p.1+t*p.2=0 at hp
    refine ⟨p.2,Prod.ext ?_ rfl⟩
    linarith
  · rintro ⟨q,rfl⟩
    change -t*q+t*q=0
    ring
lemma lineV_param (t:ℝ) : lineV t=range (fun q:ℝ=>(q,t*q)) := by
  ext p;constructor
  · intro hp
    change p.2-t*p.1=0 at hp
    refine ⟨p.1,Prod.ext rfl ?_⟩
    linarith
  · rintro ⟨q,rfl⟩
    change t*q-t*q=0
    ring

lemma perpendicular (t:ℝ) : (-t)*1+1*t=0 := by ring

lemma lineV_meas (t:ℝ) : MeasurableSet (lineV t) := (isClosed_eq (v_cont t) continuous_const).measurableSet
lemma lineU_meas (t:ℝ) : MeasurableSet (lineU t) := (isClosed_eq (u_cont t) continuous_const).measurableSet
lemma lineV_null (t:ℝ) : (volume:Measure P) (lineV t)=0 := by
  change ((volume:Measure ℝ).prod volume) (lineV t)=0
  rw [Measure.prod_apply (lineV_meas t)]
  have he (x:ℝ) : (fun y:ℝ=>(x,y)) ⁻¹' lineV t={t*x} := by
    ext y;change y-t*x=0↔y=t*x;constructor <;> intro h <;> linarith
  simp_rw [he,measure_singleton,lintegral_zero]
lemma lineU_null (t:ℝ) : (volume:Measure P) (lineU t)=0 := by
  have he:R ⁻¹' lineU t=lineV t:=by
    ext p;change u t (R p)=0↔v t p=0
    rw [u_R,neg_eq_zero]
  have h:=R_preserves.measure_preimage (lineU_meas t).nullMeasurableSet
  rw [he,lineV_null] at h
  exact h.symm

lemma cross_injOn : Set.InjOn cross slopes := by
  intro t ht s hs he
  have hm:lineV t∈cross s:=he ▸ (by simp [cross] : lineV t∈cross t)
  simp only [cross,mem_insert_iff,mem_singleton_iff] at hm
  have ht1:(1,t)∈lineV t:=by change t-t*1=0;ring
  rcases hm with h|h
  · have hh:(1,t)∈lineU s:=h ▸ ht1
    change 1+s*t=0 at hh
    have hsabs:|s|<1/4:=abs_lt.mpr ⟨by linarith [hs.1],hs.2⟩
    have htabs:|t|<1/4:=abs_lt.mpr ⟨by linarith [ht.1],ht.2⟩
    have hp:|s*t|<(1/4:ℝ)*(1/4):=by
      rw [abs_mul]
      exact mul_lt_mul'' hsabs htabs (abs_nonneg _) (abs_nonneg _)
    have hst:s*t= -1:=by linarith
    rw [hst] at hp
    norm_num at hp
  · have hh:(1,t)∈lineV s:=h ▸ ht1
    change t-s*1=0 at hh
    linarith

def equalCrosses (K:Set P) : Set (Set (Set P)) := {c | ∃ t:ℝ,c=cross t ∧
    (volume:Measure P) (K∩Qpp t)=volume (K∩Qnp t) ∧
    (volume:Measure P) (K∩Qpp t)=volume (K∩Qnn t) ∧
    (volume:Measure P) (K∩Qpp t)=volume (K∩Qpn t)}

/-- There are infinitely many distinct unordered perpendicular crosses of
    the nonagon with all four areas equal. -/
theorem infinite_equalCrosses : (equalCrosses nonagon).Infinite := by
  have hi:slopes.Infinite:=Set.Ioo_infinite (by norm_num)
  apply (hi.image cross_injOn).mono
  rintro c ⟨t,ht,rfl⟩
  exact ⟨t,rfl,four_equal_areas t ht⟩

#print axioms four_equal_areas
#print axioms infinite_equalCrosses
#print axioms lineU_param
#print axioms lineV_param
#print axioms lineU_null
#print axioms lineV_null
end Eberhart
