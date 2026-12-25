module

public import problems.radnaasumberel_weighted_hull_areas.lean.WeightedSubsets
public import problems.radnaasumberel_weighted_hull_areas.lean.HitCount

@[expose] public section


noncomputable section
set_option maxHeartbeats 900000
open Set Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance convexOrderLabelDecEq : DecidableEq ι := Classical.decEq ι

def normalizedSubsetArea (p:ι→P) (J:Finset ι) : ℝ := hullArea (p '' (↑J:Set ι))/labelHull p

def weightedPhi (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (φ:ℝ→ℝ) (p:ι→P) : ℝ :=
  ∑ J ∈ collection,w J*φ (normalizedSubsetArea p J)

def endpointValue (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (φ:ℝ→ℝ) (r:ι→Fin 3) : ℝ :=
  (∑ J∈collection,w J)*φ 0+hitWeight collection w r*(φ 1-φ 0)

lemma normalizedSubsetArea_mem (p:ι→P) (J:Finset ι) : normalizedSubsetArea p J∈Icc (0:ℝ) 1 := by
  have H:=hullArea_mono_finite (support p).finite_toSet
    (show p '' (↑J:Set ι)⊆(↑(support p):Set P) by
      rintro _ ⟨i,_,rfl⟩;exact (mem_support p (p i)).mpr ⟨i,rfl⟩)
  change hullArea (p '' (↑J:Set ι))≤labelHull p at H
  unfold normalizedSubsetArea
  by_cases h:labelHull p=0
  · simp [h]
  · have hp:0<labelHull p:=lt_of_le_of_ne (labelHull_nonneg p) (Ne.symm h)
    exact ⟨div_nonneg (hullArea_nonneg _) hp.le,(div_le_one hp).mpr H⟩

lemma convex_secant {φ:ℝ→ℝ} (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    φ t≤φ 0+(φ 1-φ 0)*t := by
  have H:=hφ.2 (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at H
  linarith

lemma normalizedSum (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (p:ι→P) :
    (∑ J∈collection,w J*normalizedSubsetArea p J)=weightedSubsets collection w p/labelHull p := by
  unfold normalizedSubsetArea weightedSubsets
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun J _=>by ring

/-- Convex-order domination reduces to the weighted area sum by the endpoint chord
    of a finite convex function on [0,1]. It needs only monotonicity of the endpoints. -/
theorem weightedPhi_le_some_hit (collection:Finset (Finset ι)) (w:Finset ι→ℝ) (hw:∀J,0≤w J)
    (φ:ℝ→ℝ) (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) (hmono:φ 0≤φ 1)
    (p:ι→P) (hp:0<labelHull p) :
    ∃ r:ι→Fin 3,weightedPhi collection w φ p≤endpointValue collection w φ r := by
  obtain ⟨r,hr⟩:=weightedSubsets_le_some_hit collection w hw p
  have hn:weightedSubsets collection w p/labelHull p≤hitWeight collection w r:=
    (div_le_iff₀ hp).mpr (by simpa [mul_comm] using hr)
  refine ⟨r,?_⟩
  unfold weightedPhi endpointValue
  calc
    _ ≤ ∑ J ∈ collection,w J*(φ 0+(φ 1-φ 0)*normalizedSubsetArea p J) :=
      Finset.sum_le_sum (fun J _=>mul_le_mul_of_nonneg_left (convex_secant hφ (normalizedSubsetArea_mem p J)) (hw J))
    _ = (∑ J ∈ collection,w J)*φ 0+(φ 1-φ 0)*(weightedSubsets collection w p/labelHull p) := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul]
      congr 1
      calc
        _ = (φ 1-φ 0)*(∑ J∈collection,w J*normalizedSubsetArea p J) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro J _;ring
        _ = _ := by rw [normalizedSum]
    _ ≤ _ := by
      have hh:=mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hmono)
      linarith

lemma labelHull_cluster_zero {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) :
    labelHull (cluster r 0)=1/2 := by rw [labelHull,support_image,cluster_range_zero r hr,ear_area]

lemma normalized_cluster_zero {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) (J:Finset (Fin n)) :
    normalizedSubsetArea (cluster r 0) J=if (J.image r).card=3 then 1 else 0 := by
  unfold normalizedSubsetArea
  rw [subset_hull_eq_hit _ (cluster_support_card_le r) r (cluster_zero_kernel r),labelHull_cluster_zero r hr]
  split_ifs <;> norm_num

lemma weightedPhi_cluster_zero {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ) (φ:ℝ→ℝ) :
    weightedPhi collection w φ (cluster r 0)=endpointValue collection w φ r := by
  unfold weightedPhi endpointValue hitWeight
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  rw [normalized_cluster_zero r hr]
  split_ifs <;> ring

lemma normalizedSubsetArea_dilate {s:ℝ} (hs:s≠0) (p:ι→P) (J:Finset ι) :
    normalizedSubsetArea (dilate s∘p) J=normalizedSubsetArea p J := by
  unfold normalizedSubsetArea
  rw [subsetArea_dilate,labelHull_dilate,mul_div_mul_left _ _ (pow_ne_zero 2 hs)]

lemma weightedPhi_dilate {s:ℝ} (hs:s≠0) (collection:Finset (Finset ι)) (w:Finset ι→ℝ)
    (φ:ℝ→ℝ) (p:ι→P) : weightedPhi collection w φ (dilate s∘p)=weightedPhi collection w φ p := by
  unfold weightedPhi
  simp_rw [normalizedSubsetArea_dilate hs]

def labelledUnitPhiValues (n:ℕ) (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ)
    (φ:ℝ→ℝ) : Set ℝ :=
  {v | ∃ p:Fin n→P,labelHull p=1 ∧ v=weightedPhi collection w φ p}

def strictUnitPhiValues (n:ℕ) (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ)
    (φ:ℝ→ℝ) : Set ℝ :=
  {v | ∃ p:Fin n→P,strictSupport p ∧ labelHull p=1 ∧ v=weightedPhi collection w φ p}

/-- Exact maximum on arbitrary labelled unit-area families. No continuity
    of the convex function at its endpoints is required. -/
theorem weightedPhi_labelled_max (n:ℕ) (hn:3≤n) (collection:Finset (Finset (Fin n)))
    (w:Finset (Fin n)→ℝ) (hw:∀J,0≤w J) (φ:ℝ→ℝ)
    (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) (hmono:φ 0≤φ 1) :
    ∃ r:Fin n→Fin 3,Function.Surjective r ∧
      (∀ q:Fin n→Fin 3,hitWeight collection w q≤hitWeight collection w r) ∧
      IsGreatest (labelledUnitPhiValues n collection w φ) (endpointValue collection w φ r) := by
  obtain ⟨r,hr,hmax⟩:=hitWeight_best_surj n hn collection w hw
  refine ⟨r,hr,hmax,?_,?_⟩
  · let p:=dilate (Real.sqrt 2)∘cluster r 0
    have hs:0<Real.sqrt (2:ℝ):=by positivity
    refine ⟨p,?_,?_⟩
    · simp [p,labelHull_dilate,labelHull_cluster_zero r hr,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    · rw [show p=dilate (Real.sqrt 2)∘cluster r 0 by rfl,weightedPhi_dilate hs.ne',weightedPhi_cluster_zero r hr]
  · intro v hv
    obtain ⟨p,hp,rfl⟩:=hv
    obtain ⟨q,hq⟩:=weightedPhi_le_some_hit collection w hw φ hφ hmono p (by rw [hp];norm_num)
    refine hq.trans ?_
    unfold endpointValue
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hmax q) (sub_nonneg.mpr hmono))

lemma cluster_normalized_tendsto {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) (J:Finset (Fin n)) :
    Tendsto (fun ε:ℝ=>normalizedSubsetArea (cluster r ε) J) (𝓝 0)
      (𝓝 (normalizedSubsetArea (cluster r 0) J)) := by
  have ht:=Filter.Tendsto.div (cluster_subset_tendsto r J) (labelHull_cluster_tendsto r hr) (by norm_num : (1/2:ℝ)≠0)
  change Tendsto ((fun ε:ℝ=>hullArea (cluster r ε '' (↑J:Set (Fin n))))/(fun ε=>labelHull (cluster r ε))) (𝓝 0) _
  rw [normalizedSubsetArea,labelHull_cluster_zero r hr]
  exact ht

lemma cluster_weightedPhi_tendsto {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ) (φ:ℝ→ℝ)
    (h0:ContinuousWithinAt φ (Icc (0:ℝ) 1) 0) (h1:ContinuousWithinAt φ (Icc (0:ℝ) 1) 1) :
    Tendsto (fun ε:ℝ=>weightedPhi collection w φ (cluster r ε)) (𝓝 0)
      (𝓝 (weightedPhi collection w φ (cluster r 0))) := by
  unfold weightedPhi
  apply tendsto_finsetSum
  intro J _
  apply tendsto_const_nhds.mul
  have H:=cluster_normalized_tendsto r hr J
  have Hw:Tendsto (fun ε:ℝ=>normalizedSubsetArea (cluster r ε) J) (𝓝 0)
      (𝓝[Icc (0:ℝ) 1] (normalizedSubsetArea (cluster r 0) J)) := by
    exact tendsto_inf.mpr ⟨H,tendsto_principal.mpr (Filter.Eventually.of_forall (fun ε=>normalizedSubsetArea_mem _ _))⟩
  have hφ:ContinuousWithinAt φ (Icc (0:ℝ) 1) (normalizedSubsetArea (cluster r 0) J) := by
    rw [normalized_cluster_zero r hr]
    split_ifs <;> assumption
  exact hφ.tendsto.comp Hw

/-- Any surjective coloring is approximated by strictly convex unit-area
    configurations in the weighted convex-order objective, provided the two
    endpoints are points of continuity relative to [0,1]. -/
theorem weightedPhi_strict_approx {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    (collection:Finset (Finset (Fin n))) (w:Finset (Fin n)→ℝ) (φ:ℝ→ℝ)
    (h0:ContinuousWithinAt φ (Icc (0:ℝ) 1) 0) (h1:ContinuousWithinAt φ (Icc (0:ℝ) 1) 1)
    {η:ℝ} (hη:0<η) :
    ∃ p:Fin n→P,strictSupport p ∧ labelHull p=1 ∧
      endpointValue collection w φ r-η<weightedPhi collection w φ p := by
  have ht:=labelHull_cluster_tendsto r hr
  have huv:=cluster_weightedPhi_tendsto r hr collection w φ h0 h1
  rw [weightedPhi_cluster_zero r hr] at huv
  have hE:∀ᶠ ε:ℝ in 𝓝 0,0<labelHull (cluster r ε) ∧
      endpointValue collection w φ r-η<weightedPhi collection w φ (cluster r ε) := by
    have hpos:∀ᶠ ε:ℝ in 𝓝 0,0<labelHull (cluster r ε):=ht (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
    have hlarge:∀ᶠ ε:ℝ in 𝓝 0,endpointValue collection w φ r-η<weightedPhi collection w φ (cluster r ε):=
      huv (lt_mem_nhds (by linarith : endpointValue collection w φ r-η<endpointValue collection w φ r))
    exact hpos.and hlarge
  obtain ⟨δ,hδ,hsub⟩:=Metric.mem_nhds_iff.mp hE
  let ε:=min (δ/2) (1/(2*((n:ℝ)+1)))
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have heδ:ε<δ:=(min_le_left _ _).trans_lt (by linarith)
  have hεn:ε*n<1:=by
    have H:=min_le_right (δ/2) (1/(2*((n:ℝ)+1)))
    have HH := (le_div_iff₀ (show 0<2*((n:ℝ)+1) by positivity)).mp H
    dsimp [ε] at HH ⊢
    nlinarith
  obtain ⟨ha,hv⟩:=hsub (show ε∈Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε];exact heδ)
  let p:=cluster r ε
  let s:=1/Real.sqrt (labelHull p)
  have hs:0<s:=div_pos zero_lt_one (Real.sqrt_pos.mpr ha)
  have hssq:s^2=1/labelHull p:=by dsimp [s];rw [div_pow,one_pow,Real.sq_sqrt ha.le]
  refine ⟨dilate s∘p,strict_dilate hs.ne' (cluster_strict r hε hεn),?_,?_⟩
  · rw [labelHull_dilate,hssq,one_div,mul_comm,mul_inv_cancel₀ ha.ne']
  · rw [weightedPhi_dilate hs.ne']
    exact hv

/-- Exact strict-convex supremum for arbitrary weighted subset sizes and finite
    convex functions with endpoint continuity. -/
theorem weightedPhi_strict_lub (n:ℕ) (hn:3≤n) (collection:Finset (Finset (Fin n)))
    (w:Finset (Fin n)→ℝ) (hw:∀J,0≤w J) (φ:ℝ→ℝ)
    (hφ:ConvexOn ℝ (Icc (0:ℝ) 1) φ) (hmono:φ 0≤φ 1)
    (h0:ContinuousWithinAt φ (Icc (0:ℝ) 1) 0) (h1:ContinuousWithinAt φ (Icc (0:ℝ) 1) 1) :
    ∃ r:Fin n→Fin 3,Function.Surjective r ∧
      (∀ q:Fin n→Fin 3,hitWeight collection w q≤hitWeight collection w r) ∧
      IsLUB (strictUnitPhiValues n collection w φ) (endpointValue collection w φ r) := by
  obtain ⟨r,hr,hmax,hgreat⟩:=weightedPhi_labelled_max n hn collection w hw φ hφ hmono
  refine ⟨r,hr,hmax,?_,?_⟩
  · intro x hx
    obtain ⟨p,_,hp,he⟩:=hx
    exact hgreat.2 ⟨p,hp,he⟩
  · intro z hz
    by_contra! h
    obtain ⟨p,hp,harea,hlarge⟩:=weightedPhi_strict_approx r hr collection w φ h0 h1 (show 0<endpointValue collection w φ r-z by linarith)
    have H:=hz (show weightedPhi collection w φ p∈strictUnitPhiValues n collection w φ from ⟨p,hp,harea,rfl⟩)
    linarith

#print axioms weightedPhi_le_some_hit
#print axioms weightedPhi_labelled_max
#print axioms weightedPhi_strict_lub
end Radnaasumberel
