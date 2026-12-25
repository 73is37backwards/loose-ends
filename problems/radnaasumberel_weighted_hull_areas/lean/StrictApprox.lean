module

public import problems.radnaasumberel_weighted_hull_areas.lean.StrictApproxGeometry
public import problems.radnaasumberel_weighted_hull_areas.lean.LabelArea

@[expose] public section


noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory
open scoped Topology
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]

def dilate (s:ℝ) : P→ᵃ[ℝ] P := affineCols (0,0) (s,0) (0,s)
lemma dilate_apply (s:ℝ) (p:P) : dilate s p=s • p := by
  ext <;> simp [dilate,affineCols_apply] <;> ring

lemma dilation_orient (s:ℝ) : orient (0,0) (s,0) (0,s)=s^2 := by simp [orient,det];ring

lemma dilation_inj {s:ℝ} (h:s≠0) : Function.Injective (dilate s) :=
  affine_coord_inj (by rw [dilation_orient];positivity)

lemma labelHull_dilate (s:ℝ) (p:ι→P) : labelHull (dilate s∘p)=s^2*labelHull p := by
  unfold labelHull
  rw [support_image,support_image,Set.range_comp,show dilate s=affineCols (0,0) (s,0) (0,s) by rfl,
    hullArea_affine,dilation_orient,abs_of_nonneg (sq_nonneg _)]

lemma triArea_dilate (s:ℝ) (a b c:P) :
    triArea (dilate s a) (dilate s b) (dilate s c)=s^2*triArea a b c := by
  have he:orient (dilate s a) (dilate s b) (dilate s c)=s^2*orient a b c := by
    simp [dilate_apply,orient,det];ring
  rw [triArea,he,abs_mul,abs_of_nonneg (sq_nonneg _),triArea]
  ring

lemma totalArea_dilate (s:ℝ) (p:ι→P) : totalArea (dilate s∘p)=s^2*totalArea p := by
  unfold totalArea orderedArea
  simp only [Function.comp_apply,triArea_dilate]
  simp_rw [←Finset.mul_sum]
  ring

omit [Fintype ι] in
lemma strict_dilate {s:ℝ} (hs:s≠0) {p:ι→P} (hp:strictSupport p) :
    strictSupport (dilate s∘p) := by
  refine ⟨(dilation_inj hs).comp hp.1,?_⟩
  intro i hi
  have he:(dilate s∘p) '' {j|j≠i}=dilate s '' (p '' {j|j≠i}):=by rw [image_image]; rfl
  rw [he,←AffineMap.image_convexHull] at hi
  obtain ⟨q,hq,he'⟩:=hi
  have hq' : q=p i := dilation_inj hs he'
  exact hp.2 i (hq' ▸ hq)

lemma totalArea_cluster_cont {n:ℕ} (r:Fin n→Fin 3) : Continuous (fun ε=>totalArea (cluster r ε)) := by
  unfold totalArea orderedArea
  apply Continuous.div_const
  exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>continuous_finsetSum _ (fun k _=>
    triArea_cont (cluster_continuous r i) (cluster_continuous r j) (cluster_continuous r k))))

lemma labelHull_cluster_tendsto {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r) :
    Tendsto (fun ε:ℝ=>labelHull (cluster r ε)) (𝓝 0) (𝓝 (1/2)) := by
  simp only [labelHull,support_image]
  exact cluster_hull_tendsto r hr

/-- Arbitrarily close to the normalized triangle-cluster value, there are genuine
    strictly convex unit-area polygons with all labels at distinct vertices. -/
theorem strict_unit_approximation {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    {η:ℝ} (hη:0<η) :
    ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧ 2*totalArea (cluster r 0)-η<totalArea p := by
  have ht := labelHull_cluster_tendsto r hr
  have he : ContinuousAt (fun ε:ℝ=>totalArea (cluster r ε)) 0 := (totalArea_cluster_cont r).continuousAt
  have huv : Tendsto (fun ε:ℝ=>totalArea (cluster r ε)/labelHull (cluster r ε)) (𝓝 0)
      (𝓝 (2*totalArea (cluster r 0))) := by
    have hh := Filter.Tendsto.div (show Tendsto (fun ε:ℝ=>totalArea (cluster r ε)) (𝓝 0) (𝓝 (totalArea (cluster r 0))) from he) ht (by norm_num : (1/2:ℝ)≠0)
    convert hh using 1
    ring
  have hE : ∀ᶠ ε:ℝ in 𝓝 0, 0<labelHull (cluster r ε) ∧
      2*totalArea (cluster r 0)-η<totalArea (cluster r ε)/labelHull (cluster r ε) := by
    have h1 : ∀ᶠ ε:ℝ in 𝓝 0, 0<labelHull (cluster r ε) := ht (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
    have h2 : ∀ᶠ ε:ℝ in 𝓝 0, 2*totalArea (cluster r 0)-η<totalArea (cluster r ε)/labelHull (cluster r ε) :=
      huv (lt_mem_nhds (by linarith : 2*totalArea (cluster r 0)-η<2*totalArea (cluster r 0)))
    exact h1.and h2
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hE
  let ε:=min (δ/2) (1/(2*((n:ℝ)+1)))
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have heδ:ε<δ:=(min_le_left _ _).trans_lt (by linarith)
  have hεn:ε*n<1:=by
    have H:=min_le_right (δ/2) (1/(2*((n:ℝ)+1)))
    have HH := (le_div_iff₀ (show 0<2*((n:ℝ)+1) by positivity)).mp H
    dsimp [ε] at HH ⊢
    nlinarith
  have hb : ε∈Metric.ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε];exact heδ
  obtain ⟨ha,hv⟩:=hsub hb
  let p:=cluster r ε
  let s:=1/Real.sqrt (labelHull p)
  have hs:0<s:=div_pos zero_lt_one (Real.sqrt_pos.mpr ha)
  have hssq:s^2=1/labelHull p:=by
    dsimp [s];rw [div_pow,one_pow,Real.sq_sqrt ha.le]
  refine ⟨dilate s∘p,strict_dilate hs.ne' (cluster_strict r hε hεn),?_,?_⟩
  · rw [labelHull_dilate,hssq,one_div,mul_comm,mul_inv_cancel₀ ha.ne']
  · rw [totalArea_dilate,hssq,one_div]
    simpa [div_eq_mul_inv,mul_comm,p] using hv

#print axioms strict_unit_approximation
end Radnaasumberel
