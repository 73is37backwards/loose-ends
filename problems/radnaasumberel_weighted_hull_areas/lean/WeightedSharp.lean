module

public import problems.radnaasumberel_weighted_hull_areas.lean.WeightedArea

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace Radnaasumberel

lemma weightedArea_dilate {ι:Type*} [Fintype ι] (w:Finset ι→ℝ) (s:ℝ) (p:ι→P) :
    weightedArea w (dilate s∘p)=s^2*weightedArea w p := by
  unfold weightedArea
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [show (dilate s∘p) '' (↑S:Set ι)=dilate s '' (p '' (↑S:Set ι)) by rw [Set.image_image]; rfl]
  rw [show dilate s=affineCols (0,0) (s,0) (0,s) by rfl,hullArea_affine,dilation_orient,abs_of_nonneg (sq_nonneg _)]
  ring

lemma weightedArea_cluster_cont {n:ℕ} (w:Finset (Fin n)→ℝ) (r:Fin n→Fin 3) :
    Continuous (fun ε=>weightedArea w (cluster r ε)) := by
  classical
  let _ : DecidableEq (Fin n) := Classical.decEq _
  unfold weightedArea
  apply continuous_finsetSum
  intro S hS
  obtain ⟨i,j,k,_,_,_,he⟩:=Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
  simp only [image_triangle_area _ he]
  exact continuous_const.mul (triArea_cont (cluster_continuous r i) (cluster_continuous r j) (cluster_continuous r k))

lemma cluster0_area {n:ℕ} (r:Fin n→Fin 3) {S:Finset (Fin n)} (hS:S.card=3) :
    hullArea (cluster r 0 '' (↑S:Set (Fin n))) = if (S.image r).card=3 then 1/2 else 0 := by
  classical
  by_cases H:(S.image r).card=3
  · simp only [H,ite_true]
    have he:S.image r=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using H)
    have hf : cluster r 0 '' (↑S:Set (Fin n)) = ({B 0,A,C}:Set P) := by
      ext x; constructor
      · rintro ⟨i,_,rfl⟩; exact cluster_zero r i
      · intro hx
        simp only [mem_insert_iff,mem_singleton_iff] at hx
        rcases hx with rfl|rfl|rfl
        · have hi:(0:Fin 3)∈S.image r:=by rw [he]; exact Finset.mem_univ _
          obtain ⟨i,hi,hr⟩:=Finset.mem_image.mp hi
          exact ⟨i,hi,by simp [cluster,hr,parabola0]⟩
        · have hi:(1:Fin 3)∈S.image r:=by rw [he]; exact Finset.mem_univ _
          obtain ⟨i,hi,hr⟩:=Finset.mem_image.mp hi
          exact ⟨i,hi,by simp [cluster,hr,parabola1]⟩
        · have hi:(2:Fin 3)∈S.image r:=by rw [he]; exact Finset.mem_univ _
          obtain ⟨i,hi,hr⟩:=Finset.mem_image.mp hi
          exact ⟨i,hi,by simp [cluster,hr,parabola2]⟩
    rw [hf,ear_area]
  · simp only [H,ite_false]
    apply area_zero_of_not_inj (cluster r 0) hS
    intro hi; apply H
    calc (S.image r).card=S.card := by
          apply Finset.card_image_of_injOn
          intro i hiS j hjS hij
          apply hi hiS hjS
          simp [cluster,hij]
         _=3:=hS

lemma cluster0_weight {n:ℕ} (w:Finset (Fin n)→ℝ) (r:Fin n→Fin 3) :
    2*weightedArea w (cluster r 0)=rainbowWeight w r := by
  classical
  unfold weightedArea rainbowWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S hS
  rw [cluster0_area r (Finset.mem_powersetCard.mp hS).2]
  split_ifs <;> ring

/-- Arbitrarily close to the normalized triangle-cluster value, there are genuine
    strictly convex unit-area polygons with all labels at distinct vertices. -/
theorem strict_unit_approximation_objective {n:ℕ} (r:Fin n→Fin 3) (hr:Function.Surjective r)
    (F:(Fin n→P)→ℝ) (hcont:Continuous (fun ε=>F (cluster r ε)))
    (hscale:∀ s p,F (dilate s∘p)=s^2*F p) {η:ℝ} (hη:0<η) :
    ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧ 2*F (cluster r 0)-η<F p := by
  have ht := labelHull_cluster_tendsto r hr
  have he : ContinuousAt (fun ε:ℝ=>F (cluster r ε)) 0 := hcont.continuousAt
  have huv : Tendsto (fun ε:ℝ=>F (cluster r ε)/labelHull (cluster r ε)) (𝓝 0)
      (𝓝 (2*F (cluster r 0))) := by
    have hh := Filter.Tendsto.div (show Tendsto (fun ε:ℝ=>F (cluster r ε)) (𝓝 0) (𝓝 (F (cluster r 0))) from he) ht (by norm_num : (1/2:ℝ)≠0)
    convert hh using 1
    ring
  have hE : ∀ᶠ ε:ℝ in 𝓝 0, 0<labelHull (cluster r ε) ∧
      2*F (cluster r 0)-η<F (cluster r ε)/labelHull (cluster r ε) := by
    have h1 : ∀ᶠ ε:ℝ in 𝓝 0, 0<labelHull (cluster r ε) := ht (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
    have h2 : ∀ᶠ ε:ℝ in 𝓝 0, 2*F (cluster r 0)-η<F (cluster r ε)/labelHull (cluster r ε) :=
      huv (lt_mem_nhds (by linarith : 2*F (cluster r 0)-η<2*F (cluster r 0)))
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
  · rw [hscale,hssq,one_div]
    simpa [div_eq_mul_inv,mul_comm,p] using hv


/-- Genuine unit-area strictly convex polygons approximate every surjective coloring's rainbow weight. -/
theorem weighted_strict_approximation {n:ℕ} (w:Finset (Fin n)→ℝ) (r:Fin n→Fin 3) (hr:Function.Surjective r)
    {η:ℝ} (hη:0<η) : ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧
      rainbowWeight w r-η<weightedArea w p := by
  obtain ⟨p,hp,harea,hlarge⟩:=strict_unit_approximation_objective r hr (weightedArea w)
    (weightedArea_cluster_cont w r) (weightedArea_dilate w) hη
  rw [cluster0_weight] at hlarge
  exact ⟨p,hp,harea,hlarge⟩

def weightedStrictValues {n:ℕ} (w:Finset (Fin n)→ℝ) : Set ℝ :=
    {v | ∃ p:Fin n→P, strictSupport p ∧ labelHull p=1 ∧ v=weightedArea w p}

/-- The exact weighted geometric extremum equals the maximum rainbow triple weight
    of a three-coloring. This holds for arbitrary nonnegative weights on triples,
    notably for indicator weights of any three-uniform hypergraph. -/
theorem weighted_triangle_supremum {n:ℕ} (hn:3≤n) (w:Finset (Fin n)→ℝ) (hw:∀ S,0≤w S) :
    ∃ r:Fin n→Fin 3, Function.Surjective r ∧
      (∀ q:Fin n→Fin 3,rainbowWeight w q≤rainbowWeight w r) ∧
      IsLUB (weightedStrictValues w) (rainbowWeight w r) := by
  obtain ⟨r,hr,hmax⟩:=best_surjective_coloring n hn w hw
  refine ⟨r,hr,hmax,?_⟩
  constructor
  · intro v hv
    obtain ⟨p,_,harea,rfl⟩:=hv
    obtain ⟨q,hq⟩:=weightedArea_le_some_rainbow w hw p harea
    exact hq.trans (hmax q)
  · intro z hz
    by_contra! h
    obtain ⟨p,hp,harea,hlarge⟩:=weighted_strict_approximation w r hr (show 0<rainbowWeight w r-z by linarith)
    have H:=hz (show weightedArea w p∈weightedStrictValues w from ⟨p,hp,harea,rfl⟩)
    linarith

#print axioms weighted_triangle_supremum
end Radnaasumberel
