module

public import problems.radnaasumberel_weighted_hull_areas.lean.StrictApprox
public import problems.radnaasumberel_weighted_hull_areas.lean.HullConvexGeneral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace Radnaasumberel

lemma hullArea_nonneg (S:Set P) : 0≤hullArea S := measureReal_nonneg

lemma hullArea_pair (a b:P) : hullArea ({a,b}:Set P)=0 := by
  rw [show ({a,b}:Set P)=({a,b,b}:Set P) by simp,triArea_eq,triArea_zero_right]

/-- Upper semicontinuity of the area of a finite moving hull, obtained by
    comparison with closed thickenings of its limiting hull. -/
lemma hullArea_upper_eventually {ι:Type*} {p:ℝ→ι→P} (J:Finset ι)
    (hp:∀ i,ContinuousAt (fun ε=>p ε i) 0) {z:ℝ} (hz:hullArea (p 0 '' (↑J:Set ι))<z) :
    ∀ᶠ ε:ℝ in 𝓝 0,hullArea (p ε '' (↑J:Set ι))<z := by
  let K:=convexHull ℝ (p 0 '' (↑J:Set ι))
  have hK:IsCompact K:=(J.finite_toSet.image (p 0)).isCompact_convexHull ℝ
  have ht:=tendsto_measure_cthickening_of_isCompact (μ:=(volume:Measure P)) hK
  have htR:Tendsto (fun r:ℝ=>(volume:Measure P).real (cthickening r K)) (𝓝 0) (𝓝 (volume.real K)) :=
    (ENNReal.tendsto_toReal hK.measure_lt_top.ne).comp ht
  have hev:∀ᶠ r:ℝ in 𝓝 0,(volume:Measure P).real (cthickening r K)<z:=htR (gt_mem_nhds hz)
  obtain ⟨δ,hδ,hsub⟩:=Metric.mem_nhds_iff.mp hev
  let r:=δ/2
  have hr:0<r:=by dsimp [r];positivity
  have hrδ:r<δ:=by dsimp [r];linarith
  have hvol:(volume:Measure P).real (cthickening r K)<z:=hsub (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr];exact hrδ)
  have he:∀i∈J,∀ᶠ ε:ℝ in 𝓝 0,dist (p ε i) (p 0 i)≤r:=by
    intro i _
    have H:ContinuousAt (fun ε:ℝ=>dist (p ε i) (p 0 i)) 0 := (hp i).dist continuousAt_const
    have H':∀ᶠ ε:ℝ in 𝓝 0,dist (p ε i) (p 0 i)<r:=H.eventually (gt_mem_nhds (show dist (p 0 i) (p 0 i)<r by simpa using hr))
    exact H'.mono (fun _ h=>h.le)
  filter_upwards [Filter.eventually_all_finset J |>.mpr he] with ε hε
  have hS:p ε '' (↑J:Set ι)⊆cthickening r K:=by
    rintro _ ⟨i,hi,rfl⟩
    have hi0:p 0 i∈(p 0) '' (↑J:Set ι):=⟨i,hi,rfl⟩
    have hk0:p 0 i∈K:=subset_convexHull ℝ _ hi0
    exact closedBall_subset_cthickening hk0 r (hε i hi)
  have hh:=convexHull_min hS ((convex_convexHull ℝ _).cthickening r)
  exact (measureReal_mono hh (hK.isBounded.cthickening.measure_lt_top.ne)).trans_lt hvol

lemma cluster_subset_zero_or_full {n:ℕ} (r:Fin n→Fin 3) (J:Finset (Fin n)) :
    hullArea (cluster r 0 '' (↑J:Set (Fin n)))=0 ∨
      cluster r 0 '' (↑J:Set (Fin n))=({B 0,A,C}:Set P) := by
  let T:=cluster r 0 '' (↑J:Set (Fin n))
  have hsub:T⊆({B 0,A,C}:Set P):=by
    rintro _ ⟨i,_,rfl⟩;exact cluster_zero r i
  by_cases he:T=({B 0,A,C}:Set P)
  · exact Or.inr he
  · left
    have hn:¬({B 0,A,C}:Set P)⊆T:=fun h=>he (le_antisymm hsub h)
    obtain ⟨x,hx,hxT⟩:=Set.not_subset.mp hn
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    apply le_antisymm _ (hullArea_nonneg T)
    rcases hx with rfl|rfl|rfl
    · have h:T⊆({A,C}:Set P):=by intro p hp;have H:=hsub hp;simp only [mem_insert_iff,mem_singleton_iff] at H ⊢;rcases H with h|h|h <;> aesop
      exact (hullArea_mono_finite ((finite_singleton C).insert A) h).trans_eq (hullArea_pair A C)
    · have h:T⊆({B 0,C}:Set P):=by intro p hp;have H:=hsub hp;simp only [mem_insert_iff,mem_singleton_iff] at H ⊢;rcases H with h|h|h <;> aesop
      exact (hullArea_mono_finite ((finite_singleton C).insert (B 0)) h).trans_eq (hullArea_pair (B 0) C)
    · have h:T⊆({B 0,A}:Set P):=by intro p hp;have H:=hsub hp;simp only [mem_insert_iff,mem_singleton_iff] at H ⊢;rcases H with h|h|h <;> aesop
      exact (hullArea_mono_finite ((finite_singleton A).insert (B 0)) h).trans_eq (hullArea_pair (B 0) A)

theorem cluster_subset_tendsto {n:ℕ} (r:Fin n→Fin 3) (J:Finset (Fin n)) :
    Tendsto (fun ε:ℝ=>hullArea (cluster r ε '' (↑J:Set (Fin n)))) (𝓝 0)
      (𝓝 (hullArea (cluster r 0 '' (↑J:Set (Fin n))))) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    rcases cluster_subset_zero_or_full r J with hzero|hfull
    · rw [hzero] at hz
      exact Filter.Eventually.of_forall (fun t=>hz.trans_le (hullArea_nonneg _))
    · rw [hfull,ear_area] at hz
      have hb:B 0∈cluster r 0 '' (↑J:Set (Fin n)):=by rw [hfull];simp
      have ha:A∈cluster r 0 '' (↑J:Set (Fin n)):=by rw [hfull];simp
      have hc:C∈cluster r 0 '' (↑J:Set (Fin n)):=by rw [hfull];simp
      obtain ⟨i,hi,hbi⟩:=hb
      obtain ⟨j,hj,haj⟩:=ha
      obtain ⟨k,hk,hck⟩:=hc
      have H:=triArea_cont (cluster_continuous r i) (cluster_continuous r j) (cluster_continuous r k)
      have h0:triArea (cluster r 0 i) (cluster r 0 j) (cluster r 0 k)=1/2:=by
        rw [hbi,haj,hck,←triArea_eq,ear_area]
      have ht:=H.continuousAt.eventually (lt_mem_nhds (show z<triArea (cluster r 0 i) (cluster r 0 j) (cluster r 0 k) by rwa [h0]))
      filter_upwards [ht] with ε hε
      refine hε.trans_le ?_
      rw [←triArea_eq]
      apply hullArea_mono_finite (J.finite_toSet.image _)
      intro p hp
      simp only [mem_insert_iff,mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨i,hi,rfl⟩
      · exact ⟨j,hj,rfl⟩
      · exact ⟨k,hk,rfl⟩
  · intro z hz
    exact hullArea_upper_eventually J (fun i=>(cluster_continuous r i).continuousAt) hz

lemma subsetArea_dilate {ι:Type*} (p:ι→P) (J:Finset ι) (s:ℝ) :
    hullArea ((dilate s∘p) '' (↑J:Set ι))=s^2*hullArea (p '' (↑J:Set ι)) := by
  have he:(dilate s∘p) '' (↑J:Set ι)=dilate s '' (p '' (↑J:Set ι)):=by rw [Set.image_image];rfl
  rw [he,show dilate s=affineCols (0,0) (s,0) (0,s) by rfl,hullArea_affine,dilation_orient,abs_of_nonneg (sq_nonneg _)]

#print axioms cluster_subset_tendsto
#print axioms subsetArea_dilate
end Radnaasumberel
