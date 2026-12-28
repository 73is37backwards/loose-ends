module
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric Filter Topology
open scoped Convex
namespace HardyObstacleDetour

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite polygonal route is built out of actual straight segments in the
specified set. This is stronger than merely existence of a continuous path. -/
inductive PolyJoined (S : Set V) : V → V → Prop
  | edge {x y : V} (h : segment ℝ x y ⊆ S) : PolyJoined S x y
  | trans {x y z : V} (h₁ : PolyJoined S x y) (h₂ : PolyJoined S y z) : PolyJoined S x z

namespace PolyJoined

theorem refl {S : Set V} {x : V} (hx : x ∈ S) : PolyJoined S x x :=
  .edge (by simpa [segment_same] using hx)

theorem mono {S T : Set V} {x y : V} (h : PolyJoined S x y) (hst : S ⊆ T) :
    PolyJoined T x y := by
  induction h with
  | edge hs => exact .edge (hs.trans hst)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem symm {S : Set V} {x y : V} (h : PolyJoined S x y) : PolyJoined S y x := by
  induction h with
  | edge hs => exact .edge (by rwa [segment_symm])
  | trans _ _ h₁ h₂ => exact .trans h₂ h₁

theorem mem {S : Set V} {x y : V} (h : PolyJoined S x y) : x ∈ S ∧ y ∈ S := by
  induction h with
  | edge hs => exact ⟨hs (left_mem_segment ℝ _ _), hs (right_mem_segment ℝ _ _)⟩
  | trans _ _ h₁ h₂ => exact ⟨h₁.1, h₂.2⟩

theorem joinedIn {S : Set V} {x y : V} (h : PolyJoined S x y) : JoinedIn S x y := by
  induction h with
  | edge hs => exact JoinedIn.of_segment_subset hs
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

end PolyJoined

/-- Times at which the straight segment meets the closed obstacle. -/
def hitTimes (K : Set V) (x y : V) : Set ℝ :=
  Icc 0 1 ∩ (AffineMap.lineMap x y) ⁻¹' K

theorem lineMap_continuous (x y : V) : Continuous (AffineMap.lineMap x y : ℝ → V) := by
  change Continuous (fun t : ℝ => AffineMap.lineMap x y t)
  simp only [AffineMap.lineMap_apply_module']
  fun_prop

theorem hitTimes_compact {K : Set V} (hK : IsClosed K) (x y : V) :
    IsCompact (hitTimes K x y) :=
  isCompact_Icc.inter_right (hK.preimage (lineMap_continuous x y))

theorem hitTimes_convex {K : Set V} (hK : Convex ℝ K) (x y : V) :
    Convex ℝ (hitTimes K x y) :=
  (convex_Icc 0 1).inter (hK.affine_preimage (AffineMap.lineMap x y))

/-- If a straight segment hits a closed convex obstacle, the set of hitting
times is a closed interval, possibly a singleton. -/
theorem hitTimes_interval {K : Set V} (hc : IsClosed K) (hv : Convex ℝ K)
    (x y : V) (hne : (hitTimes K x y).Nonempty) :
    hitTimes K x y = Icc (sInf (hitTimes K x y)) (sSup (hitTimes K x y)) :=
  eq_Icc_of_connected_compact ((hitTimes_convex hv x y).isConnected hne)
    (hitTimes_compact hc x y)

/-- The first hit from an exterior endpoint has parameter >0 and lies on
the actual topological frontier. No convexity assumption on K is needed
for this first-hit assertion. -/
theorem first_hit_frontier {K : Set V} (hK : IsClosed K) {x y : V}
    (hx : x ∉ K) (hne : (hitTimes K x y).Nonempty) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ AffineMap.lineMap x y t ∈ frontier K ∧
      ∀ s ∈ hitTimes K x y, t ≤ s := by
  let T := hitTimes K x y
  have hcomp : IsCompact T := hitTimes_compact hK x y
  let t := sInf T
  have ht : t ∈ T := hcomp.sInf_mem hne
  have hmin : ∀ s ∈ T, t ≤ s := fun s hs => csInf_le hcomp.bddBelow hs
  have ht0 : 0 < t := by
    have hh : 0 ≤ t := ht.1.1
    by_contra! h
    have htzero : t = 0 := le_antisymm h hh
    apply hx
    simpa [htzero] using ht.2
  have hfront : AffineMap.lineMap x y t ∈ frontier K := by
    rw [frontier, hK.closure_eq]
    refine ⟨ht.2, ?_⟩
    intro hint
    have hpre : (AffineMap.lineMap x y) ⁻¹' interior K ∈ 𝓝 t :=
      ((isOpen_interior.preimage (lineMap_continuous x y)).mem_nhds hint)
    obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
    let s := (max 0 l + t) / 2
    have hm : max 0 l < t := max_lt_iff.mpr ⟨ht0, hlt⟩
    have hslt : s < t := by dsimp [s]; linarith
    have hsl : l < s := by
      have hh := le_max_right (0 : ℝ) l
      dsimp [s]; linarith
    have hs0 : 0 ≤ s := by
      have hh := le_max_left (0 : ℝ) l
      dsimp [s]; linarith
    have hsT : s ∈ T :=
      ⟨⟨hs0, hslt.le.trans ht.1.2⟩, show AffineMap.lineMap x y s ∈ K from interior_subset (show AffineMap.lineMap x y s ∈ interior K from hsub ⟨hsl, hslt.trans htu⟩)⟩
    exact (not_le_of_gt hslt) (hmin s hsT)
  exact ⟨t, ht0, ht.1.2, hfront, hmin⟩

/-- The subsegment up to first contact avoids the obstacle interior. -/
theorem segment_to_first_hit {K S : Set V} (hK : IsClosed K) {x y : V}
    (hx : x ∉ K) (hseg : segment ℝ x y ⊆ S)
    (hne : (hitTimes K x y).Nonempty) :
    ∃ z ∈ frontier K, segment ℝ x z ⊆ S \ interior K := by
  obtain ⟨t, ht0, ht1, hfront, hmin⟩ := first_hit_frontier hK hx hne
  refine ⟨AffineMap.lineMap x y t, hfront, ?_⟩
  rw [segment_eq_image_lineMap]
  rintro z ⟨s, hs, rfl⟩
  rw [AffineMap.lineMap_lineMap_right]
  have hst0 : 0 ≤ s*t := mul_nonneg hs.1 ht0.le
  have hst : s*t ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) ht0.le]
  have hst1 : s*t ≤ 1 := hst.trans ht1
  refine ⟨hseg (lineMap_mem_segment ℝ x y ⟨hst0,hst1⟩), ?_⟩
  by_cases he : s*t = t
  · rw [he]
    exact hfront.2
  · intro hint
    have htT : s*t ∈ hitTimes K x y := ⟨⟨hst0,hst1⟩,show AffineMap.lineMap x y (s*t) ∈ K from interior_subset hint⟩
    exact he (le_antisymm hst (hmin (s*t) htT))

/-- A point in the obstacle is temporarily routed to one fixed frontier point. -/
noncomputable def project (K : Set V) (q x : V) : V := by
  classical
  exact if x ∈ K then q else x

/-- Any segment in S can be replaced by a polygonal detour between projected
endpoints, removing the interior of a closed obstacle with polygonally
connected frontier. This handles segments whose vertices are inside K. -/
theorem project_segment_detour {K S : Set V} (hK : IsClosed K) (hKS : K ⊆ S)
    (q : V) (hq : q ∈ frontier K)
    (hfront : ∀ x ∈ frontier K, ∀ y ∈ frontier K, PolyJoined (frontier K) x y)
    {x y : V} (hseg : segment ℝ x y ⊆ S) :
    PolyJoined (S \ interior K) (project K q x) (project K q y) := by
  classical
  have hfrontsub : frontier K ⊆ S \ interior K := fun z hz =>
    ⟨hKS (hK.frontier_subset hz),hz.2⟩
  by_cases hHit : (hitTimes K x y).Nonempty
  · have hleft : PolyJoined (S \ interior K) (project K q x) q := by
      by_cases hx : x ∈ K
      · rw [project, ite_eq_left hx]
        exact PolyJoined.refl (hfrontsub hq)
      · rw [project, ite_eq_right hx]
        obtain ⟨z,hz,hxz⟩ := segment_to_first_hit hK hx hseg hHit
        exact (PolyJoined.edge hxz).trans ((hfront z hz q hq).mono hfrontsub)
    have hHit' : (hitTimes K y x).Nonempty := by
      obtain ⟨t, ht⟩ := hHit
      refine ⟨1-t, ⟨⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩, ?_⟩⟩
      change AffineMap.lineMap y x (1-t) ∈ K
      rw [AffineMap.lineMap_apply_one_sub]
      exact ht.2
    have hright : PolyJoined (S \ interior K) (project K q y) q := by
      by_cases hy : y ∈ K
      · rw [project, ite_eq_left hy]
        exact PolyJoined.refl (hfrontsub hq)
      · rw [project, ite_eq_right hy]
        have hsegy : segment ℝ y x ⊆ S := by rwa [segment_symm]
        obtain ⟨z,hz,hyz⟩ := segment_to_first_hit hK hy hsegy hHit'
        exact (PolyJoined.edge hyz).trans ((hfront z hz q hq).mono hfrontsub)
    exact hleft.trans hright.symm
  · have hx : x ∉ K := by
      intro hx
      exact hHit ⟨0,⟨⟨le_rfl,zero_le_one⟩,by simpa using hx⟩⟩
    have hy : y ∉ K := by
      intro hy
      exact hHit ⟨1,⟨⟨zero_le_one,le_rfl⟩,by simpa using hy⟩⟩
    rw [project, ite_eq_right hx, project, ite_eq_right hy]
    apply PolyJoined.edge
    intro z hz
    refine ⟨hseg hz, ?_⟩
    intro hzI
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact hHit ⟨t,⟨ht,show AffineMap.lineMap x y t ∈ K from interior_subset hzI⟩⟩

/-- Finite polygonal routes can be rerouted away from an obstacle interior
without losing polygonality. Boundary endpoints are restored explicitly. -/
theorem polygonal_remove_interior {K S : Set V} (hK : IsClosed K) (hKS : K ⊆ S)
    (q : V) (hq : q ∈ frontier K)
    (hfront : ∀ x ∈ frontier K, ∀ y ∈ frontier K, PolyJoined (frontier K) x y)
    {x y : V} (hroute : PolyJoined S x y)
    (hx : x ∉ interior K) (hy : y ∉ interior K) :
    PolyJoined (S \ interior K) x y := by
  classical
  have hproj : PolyJoined (S \ interior K) (project K q x) (project K q y) := by
    clear hx hy
    induction hroute with
    | edge hs => exact project_segment_detour hK hKS q hq hfront hs
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  have hfrontsub : frontier K ⊆ S \ interior K := fun z hz =>
    ⟨hKS (hK.frontier_subset hz),hz.2⟩
  have hxproj : PolyJoined (S \ interior K) x (project K q x) := by
    by_cases h : x ∈ K
    · rw [project, ite_eq_left h]
      exact (hfront x (by rw [frontier,hK.closure_eq]; exact ⟨h,hx⟩) q hq).mono hfrontsub
    · rw [project, ite_eq_right h]
      exact PolyJoined.refl (S := S \ interior K) ⟨hroute.mem.1,hx⟩
  have hyproj : PolyJoined (S \ interior K) y (project K q y) := by
    by_cases h : y ∈ K
    · rw [project, ite_eq_left h]
      exact (hfront y (by rw [frontier,hK.closure_eq]; exact ⟨h,hy⟩) q hq).mono hfrontsub
    · rw [project, ite_eq_right h]
      exact PolyJoined.refl (S := S \ interior K) ⟨hroute.mem.2,hy⟩
  exact hxproj.trans (hproj.trans hyproj.symm)

/-- Finite obstacle avoidance. The enlarged closed obstacles are pairwise
disjoint and contained in the buffer S. Endpoints avoid their interiors.
The output remains a finite polygonal route; taking smaller obstacles
inside the enlarged interiors leaves positive clearance from them. -/
theorem finite_polygonal_detour {I : Type*} [DecidableEq I] (s : Finset I)
    (S : Set V) (K : I → Set V) (q : I → V)
    (hClosed : ∀ i, IsClosed (K i)) (hSub : ∀ i, K i ⊆ S)
    (hDisj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hQ : ∀ i, q i ∈ frontier (K i))
    (hFront : ∀ i, ∀ x ∈ frontier (K i), ∀ y ∈ frontier (K i),
      PolyJoined (frontier (K i)) x y)
    {x y : V} (hroute : PolyJoined S x y)
    (hx : ∀ i ∈ s, x ∉ interior (K i))
    (hy : ∀ i ∈ s, y ∉ interior (K i)) :
    PolyJoined {z | z ∈ S ∧ ∀ i ∈ s, z ∉ interior (K i)} x y := by
  induction s using Finset.induction_on with
  | empty => exact hroute.mono (by intro z hz; simp [hz])
  | @insert i s hi ih =>
    let T := {z | z ∈ S ∧ ∀ j ∈ s, z ∉ interior (K j)}
    have old : PolyJoined T x y := ih
      (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
    have hKT : K i ⊆ T := by
      intro z hz
      refine ⟨hSub i hz, ?_⟩
      intro j hj hzi
      have hne : i ≠ j := by intro h; exact hi (h ▸ hj)
      exact Set.disjoint_left.mp (hDisj i j hne) hz (interior_subset hzi)
    have hnew := polygonal_remove_interior (hClosed i) hKT (q i) (hQ i) (hFront i)
      old (hx i (Finset.mem_insert_self _ _)) (hy i (Finset.mem_insert_self _ _))
    apply hnew.mono
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · simpa [h] using hz.2
    · exact hz.1.2 j h

/-- A convex buffer with finite pairwise disjoint enlarged obstacles admits
polygonal detours avoiding all smaller obstacles strictly inside them. -/
theorem convex_buffer_avoids_smaller {I : Type*} [DecidableEq I] (s : Finset I)
    (S : Set V) (K A : I → Set V) (q : I → V)
    (hc : Convex ℝ S) (hClosed : ∀ i, IsClosed (K i))
    (hSub : ∀ i, K i ⊆ S) (hSmall : ∀ i, A i ⊆ interior (K i))
    (hDisj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hQ : ∀ i, q i ∈ frontier (K i))
    (hFront : ∀ i, ∀ x ∈ frontier (K i), ∀ y ∈ frontier (K i),
      PolyJoined (frontier (K i)) x y)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : ∀ i ∈ s, x ∉ interior (K i))
    (hy : ∀ i ∈ s, y ∉ interior (K i)) :
    PolyJoined {z | z ∈ S ∧ ∀ i ∈ s, z ∉ A i} x y := by
  have hh := finite_polygonal_detour s S K q hClosed hSub hDisj hQ hFront
    (PolyJoined.edge (hc.segment_subset hxS hyS)) hx hy
  exact hh.mono (fun z hz => ⟨hz.1, fun i hi h => hz.2 i hi (hSmall i h)⟩)

/-! Explicit coordinate-box frontier routes in dimension three. -/

abbrev BoxV := Fin 3 → ℝ

def box (lo hi : BoxV) : Set BoxV := Set.univ.pi (fun i => Icc (lo i) (hi i))

theorem mem_box {lo hi x : BoxV} : x ∈ box lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp [box]
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

theorem box_closed (lo hi : BoxV) : IsClosed (box lo hi) :=
  isClosed_set_pi (fun _ _ => isClosed_Icc)

theorem box_convex (lo hi : BoxV) : Convex ℝ (box lo hi) :=
  convex_pi (fun _ _ => convex_Icc _ _)

theorem box_interior (lo hi : BoxV) :
    interior (box lo hi) = Set.univ.pi (fun i => Ioo (lo i) (hi i)) := by
  unfold box
  rw [interior_pi_set (Set.finite_univ : (Set.univ : Set (Fin 3)).Finite)]
  simp_rw [interior_Icc]

theorem mem_box_frontier {lo hi x : BoxV} :
    x ∈ frontier (box lo hi) ↔ x ∈ box lo hi ∧
      ∃ i, x i = lo i ∨ x i = hi i := by
  rw [frontier, (box_closed lo hi).closure_eq, box_interior]
  simp only [Set.mem_sdiff, Set.mem_pi, mem_univ, forall_const, mem_Ioo]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    push Not at h
    obtain ⟨i, hi⟩ := h.2
    have hh := mem_box.mp h.1 i
    by_cases hlt : lo i < x i
    · exact ⟨i,Or.inr (le_antisymm hh.2 (hi hlt))⟩
    · exact ⟨i,Or.inl (le_antisymm (le_of_not_gt hlt) hh.1)⟩
  · rintro ⟨hb,i,hi⟩
    refine ⟨hb, ?_⟩
    intro hint
    rcases hi with h | h
    · exact (ne_of_lt (hint i).1) h.symm
    · exact (ne_of_lt (hint i).2) h

/-- The segment between two points on any one common coordinate face stays
entirely on the box frontier. -/
theorem same_face_segment {lo hi x y : BoxV} (i : Fin 3)
    (hx : x ∈ box lo hi) (hy : y ∈ box lo hi)
    (hxy : x i = y i) (hface : x i = lo i ∨ x i = hi i) :
    segment ℝ x y ⊆ frontier (box lo hi) := by
  intro z hz
  have hb := (box_convex lo hi).segment_subset hx hy hz
  refine mem_box_frontier.mpr ⟨hb, i, ?_⟩
  have hzi : z i = x i := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    simp [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, ← hxy]
    ring
  simpa [hzi] using hface

/-- Every box-frontier point reaches the lower corner in at most two
straight coordinate-face segments, in dimension three. -/
theorem frontier_to_corner {lo hi x : BoxV} (hlo : ∀ i, lo i ≤ hi i)
    (hx : x ∈ frontier (box lo hi)) : PolyJoined (frontier (box lo hi)) x lo := by
  classical
  obtain ⟨hxb, i, hiFace⟩ := mem_box_frontier.mp hx
  let c := Function.update lo i (x i)
  have hc : c ∈ box lo hi := by
    apply mem_box.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa [c] using mem_box.mp hxb i
    · simp [c, Function.update_of_ne hj, hlo j]
  have hcorner : lo ∈ box lo hi := mem_box.mpr (fun j => ⟨le_rfl,hlo j⟩)
  have hseg1 : PolyJoined (frontier (box lo hi)) x c :=
    PolyJoined.edge (same_face_segment i hxb hc (by simp [c]) hiFace)
  obtain ⟨j,hji⟩ := exists_ne i
  have hseg2 : PolyJoined (frontier (box lo hi)) c lo := by
    apply PolyJoined.edge
    apply same_face_segment j hc hcorner
    · simp [c, Function.update_of_ne hji]
    · left
      simp [c, Function.update_of_ne hji]
  exact hseg1.trans hseg2

theorem box_frontier_polygonally_connected {lo hi : BoxV} (hlo : ∀ i, lo i ≤ hi i)
    (x y : BoxV) (hx : x ∈ frontier (box lo hi)) (hy : y ∈ frontier (box lo hi)) :
    PolyJoined (frontier (box lo hi)) x y :=
  (frontier_to_corner hlo hx).trans (frontier_to_corner hlo hy).symm

theorem box_frontier_path_connected {lo hi : BoxV} (hlo : ∀ i, lo i ≤ hi i) :
    IsPathConnected (frontier (box lo hi)) := by
  have hcorner : lo ∈ frontier (box lo hi) := mem_box_frontier.mpr
    ⟨mem_box.mpr (fun j => ⟨le_rfl,hlo j⟩), 0, Or.inl rfl⟩
  exact ⟨lo, hcorner, fun x hx => (box_frontier_polygonally_connected hlo lo x hcorner hx).joinedIn⟩

/-- Affine maps preserve finite polygonal routes, because they map each
entire straight segment to the segment of its endpoints. -/
theorem PolyJoined.affine_image {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ᵃ[ℝ] W) {S : Set V} {x y : V} (h : PolyJoined S x y) :
    PolyJoined (f '' S) (f x) (f y) := by
  induction h with
  | edge hs =>
    apply PolyJoined.edge
    rw [← image_segment]
    exact Set.image_mono hs
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Translated, rotated and rescaled boxes, represented by continuous affine
equivalences, retain polygonally connected topological frontiers. -/
theorem affine_box_frontier_polygonally_connected (e : BoxV ≃ᴬ[ℝ] V)
    {lo hi : BoxV} (hlo : ∀ i, lo i ≤ hi i)
    (x y : V) (hx : x ∈ frontier (e '' box lo hi))
    (hy : y ∈ frontier (e '' box lo hi)) :
    PolyJoined (frontier (e '' box lo hi)) x y := by
  have hf : e '' frontier (box lo hi) = frontier (e '' box lo hi) :=
    e.toHomeomorph.image_frontier _
  rw [← hf] at hx hy
  obtain ⟨x₀,hx₀,rfl⟩ := hx
  obtain ⟨y₀,hy₀,rfl⟩ := hy
  have hh := (box_frontier_polygonally_connected hlo x₀ y₀ hx₀ hy₀).affine_image
    e.toAffineEquiv.toAffineMap
  change PolyJoined (e '' frontier (box lo hi)) (e x₀) (e y₀) at hh
  rwa [hf] at hh

/-- Concrete affine-box family detour: the enlarged boxes are arbitrary
continuous affine images of 3D rectangular boxes; the smaller obstacles
are contained in their interiors. -/
theorem affine_box_family_detour {I : Type*} [DecidableEq I] (s : Finset I)
    (S : Set V) (A : I → Set V) (lo hi : I → BoxV)
    (e : I → (BoxV ≃ᴬ[ℝ] V))
    (hlo : ∀ i j, lo i j ≤ hi i j) (hc : Convex ℝ S)
    (hSub : ∀ i, e i '' box (lo i) (hi i) ⊆ S)
    (hSmall : ∀ i, A i ⊆ interior (e i '' box (lo i) (hi i)))
    (hDisj : ∀ i j, i ≠ j → Disjoint (e i '' box (lo i) (hi i))
      (e j '' box (lo j) (hi j)))
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : ∀ i ∈ s, x ∉ interior (e i '' box (lo i) (hi i)))
    (hy : ∀ i ∈ s, y ∉ interior (e i '' box (lo i) (hi i))) :
    PolyJoined {z | z ∈ S ∧ ∀ i ∈ s, z ∉ A i} x y := by
  let K := fun i => e i '' box (lo i) (hi i)
  let q := fun i => e i (lo i)
  have hClosed : ∀ i, IsClosed (K i) := fun i =>
    (e i).toHomeomorph.isClosedMap _ (box_closed _ _)
  have hQ : ∀ i, q i ∈ frontier (K i) := by
    intro i
    change e i (lo i) ∈ frontier (e i '' box (lo i) (hi i))
    rw [← (show e i '' frontier (box (lo i) (hi i)) =
      frontier (e i '' box (lo i) (hi i)) from (e i).toHomeomorph.image_frontier _)]
    exact ⟨lo i, mem_box_frontier.mpr
      ⟨mem_box.mpr (fun j => ⟨le_rfl,hlo i j⟩),0,Or.inl rfl⟩,rfl⟩
  exact convex_buffer_avoids_smaller s S K A q hc hClosed hSub hSmall hDisj hQ
    (fun i x hx y hy => affine_box_frontier_polygonally_connected (e i) (hlo i) x y hx hy) hxS hyS hx hy

/-! Exact segment cost and compact-region uniform bound. -/
open MeasureTheory intervalIntegral

/-- Quasihyperbolic integral along an affine segment. The segment speed is
constant dist(x,y), so this is its exact cost for positive clearance d. -/
noncomputable def segmentDensity (d : V → ℝ) (x y : V) (t : ℝ) : ℝ :=
  dist x y / d (AffineMap.lineMap x y t)

noncomputable def segmentCost (d : V → ℝ) (x y : V) : ℝ :=
  ∫ t in (0:ℝ)..1, segmentDensity d x y t

theorem segment_compact (x y : V) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (lineMap_continuous x y)

/-- Every compact segment inside a positive continuous clearance region has a
positive minimum clearance. -/
theorem segment_positive_clearance {S : Set V} {d : V → ℝ} {x y : V}
    (hd : ContinuousOn d S) (hpos : ∀ z ∈ S, 0 < d z)
    (hseg : segment ℝ x y ⊆ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ segment ℝ x y, c ≤ d z := by
  obtain ⟨z,hz,hmin⟩ := (segment_compact x y).exists_isMinOn
    ⟨x,left_mem_segment ℝ x y⟩ (hd.mono hseg)
  exact ⟨d z,hpos z (hseg hz),hmin⟩

theorem segmentDensity_integrable {S : Set V} {d : V → ℝ} {x y : V}
    (hd : ContinuousOn d S) (hpos : ∀ z ∈ S, 0 < d z)
    (hseg : segment ℝ x y ⊆ S) :
    IntervalIntegrable (segmentDensity d x y) volume 0 1 := by
  have hmap : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) S :=
    fun t ht => hseg (lineMap_mem_segment ℝ x y ht)
  have hc : ContinuousOn (fun t : ℝ => d (AffineMap.lineMap x y t)) (Icc 0 1) :=
    hd.comp (lineMap_continuous x y).continuousOn hmap
  have hcont : ContinuousOn (segmentDensity d x y) (Icc 0 1) :=
    continuousOn_const.div hc (fun t ht => (hpos _ (hmap ht)).ne')
  exact ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hcont)

theorem segmentCost_nonneg {S : Set V} {d : V → ℝ} {x y : V}
    (hpos : ∀ z ∈ S, 0 < d z) (hseg : segment ℝ x y ⊆ S) :
    0 ≤ segmentCost d x y := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  exact div_nonneg dist_nonneg (hpos _ (hseg (lineMap_mem_segment ℝ x y ht))).le

/-- Quantitative segment cost bound from a uniform positive clearance. -/
theorem segmentCost_le_of_clearance {S : Set V} {d : V → ℝ} {x y : V} {c : ℝ}
    (hd : ContinuousOn d S) (hpos : ∀ z ∈ S, 0 < d z)
    (hseg : segment ℝ x y ⊆ S) (hc : 0 < c)
    (hclear : ∀ z ∈ segment ℝ x y, c ≤ d z) :
    segmentCost d x y ≤ dist x y / c := by
  have hi := segmentDensity_integrable hd hpos hseg
  calc
    _ ≤ ∫ t in (0:ℝ)..1, dist x y / c :=
      integral_mono_on zero_le_one hi
        (continuous_const.intervalIntegrable _ _)
        (fun t ht => div_le_div_of_nonneg_left dist_nonneg hc
          (hclear _ (lineMap_mem_segment ℝ x y ht)))
    _ = _ := by simp

/-- A finite polygonal path with its exact sum of quasihyperbolic segment
integrals. Each edge explicitly records integrability. This does not claim
that any continuous path has finite length. -/
inductive PolyCost (S : Set V) (d : V → ℝ) : V → V → ℝ → Prop
  | edge {x y : V} (hseg : segment ℝ x y ⊆ S)
      (hint : IntervalIntegrable (segmentDensity d x y) volume 0 1) :
      PolyCost S d x y (segmentCost d x y)
  | trans {x y z : V} {a b : ℝ} (h₁ : PolyCost S d x y a)
      (h₂ : PolyCost S d y z b) : PolyCost S d x z (a+b)

theorem polyCost_of_polygonal {S : Set V} {d : V → ℝ} {x y : V}
    (hd : ContinuousOn d S) (hpos : ∀ z ∈ S, 0 < d z)
    (h : PolyJoined S x y) :
    ∃ C : ℝ, 0 ≤ C ∧ PolyCost S d x y C := by
  induction h with
  | edge hs =>
    exact ⟨_,segmentCost_nonneg hpos hs,PolyCost.edge hs (segmentDensity_integrable hd hpos hs)⟩
  | trans _ _ h₁ h₂ =>
    obtain ⟨a,ha,h₁'⟩ := h₁
    obtain ⟨b,hb,h₂'⟩ := h₂
    exact ⟨a+b,add_nonneg ha hb,h₁'.trans h₂'⟩

/-- A local segment to the center of a clearance ball of half radius has
cost at most one. -/
theorem local_segment_cost {S : Set V} {d : V → ℝ}
    (hd : LipschitzWith 1 d) (hpos : ∀ z ∈ S, 0 < d z)
    (hball : ∀ x ∈ S, ball x (d x) ⊆ S)
    {x z : V} (hx : x ∈ S) (hz : z ∈ ball x (d x / 2)) :
    segment ℝ z x ⊆ S ∧ segmentCost d z x ≤ 1 ∧
      PolyCost S d z x (segmentCost d z x) := by
  have hdx : 0 < d x := hpos x hx
  have hc : 0 < d x / 2 := by positivity
  have hsegBall : segment ℝ z x ⊆ ball x (d x / 2) :=
    (convex_ball x (d x / 2)).segment_subset hz (mem_ball_self hc)
  have hseg : segment ℝ z x ⊆ S :=
    hsegBall.trans ((ball_subset_ball (by linarith)).trans (hball x hx))
  have hclear : ∀ w ∈ segment ℝ z x, d x / 2 ≤ d w := by
    intro w hw
    have hh := hd.dist_le_mul w x
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
    have hwl : dist w x < d x / 2 := hsegBall hw
    have hlow := (abs_le.mp hh).1
    linarith
  refine ⟨hseg,?_,PolyCost.edge hseg
    (segmentDensity_integrable hd.continuous.continuousOn hpos hseg)⟩
  exact (segmentCost_le_of_clearance hd.continuous.continuousOn hpos hseg hc hclear).trans
    ((div_le_iff₀ hc).2 (by simpa using hz.le))

/-- Compact-region uniform path-cost lemma: if each point of a compact
region admits a finite polygonal route to anchor, then there is a uniform
finite bound on exact polygonal k-cost. A finite cover by half-clearance
balls suffices; no uniformity of the initial pointwise routes is assumed. -/
theorem compact_region_uniform_cost {S U : Set V} {d : V → ℝ} (anchor : V)
    (hU : IsCompact U) (hUS : U ⊆ S) (hd : LipschitzWith 1 d)
    (hpos : ∀ z ∈ S, 0 < d z) (hball : ∀ x ∈ S, ball x (d x) ⊆ S)
    (hconnect : ∀ x ∈ U, PolyJoined S x anchor) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∃ L : ℝ, L ≤ C ∧ PolyCost S d z anchor L := by
  classical
  have hpt : ∀ z : U, ∃ L : ℝ, 0 ≤ L ∧ PolyCost S d z.1 anchor L :=
    fun z => polyCost_of_polygonal hd.continuous.continuousOn hpos (hconnect z z.2)
  choose L hL0 hLpath using hpt
  let B : U → Set V := fun x => ball x.1 (d x.1 / 2)
  obtain ⟨t,ht⟩ := hU.elim_finite_subcover B (fun _ => isOpen_ball) (by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (by positivity [hpos z (hUS hz)])⟩)
  let C := 1 + ∑ i ∈ t, L i
  have hC : 0 ≤ C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ i ∈ t, L i := Finset.sum_nonneg fun i _ => hL0 i
    linarith
  refine ⟨C,hC,?_⟩
  intro z hz
  obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp (ht hz)
  have hh := local_segment_cost hd hpos hball (hUS i.2) hiz
  refine ⟨segmentCost d z i.1 + L i,?_,hh.2.2.trans (hLpath i)⟩
  have hLs : L i ≤ ∑ j ∈ t, L j := Finset.single_le_sum (fun j _ => hL0 j) hi
  dsimp [C]
  linarith [hh.2.1]

/-- Specialization to actual distance from a nonempty closed complement:
compact regions inside Ω with polygonal routes to an anchor have uniform
finite quasihyperbolic polygonal cost. -/
theorem compact_region_uniform_complement_cost {F U : Set V} (anchor : V)
    (hF : IsClosed F) (hFne : F.Nonempty) (hU : IsCompact U) (hUF : U ⊆ Fᶜ)
    (hconnect : ∀ x ∈ U, PolyJoined Fᶜ x anchor) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ U, ∃ L : ℝ, L ≤ C ∧
      PolyCost Fᶜ (fun x => infDist x F) z anchor L := by
  exact compact_region_uniform_cost anchor hU hUF (lipschitz_infDist_pt F)
    (fun z hz => (hF.notMem_iff_infDist_pos hFne).mp hz)
    (fun _ _ => ball_infDist_subset_compl) hconnect

end HardyObstacleDetour

#print axioms HardyObstacleDetour.hitTimes_interval
#print axioms HardyObstacleDetour.first_hit_frontier
#print axioms HardyObstacleDetour.segment_to_first_hit
#print axioms HardyObstacleDetour.project_segment_detour
#print axioms HardyObstacleDetour.polygonal_remove_interior

#print axioms HardyObstacleDetour.finite_polygonal_detour
#print axioms HardyObstacleDetour.convex_buffer_avoids_smaller
#print axioms HardyObstacleDetour.box_closed
#print axioms HardyObstacleDetour.box_convex
#print axioms HardyObstacleDetour.box_interior
#print axioms HardyObstacleDetour.mem_box_frontier
#print axioms HardyObstacleDetour.same_face_segment
#print axioms HardyObstacleDetour.frontier_to_corner
#print axioms HardyObstacleDetour.box_frontier_polygonally_connected
#print axioms HardyObstacleDetour.box_frontier_path_connected

#print axioms HardyObstacleDetour.PolyJoined.affine_image
#print axioms HardyObstacleDetour.affine_box_frontier_polygonally_connected
#print axioms HardyObstacleDetour.affine_box_family_detour

#print axioms HardyObstacleDetour.segment_compact
#print axioms HardyObstacleDetour.segment_positive_clearance
#print axioms HardyObstacleDetour.segmentDensity_integrable
#print axioms HardyObstacleDetour.segmentCost_nonneg
#print axioms HardyObstacleDetour.segmentCost_le_of_clearance
#print axioms HardyObstacleDetour.polyCost_of_polygonal
#print axioms HardyObstacleDetour.local_segment_cost
#print axioms HardyObstacleDetour.compact_region_uniform_cost
#print axioms HardyObstacleDetour.compact_region_uniform_complement_cost

end AvkhadievHardyProblem8
