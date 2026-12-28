module
public import problems.avkhadiev_hardy_problem8.lean.HardyObstacleDetour
public import problems.avkhadiev_hardy_problem8.lean.HardyQuantitativeOverlap
public import problems.avkhadiev_hardy_problem8.lean.HardyFixedGrid
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric MeasureTheory
open scoped ENNReal BigOperators
namespace HardyQuantitativeDetour
open HardyObstacleDetour
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A polygonal path with its exact Euclidean arclength: every edge contributes
the actual distance of the endpoints, not just an upper bound. -/
inductive PolyLength (S : Set V) : V → V → ℝ → Prop
  | edge {x y : V} (h : segment ℝ x y ⊆ S) : PolyLength S x y (dist x y)
  | trans {x y z : V} {a b : ℝ} (h₁ : PolyLength S x y a)
      (h₂ : PolyLength S y z b) : PolyLength S x z (a+b)

namespace PolyLength

theorem nonneg {S : Set V} {x y : V} {L : ℝ} (h : PolyLength S x y L) :
    0 ≤ L := by
  induction h with
  | edge _ => exact dist_nonneg
  | trans _ _ h₁ h₂ => exact add_nonneg h₁ h₂

theorem mono {S T : Set V} {x y : V} {L : ℝ} (h : PolyLength S x y L) (hST : S ⊆ T) :
    PolyLength T x y L := by
  induction h with
  | edge hseg => exact .edge (hseg.trans hST)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂

theorem symm {S : Set V} {x y : V} {L : ℝ} (h : PolyLength S x y L) :
    PolyLength S y x L := by
  induction h with
  | @edge x y hseg =>
    rw [dist_comm]
    exact .edge (by rwa [segment_symm])
  | @trans x y z a b _ _ h₁ h₂ =>
    rw [add_comm]
    exact h₂.trans h₁

/-- True polygonal quasihyperbolic cost, bounded by length / clearance. -/
theorem polyCost_le {S : Set V} {d : V → ℝ} {x y : V} {L c : ℝ}
    (h : PolyLength S x y L) (hd : ContinuousOn d S) (hc : 0 < c)
    (hclear : ∀ z ∈ S, c ≤ d z) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ L / c ∧ PolyCost S d x y C := by
  have hp : ∀ z ∈ S, 0 < d z := fun z hz => hc.trans_le (hclear z hz)
  induction h with
  | edge hseg =>
    exact ⟨_, segmentCost_nonneg hp hseg,
      segmentCost_le_of_clearance hd hp hseg hc (fun z hz => hclear z (hseg hz)),
      .edge hseg (segmentDensity_integrable hd hp hseg)⟩
  | trans _ _ h₁ h₂ =>
    obtain ⟨C₁,h₁₀,h₁le,h₁p⟩ := h₁
    obtain ⟨C₂,h₂₀,h₂le,h₂p⟩ := h₂
    exact ⟨C₁+C₂, add_nonneg h₁₀ h₂₀,
      by rw [add_div]; exact add_le_add h₁le h₂le, h₁p.trans h₂p⟩

end PolyLength

/-- The box-frontier corner construction uses exactly two segments.
The image is an actual affine box, and the length is measured in V. -/
theorem affine_frontier_to_corner_len (e : BoxV ≃ᴬ[ℝ] V)
    {lo hi : BoxV} (hlo : ∀ i, lo i ≤ hi i)
    (D : ℝ) (hD : ∀ x ∈ e '' box lo hi, ∀ y ∈ e '' box lo hi, dist x y ≤ D)
    (x : V) (hx : x ∈ frontier (e '' box lo hi)) :
    ∃ L : ℝ, L ≤ 2*D ∧ PolyLength (frontier (e '' box lo hi)) x (e lo) L := by
  classical
  have hf : e '' frontier (box lo hi) = frontier (e '' box lo hi) :=
    e.toHomeomorph.image_frontier _
  rw [← hf] at hx
  obtain ⟨x₀,hx₀,rfl⟩ := hx
  obtain ⟨hxb,i,hiFace⟩ := mem_box_frontier.mp hx₀
  let c := Function.update lo i (x₀ i)
  have hc : c ∈ box lo hi := by
    apply mem_box.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa [c] using mem_box.mp hxb i
    · simp [c, Function.update_of_ne hj, hlo j]
  have hcorner : lo ∈ box lo hi := mem_box.mpr (fun j => ⟨le_rfl,hlo j⟩)
  have hseg1 := same_face_segment i hxb hc (by simp [c]) hiFace
  obtain ⟨j,hji⟩ := exists_ne i
  have hseg2 : segment ℝ c lo ⊆ frontier (box lo hi) := by
    apply same_face_segment j hc hcorner
    · simp [c, Function.update_of_ne hji]
    · left
      simp [c, Function.update_of_ne hji]
  have hmap (p q : BoxV) (hpq : segment ℝ p q ⊆ frontier (box lo hi)) :
      segment ℝ (e p) (e q) ⊆ frontier (e '' box lo hi) := by
    have hh := Set.image_mono (f := e.toAffineEquiv.toAffineMap) hpq
    rw [image_segment] at hh
    change segment ℝ (e p) (e q) ⊆ e '' frontier (box lo hi) at hh
    rwa [hf] at hh
  refine ⟨dist (e x₀) (e c) + dist (e c) (e lo), ?_,
    (PolyLength.edge (hmap _ _ hseg1)).trans (.edge (hmap _ _ hseg2))⟩
  have h1 := hD (e x₀) ⟨x₀,hxb,rfl⟩ (e c) ⟨c,hc,rfl⟩
  have h2 := hD (e c) ⟨c,hc,rfl⟩ (e lo) ⟨lo,hcorner,rfl⟩
  linarith

/-- Boundary points of a single affine box can be connected by no more than
four actual segments, with total length bounded by four times its diameter. -/
theorem affine_box_boundary_len (e : BoxV ≃ᴬ[ℝ] V)
    {lo hi : BoxV} (hlo : ∀ i, lo i ≤ hi i)
    (D : ℝ) (hD : ∀ x ∈ e '' box lo hi, ∀ y ∈ e '' box lo hi, dist x y ≤ D)
    (x y : V) (hx : x ∈ frontier (e '' box lo hi))
    (hy : y ∈ frontier (e '' box lo hi)) :
    ∃ L : ℝ, L ≤ 4*D ∧ PolyLength (frontier (e '' box lo hi)) x y L := by
  obtain ⟨L,hL,hp⟩ := affine_frontier_to_corner_len e hlo D hD x hx
  obtain ⟨M,hM,hq⟩ := affine_frontier_to_corner_len e hlo D hD y hy
  exact ⟨L+M, by linarith, hp.trans hq.symm⟩

/-- The subsegment of a straight path between two ordered parameters. -/
theorem subsegment_eq (x y : V) {u v : ℝ} (huv : u ≤ v) :
    segment ℝ (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) =
      (AffineMap.lineMap x y) '' Icc u v := by
  rw [← segment_eq_Icc huv, image_segment]

/-- The exact length of this straight subsegment. -/
theorem subsegment_length (x y : V) {u v : ℝ} (huv : u ≤ v) :
    dist (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) =
      (v-u)*dist x y := by
  rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv)]
  ring

/-- Finite closed, pairwise separated parameter intervals can be replaced
once each. The rest of the route is made of the actual straight pieces.
This avoids any loss from repeatedly rerouting already modified edges. -/
theorem ordered_interval_routing {I : Type*} [DecidableEq I] (s : Finset I)
    (a b : I → ℝ) (x y : V) (S : Set V) (u v M : ℝ) (huv : u ≤ v)
    (hrange : ∀ i ∈ s, u ≤ a i ∧ a i ≤ b i ∧ b i ≤ v)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i < a j ∨ b j < a i)
    (hline : ∀ t ∈ Icc u v, (∀ i ∈ s, t ∉ Ioo (a i) (b i)) →
      AffineMap.lineMap x y t ∈ S)
    (hbridge : ∀ i ∈ s, ∃ L : ℝ, L ≤ M ∧
      PolyLength S (AffineMap.lineMap x y (a i)) (AffineMap.lineMap x y (b i)) L) :
    ∃ L : ℝ, L ≤ (v-u)*dist x y + (s.card : ℝ)*M ∧
      PolyLength S (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) L := by
  classical
  induction s using Finset.strongInductionOn generalizing u v with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,himin⟩ := s.exists_min_image a hn
      have hir := hrange i hi
      let t := s.erase i
      have ht : t ⊂ s := Finset.erase_ssubset hi
      have htmem (j : I) (hj : j ∈ t) : j ∈ s := (Finset.mem_erase.mp hj).2
      have htsep (j : I) (hj : j ∈ t) : b i < a j := by
        have hmin := himin j (htmem j hj)
        have hne := (Finset.mem_erase.mp hj).1
        rcases hsep i hi j (htmem j hj) hne.symm with h|h
        · exact h
        · have hh := (hrange j (htmem j hj)).2.1
          linarith
      have hpre : segment ℝ (AffineMap.lineMap x y u)
          (AffineMap.lineMap x y (a i)) ⊆ S := by
        rw [subsegment_eq x y hir.1]
        rintro z ⟨r,hr,rfl⟩
        apply hline r ⟨hr.1, hr.2.trans (hir.2.1.trans hir.2.2)⟩
        intro j hj hj'
        have hh := himin j hj
        linarith [hr.2,hj'.1]
      obtain ⟨L,hL,hp⟩ := hbridge i hi
      have hpost : ∀ r ∈ Icc (b i) v, (∀ j ∈ t, r ∉ Ioo (a j) (b j)) →
          AffineMap.lineMap x y r ∈ S := by
        intro r hr hr'
        apply hline r ⟨hir.1.trans (hir.2.1.trans hr.1),hr.2⟩
        intro j hj
        by_cases he : j = i
        · subst j
          exact fun h => (not_lt_of_ge hr.1) h.2
        · exact hr' j (Finset.mem_erase.mpr ⟨he,hj⟩)
      obtain ⟨N,hN,hq⟩ := ih t ht (b i) v hir.2.2
        (fun j hj => ⟨(htsep j hj).le,(hrange j (htmem j hj)).2⟩)
        (fun j hj k hk hne => hsep j (htmem j hj) k (htmem k hk) hne)
        hpost (fun j hj => hbridge j (htmem j hj))
      have hc : (t.card : ℝ)+1 = (s.card : ℝ) := by
        have hh := Finset.card_erase_add_one hi
        exact_mod_cast hh
      refine ⟨(dist (AffineMap.lineMap x y u) (AffineMap.lineMap x y (a i)) + L) + N,
        ?_, (PolyLength.trans (.edge hpre) hp).trans hq⟩
      rw [subsegment_length x y hir.1]
      have hnon := mul_nonneg (sub_nonneg.mpr hir.2.1) (dist_nonneg : 0 ≤ dist x y)
      have hcM := congrArg (fun r : ℝ => r*M) hc
      nlinarith [hcM]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hseg : segment ℝ (AffineMap.lineMap x y u) (AffineMap.lineMap x y v) ⊆ S := by
        rw [subsegment_eq x y huv]
        rintro z ⟨r,hr,rfl⟩
        exact hline r hr (by simp [he])
      exact ⟨_, by rw [he, subsegment_length x y huv]; simp, .edge hseg⟩

/-- The first and last hit of a closed convex obstacle are frontier points,
provided both original endpoints are outside the closed obstacle. -/
theorem hit_endpoints_frontier {K : Set V} (hK : IsClosed K)
    (x y : V) (hx : x ∉ K) (hy : y ∉ K) (hne : (hitTimes K x y).Nonempty) :
    AffineMap.lineMap x y (sInf (hitTimes K x y)) ∈ frontier K ∧
    AffineMap.lineMap x y (sSup (hitTimes K x y)) ∈ frontier K := by
  let T := hitTimes K x y
  have hc := hitTimes_compact hK x y
  obtain ⟨t,ht0,ht1,htf,htmin⟩ := first_hit_frontier hK hx hne
  have htT : t ∈ T := ⟨⟨ht0.le,ht1⟩,hK.frontier_subset htf⟩
  have hmin : sInf T = t := le_antisymm (csInf_le hc.bddBelow htT)
    (htmin _ (hc.sInf_mem hne))
  have hne' : (hitTimes K y x).Nonempty := by
    obtain ⟨r,hr⟩ := hne
    refine ⟨1-r, ⟨⟨by linarith [hr.1.2], by linarith [hr.1.1]⟩, ?_⟩⟩
    change AffineMap.lineMap y x (1-r) ∈ K
    rw [AffineMap.lineMap_apply_one_sub]
    exact hr.2
  obtain ⟨r,hr0,hr1,hrf,hrmin⟩ := first_hit_frontier hK hy hne'
  have hrT : 1-r ∈ T := by
    refine ⟨⟨by linarith, by linarith⟩,?_⟩
    change AffineMap.lineMap x y (1-r) ∈ K
    rw [AffineMap.lineMap_apply_one_sub]
    exact hK.frontier_subset hrf
  have hsup : sSup T = 1-r := by
    refine le_antisymm (csSup_le hne ?_) (le_csSup hc.bddAbove hrT)
    intro q hq
    have hh : 1-q ∈ hitTimes K y x := by
      refine ⟨⟨by linarith [hq.1.2],by linarith [hq.1.1]⟩,?_⟩
      change AffineMap.lineMap y x (1-q) ∈ K
      rw [AffineMap.lineMap_apply_one_sub]
      exact hq.2
    have h := hrmin _ hh
    linarith
  change AffineMap.lineMap x y (sInf T) ∈ frontier K ∧ AffineMap.lineMap x y (sSup T) ∈ frontier K
  rw [hmin,hsup,AffineMap.lineMap_apply_one_sub]
  exact ⟨htf,hrf⟩

open Classical in
/-- Single pass along the original segment: only the obstacles actually hit
are detoured, each at most once; all remaining pieces are straight. -/
theorem finite_convex_detour_length {I : Type*} [DecidableEq I]
    (s : Finset I) (K : I → Set V) (S : Set V) (M : ℝ)
    (hClosed : ∀ i, IsClosed (K i)) (hConvex : ∀ i, Convex ℝ (K i))
    (hDisj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hSub : ∀ i ∈ s, K i ⊆ S)
    (hBridge : ∀ i ∈ s, ∀ x ∈ frontier (K i), ∀ y ∈ frontier (K i),
      ∃ L ≤ M, PolyLength (frontier (K i)) x y L)
    (x y : V) (hseg : segment ℝ x y ⊆ S)
    (hx : ∀ i ∈ s, x ∉ K i) (hy : ∀ i ∈ s, y ∉ K i) :
    ∃ L ≤ dist x y + ((s.filter (fun i => (hitTimes (K i) x y).Nonempty)).card : ℝ)*M,
      PolyLength {z | z ∈ S ∧ ∀ i ∈ s, z ∉ interior (K i)} x y L := by
  classical
  let T : Finset I := s.filter (fun i => (hitTimes (K i) x y).Nonempty)
  let a := fun i => sInf (hitTimes (K i) x y)
  let b := fun i => sSup (hitTimes (K i) x y)
  let W := {z | z ∈ S ∧ ∀ i ∈ s, z ∉ interior (K i)}
  have hT (i : I) (hi : i ∈ T) : i ∈ s ∧ (hitTimes (K i) x y).Nonempty :=
    Finset.mem_filter.mp hi
  have hEq (i : I) (hi : i ∈ T) : hitTimes (K i) x y = Icc (a i) (b i) :=
    hitTimes_interval (hClosed i) (hConvex i) x y (hT i hi).2
  have ha (i : I) (hi : i ∈ T) : a i ∈ hitTimes (K i) x y :=
    (hitTimes_compact (hClosed i) x y).sInf_mem (hT i hi).2
  have hb (i : I) (hi : i ∈ T) : b i ∈ hitTimes (K i) x y :=
    (hitTimes_compact (hClosed i) x y).sSup_mem (hT i hi).2
  have hfront (i : I) (hi : i ∈ T) :
      AffineMap.lineMap x y (a i) ∈ frontier (K i) ∧
      AffineMap.lineMap x y (b i) ∈ frontier (K i) :=
    hit_endpoints_frontier (hClosed i) x y (hx i (hT i hi).1) (hy i (hT i hi).1) (hT i hi).2
  have hrange (i : I) (hi : i ∈ T) : 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 := by
    refine ⟨(ha i hi).1.1, ?_, (hb i hi).1.2⟩
    have hh := ha i hi
    rw [hEq i hi] at hh
    exact hh.2
  have hsep (i : I) (hi : i ∈ T) (j : I) (hj : j ∈ T) (hne : i ≠ j) :
      b i < a j ∨ b j < a i := by
    by_contra! h
    let r := max (a i) (a j)
    have hri : r ∈ hitTimes (K i) x y := by
      rw [hEq i hi]
      exact ⟨le_max_left _ _, max_le (hrange i hi).2.1 h.1⟩
    have hrj : r ∈ hitTimes (K j) x y := by
      rw [hEq j hj]
      exact ⟨le_max_right _ _, max_le h.2 (hrange j hj).2.1⟩
    exact (Set.disjoint_left.mp (hDisj i j hne) hri.2 hrj.2)
  have hline (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
      (hfree : ∀ i ∈ T, r ∉ Ioo (a i) (b i)) : AffineMap.lineMap x y r ∈ W := by
    refine ⟨hseg (lineMap_mem_segment ℝ x y hr), ?_⟩
    intro i hi hInt
    have hrHit : r ∈ hitTimes (K i) x y := ⟨hr,show AffineMap.lineMap x y r ∈ K i from interior_subset hInt⟩
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi,⟨r,hrHit⟩⟩
    rw [hEq i hiT] at hrHit
    have he : r = a i ∨ r = b i := by
      by_contra! h
      exact hfree i hiT ⟨lt_of_le_of_ne hrHit.1 h.1.symm,lt_of_le_of_ne hrHit.2 h.2⟩
    rcases he with he|he
    · rw [he] at hInt
      exact (hfront i hiT).1.2 hInt
    · rw [he] at hInt
      exact (hfront i hiT).2.2 hInt
  have hbridge (i : I) (hi : i ∈ T) : ∃ L ≤ M,
      PolyLength W (AffineMap.lineMap x y (a i)) (AffineMap.lineMap x y (b i)) L := by
    obtain ⟨L,hL,hpath⟩ := hBridge i (hT i hi).1 _ (hfront i hi).1 _ (hfront i hi).2
    refine ⟨L,hL,hpath.mono ?_⟩
    intro z hz
    have hzK := (hClosed i).frontier_subset hz
    refine ⟨hSub i (hT i hi).1 hzK,?_⟩
    intro j hj hzInt
    by_cases he : j = i
    · subst j
      exact hz.2 hzInt
    · exact Set.disjoint_left.mp (hDisj i j (fun hh => he hh.symm)) hzK (interior_subset hzInt)
  obtain ⟨L,hL,hpath⟩ := ordered_interval_routing T a b x y W 0 1 M zero_le_one
    hrange hsep hline hbridge
  exact ⟨L,by simpa [T] using hL,by simpa [W] using hpath⟩

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Lebesgue volume of coordinate boxes in the genuine Euclidean 3-space. -/
def coordBox (lo hi : E) : Set E := {x | ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

theorem coordBox_closed (lo hi : E) : IsClosed (coordBox lo hi) := by
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i => Icc (lo i) (hi i))
  have hB : IsClosed B := isClosed_set_pi (fun _ _ => isClosed_Icc)
  have heq : coordBox lo hi = WithLp.ofLp ⁻¹' B := by
    ext x
    simp [coordBox, B]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [heq]
  exact hB.preimage (PiLp.continuous_ofLp _ _)

theorem coordBox_volume (lo hi : E) :
    volume (coordBox lo hi) = ∏ i : Fin 3, ENNReal.ofReal (hi i-lo i) := by
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun i => Icc (lo i) (hi i))
  have hB : MeasurableSet B := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
  have heq : coordBox lo hi = WithLp.ofLp ⁻¹' B := by
    ext x
    simp [coordBox, B]
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hB.nullMeasurableSet]
  unfold B
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]

def prism (l : ℝ) : Set E :=
  coordBox (WithLp.toLp 2 ![-l,-l,-l]) (WithLp.toLp 2 ![l,l,0])

theorem prism_volume (l : ℝ) (hl : 0 < l) : volume (prism l) = ENNReal.ofReal (4*l^3) := by
  unfold prism
  rw [coordBox_volume, Fin.prod_univ_three]
  change ENNReal.ofReal (l-(-l))*ENNReal.ofReal (l-(-l))*ENNReal.ofReal (0-(-l)) = _
  rw [show l-(-l)=2*l by ring, show 0-(-l)=l by ring]
  rw [← ENNReal.ofReal_mul (show 0 ≤ 2*l by positivity),← ENNReal.ofReal_mul (show 0 ≤ 2*l*(2*l) by positivity)]
  congr 1
  ring

/-- Translated rotated prisms retain the exact volume 4ℓ³. -/
theorem affine_prism_volume (l : ℝ) (hl : 0 < l) (e : E ≃ₗᵢ[ℝ] E) (z : E) :
    volume ((fun x => z+e x) '' prism l) = ENNReal.ofReal (4*l^3) := by
  let f : E ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addLeft z)
  have hf : MeasurePreserving f := (measurePreserving_add_left volume z).comp e.measurePreserving
  have hP : IsClosed (prism l) := coordBox_closed _ _
  have hm : MeasurableSet (f '' prism l) := (f.isClosedMap _ hP).measurableSet
  have h := hf.measure_preimage hm.nullMeasurableSet
  rw [Set.preimage_image_eq _ f.injective, prism_volume l hl] at h
  exact h.symm

def cube (x : E) (l : ℝ) : Set E :=
  coordBox (WithLp.toLp 2 (fun i => x i-5*l))
    (WithLp.toLp 2 (fun i => x i+5*l))

theorem cube_volume (x : E) (l : ℝ) (hl : 0 < l) :
    volume (cube x l) = ENNReal.ofReal ((10*l)^3) := by
  unfold cube
  rw [coordBox_volume]
  have hdiff (i : Fin 3) : x i+5*l-(x i-5*l) = 10*l := by ring
  change (∏ i : Fin 3, ENNReal.ofReal (x i+5*l-(x i-5*l))) = _
  simp only [hdiff, Fin.prod_univ_three]
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ 10*l)]
  ring

theorem mem_cube_of_dist (x y : E) (l : ℝ) (hy : dist x y ≤ 5*l) :
    y ∈ cube x l := by
  intro i
  have hi := (PiLp.dist_apply_le y x i).trans (by rw [dist_comm])
  change x i - 5*l ≤ y i ∧ y i ≤ x i+5*l
  rw [Real.dist_eq] at hi
  obtain ⟨h1,h2⟩ := abs_le.mp hi
  constructor <;> linarith

/-- Equal-volume disjoint prisms within the cube have cardinality at most 250. -/
theorem cube_packing {I : Type*} [DecidableEq I] (s : Finset I)
    (A : I → Set E) (x : E) (l : ℝ) (hl : 0 < l)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (hvol : ∀ i ∈ s, volume (A i) = ENNReal.ofReal (4*l^3))
    (hsub : ∀ i ∈ s, A i ⊆ cube x l) : s.card ≤ 250 := by
  have hp : (↑s : Set I).PairwiseDisjoint A := fun i hi j hj hne => hpair i hi j hj hne
  have hsum : ∑ i ∈ s, volume (A i) =
      (s.card : ℝ≥0∞) * ENNReal.ofReal (4*l^3) := by
    rw [Finset.sum_congr rfl hvol]
    simp
  have hle : volume (⋃ i ∈ s,A i) ≤ volume (cube x l) := measure_mono (iUnion₂_subset hsub)
  rw [measure_biUnion_finset hp hmeas, hsum, cube_volume x l hl] at hle
  have hnot1 : (s.card : ℝ≥0∞) * ENNReal.ofReal (4*l^3) ≠ ⊤ := by finiteness
  have hnot2 : ENNReal.ofReal ((10*l)^3) ≠ ⊤ := by finiteness
  have hreal := (ENNReal.toReal_le_toReal hnot1 hnot2).mpr hle
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ 4*l^3 by positivity),
    ENNReal.toReal_ofReal (show 0≤(10*l)^3 by positivity)] at hreal
  have hh : (s.card : ℝ) ≤ 250 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4*l^3 by positivity)
    linarith [show (10*l)^3=250*(4*l^3) by ring]
  exact_mod_cast hh

open Classical in
/-- Every prism whose enlarged box intersects a subsegment of length at most ℓ
is in the same side-10ℓ cube. This converts the volume theorem to a count
of actually intersected enlarged obstacles. -/
theorem piece_hit_packing {I : Type*} [DecidableEq I] (s : Finset I)
    (A K : I → Set E) (x y : E) (l : ℝ) (hl : 0 < l) (hxy : dist x y ≤ l)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (hvol : ∀ i ∈ s, volume (A i) = ENNReal.ofReal (4*l^3))
    (hAK : ∀ i ∈ s, A i ⊆ K i)
    (hdiam : ∀ i ∈ s, ∀ p ∈ K i, ∀ q ∈ K i, dist p q ≤ 4*l) :
    (s.filter (fun i => (hitTimes (K i) x y).Nonempty)).card ≤ 250 := by
  classical
  let t := s.filter (fun i => (hitTimes (K i) x y).Nonempty)
  have ht (i : I) (hi : i ∈ t) := Finset.mem_filter.mp hi
  refine cube_packing t A x l hl ?_ ?_ ?_ ?_
  · intro i hi
    exact hmeas i (ht i hi).1
  · intro i hi j hj hne
    exact hpair i (ht i hi).1 j (ht j hj).1 hne
  · intro i hi
    exact hvol i (ht i hi).1
  · intro i hi z hz
    obtain ⟨r,hr⟩ := (ht i hi).2
    have hrx : dist x (AffineMap.lineMap x y r) ≤ l := by
      rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg hr.1.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.1.2) (dist_nonneg : 0 ≤ dist x y)]
    have hrK : AffineMap.lineMap x y r ∈ K i := hr.2
    have hzr := hdiam i (ht i hi).1 _ hrK _ (hAK i (ht i hi).1 hz)
    apply mem_cube_of_dist
    linarith [dist_triangle x (AffineMap.lineMap x y r) z]

/-- The uniform N-piece subdivision of [0,1] covers every parameter. -/
theorem parameter_partition (N : ℕ) (hN : 0 < N) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ j : Fin N, r ∈ Icc ((j : ℝ)/N) (((j : ℝ)+1)/N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  by_cases h : r = 1
  · let j : Fin N := ⟨N-1, by omega⟩
    refine ⟨j, ?_⟩
    have hc : (j : ℝ) = (N : ℝ)-1 := Nat.cast_pred hN
    rw [h, mem_Icc, hc]
    exact ⟨(div_le_iff₀ hn).2 (by linarith), (le_div_iff₀ hn).2 (by linarith)⟩
  · have hlt : r < 1 := lt_of_le_of_ne hr.2 h
    let j : Fin N := ⟨⌊r*N⌋₊, (Nat.floor_lt (mul_nonneg hr.1 hn.le)).2 (by nlinarith)⟩
    refine ⟨j,?_,?_⟩
    · exact (div_le_iff₀ hn).2 (Nat.floor_le (mul_nonneg hr.1 hn.le))
    · exact (le_div_iff₀ hn).2 (Nat.lt_floor_add_one (r*N)).le

open Classical in
/-- At most 250N enlarged boxes can intersect a segment partitioned into
N pieces of length no more than ℓ. No unproved hypothesis on the total
number of hit boxes appears in this theorem. -/
theorem segment_hit_count {I : Type*} [DecidableEq I] (s : Finset I)
    (A K : I → Set E) (x y : E) (l : ℝ) (hl : 0 < l)
    (N : ℕ) (hN : 0 < N) (hlen : dist x y ≤ N*l)
    (hmeas : ∀ i ∈ s, MeasurableSet (A i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j))
    (hvol : ∀ i ∈ s, volume (A i) = ENNReal.ofReal (4*l^3))
    (hAK : ∀ i ∈ s, A i ⊆ K i)
    (hdiam : ∀ i ∈ s, ∀ p ∈ K i, ∀ q ∈ K i, dist p q ≤ 4*l) :
    (s.filter (fun i => (hitTimes (K i) x y).Nonempty)).card ≤ 250*N := by
  classical
  let T := s.filter (fun i => (hitTimes (K i) x y).Nonempty)
  let a := fun j : Fin N => AffineMap.lineMap x y ((j : ℝ)/N)
  let b := fun j : Fin N => AffineMap.lineMap x y (((j : ℝ)+1)/N)
  let U := fun j : Fin N => s.filter (fun i => (hitTimes (K i) (a j) (b j)).Nonempty)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hsub : T ⊆ Finset.univ.biUnion U := by
    intro i hi
    obtain ⟨his,r,hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,hj⟩ := parameter_partition N hN r hr.1
    have hp : AffineMap.lineMap x y r ∈ segment ℝ (a j) (b j) := by
      unfold a b
      rw [subsegment_eq x y (by gcongr; linarith)]
      exact ⟨r,hj,rfl⟩
    rw [segment_eq_image_lineMap] at hp
    obtain ⟨t,ht,hteq⟩ := hp
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _, Finset.mem_filter.mpr ⟨his,⟨t,ht,?_⟩⟩⟩
    change AffineMap.lineMap (a j) (b j) t ∈ K i
    rw [hteq]
    exact hr.2
  have hcard (j : Fin N) : (U j).card ≤ 250 := by
    have hh : dist (a j) (b j) ≤ l := by
      unfold a b
      rw [subsegment_length x y (by gcongr; linarith)]
      have he : (((j : ℝ)+1)/N) - ((j : ℝ)/N) = 1/(N : ℝ) := by ring
      rw [he, one_div, mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using hlen)
    exact piece_hit_packing s A K _ _ l hl hh hmeas hpair hvol hAK hdiam
  calc
    T.card ≤ (Finset.univ.biUnion U).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)), (U j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin N)), 250 := Finset.sum_le_sum (fun j _ => hcard j)
    _ = _ := by simp [Nat.mul_comm]

/-- Enlarge the original prism by σ along every coordinate face. -/
def enlargedPrism (l σ : ℝ) : Set E :=
  coordBox (WithLp.toLp 2 ![-l-σ,-l-σ,-l-σ])
    (WithLp.toLp 2 ![l+σ,l+σ,σ])

theorem prism_subset_enlarged (l σ : ℝ) (hσ : 0 ≤ σ) :
    prism l ⊆ enlargedPrism l σ := by
  intro x hx i
  have hh := hx i
  fin_cases i <;> simp at hh ⊢ <;>
    constructor <;> linarith [hh.1,hh.2]

/-- Conservative diameter bound 4ℓ, from the actual three side lengths. -/
theorem enlargedPrism_diameter (l σ : ℝ) (hl : 0 < l)
    (hσ : 0 ≤ σ) (hsmall : σ ≤ l/16) (p q : E)
    (hp : p ∈ enlargedPrism l σ) (hq : q ∈ enlargedPrism l σ) :
    dist p q ≤ 4*l := by
  have hcoord (i : Fin 3) : |p i-q i| ≤ (if i=2 then l+2*σ else 2*l+2*σ) := by
    have hh := hp i
    have hh' := hq i
    fin_cases i <;> simp at hh hh' ⊢ <;>
      rw [abs_le] <;> constructor <;> linarith [hh.1,hh.2,hh'.1,hh'.2]
  rw [dist_eq_norm]
  have hs : ‖p-q‖^2 ≤ (4*l)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0 := (sq_le_sq₀ (abs_nonneg _) (show 0≤2*l+2*σ by positivity)).2
      (show |p 0-q 0| ≤ 2*l+2*σ by simpa using hcoord 0)
    have h1 := (sq_le_sq₀ (abs_nonneg _) (show 0≤2*l+2*σ by positivity)).2
      (show |p 1-q 1| ≤ 2*l+2*σ by simpa using hcoord 1)
    have h2 := (sq_le_sq₀ (abs_nonneg _) (show 0≤l+2*σ by positivity)).2
      (show |p 2-q 2| ≤ l+2*σ by simpa using hcoord 2)
    rw [sq_abs] at h0 h1 h2
    change (p 0-q 0)^2+(p 1-q 1)^2+(p 2-q 2)^2 ≤ _
    have hb0 : (2*l+2*σ)^2 ≤ (17*l/8)^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
    have hb2 : (l+2*σ)^2 ≤ (9*l/8)^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hs

/-- An open metric ball of radius σ about a point in the original prism is
contained in the enlarged prism, including all of its faces. -/
theorem ball_prism_enlarged (l σ : ℝ) (p : E) (hp : p ∈ prism l) :
    ball p σ ⊆ enlargedPrism l σ := by
  intro q hq i
  have hd : dist q p < σ := hq
  have hh := (PiLp.dist_apply_le q p i).trans_lt hd
  rw [Real.dist_eq] at hh
  have hb := hp i
  fin_cases i <;> simp at hb hh ⊢ <;>
    have h := abs_lt.mp hh
    <;> constructor <;> linarith [hb.1,hb.2,h.1,h.2]

theorem outside_enlarged_clearance (l σ : ℝ) (p q : E) (hp : p ∈ prism l)
    (hq : q ∉ interior (enlargedPrism l σ)) : σ ≤ dist q p := by
  by_contra! h
  have hball : ball p σ ⊆ interior (enlargedPrism l σ) :=
    interior_maximal (ball_prism_enlarged l σ p hp) isOpen_ball
  exact hq (hball h)

/-- The rotated translated expanded box has the same quantitative diameter. -/
theorem affine_enlarged_diameter (l σ : ℝ) (hl : 0 < l)
    (hσ : 0 ≤ σ) (hsmall : σ ≤ l/16) (e : E ≃ₗᵢ[ℝ] E) (z : E)
    (p q : E) (hp : p ∈ (fun t => z+e t) '' enlargedPrism l σ)
    (hq : q ∈ (fun t => z+e t) '' enlargedPrism l σ) :
    dist p q ≤ 4*l := by
  obtain ⟨p₀,hp₀,rfl⟩ := hp
  obtain ⟨q₀,hq₀,rfl⟩ := hq
  rw [dist_add_left, e.isometry.dist_eq]
  exact enlargedPrism_diameter l σ hl hσ hsmall p₀ q₀ hp₀ hq₀

/-- The outside of a rotated translated expanded box is at distance at least σ
from its original prism. -/
theorem affine_enlarged_clearance (l σ : ℝ) (e : E ≃ₗᵢ[ℝ] E) (z : E)
    (p q : E) (hp : p ∈ (fun t => z+e t) '' prism l)
    (hq : q ∉ interior ((fun t => z+e t) '' enlargedPrism l σ)) :
    σ ≤ dist q p := by
  let f : E ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addLeft z)
  have heq : ∀ t, f t = z+e t := fun _ => rfl
  change p ∈ f '' prism l at hp
  obtain ⟨p₀,hp₀,rfl⟩ := hp
  have hd : dist (f.symm q) p₀ = dist q (f p₀) := by
    calc
      _ = dist (f (f.symm q)) (f p₀) := by simp only [heq,dist_add_left,e.isometry.dist_eq]
      _ = _ := by rw [f.apply_symm_apply]
  rw [← hd]
  apply outside_enlarged_clearance l σ _ _ hp₀
  intro h
  apply hq
  change q ∈ interior (f '' enlargedPrism l σ)
  rw [← f.image_interior]
  exact ⟨f.symm q,h,f.apply_symm_apply q⟩

/-- Clamping a real coordinate to its original interval moves it at most σ. -/
theorem clamp_interval (lo hi σ x : ℝ) (hlo : lo ≤ hi)
    (hx : lo-σ ≤ x ∧ x ≤ hi+σ) (hσ : 0 ≤ σ) :
    lo ≤ max lo (min hi x) ∧ max lo (min hi x) ≤ hi ∧
      |x - max lo (min hi x)| ≤ σ := by
  refine ⟨le_max_left _ _, max_le hlo (min_le_left _ _), ?_⟩
  rw [abs_le]
  by_cases h : x ≤ hi
  · rw [min_eq_right h]
    by_cases h' : lo ≤ x
    · rw [max_eq_right h', sub_self]
      exact ⟨by linarith,hσ⟩
    · rw [max_eq_left (le_of_not_ge h')]
      exact ⟨by linarith [hx.1],by linarith⟩
  · rw [min_eq_left (le_of_not_ge h), max_eq_right hlo]
    exact ⟨by linarith,by linarith [hx.2]⟩

/-- Each point in an enlarged prism is within 2σ of a point in the original
prism. This slightly relaxes the sharp √3σ bound. -/
theorem enlarged_near_original (l σ : ℝ) (hl : 0 < l) (hσ : 0 ≤ σ)
    (q : E) (hq : q ∈ enlargedPrism l σ) :
    ∃ p ∈ prism l, dist q p ≤ 2*σ := by
  let p : E := WithLp.toLp 2 (fun i : Fin 3 => max (-l) (min (if i=2 then 0 else l) (q i)))
  have hp (i : Fin 3) : -l ≤ p i ∧ p i ≤ (if i=2 then 0 else l) ∧ |q i-p i| ≤ σ := by
    have hh := hq i
    fin_cases i
    · exact clamp_interval (-l) l σ (q 0) (by linarith) hh hσ
    · exact clamp_interval (-l) l σ (q 1) (by linarith) hh hσ
    · exact clamp_interval (-l) 0 σ (q 2) (by linarith) (by simpa using hh) hσ
  refine ⟨p,?_,?_⟩
  · intro i
    have hh := hp i
    fin_cases i <;> exact ⟨hh.1,hh.2.1⟩
  · rw [dist_eq_norm]
    have hs : ‖q-p‖^2 ≤ (2*σ)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 := (sq_le_sq₀ (abs_nonneg _) hσ).2 (hp 0).2.2
      have h1 := (sq_le_sq₀ (abs_nonneg _) hσ).2 (hp 1).2.2
      have h2 := (sq_le_sq₀ (abs_nonneg _) hσ).2 (hp 2).2.2
      rw [sq_abs] at h0 h1 h2
      change (q 0-p 0)^2+(q 1-p 1)^2+(q 2-p 2)^2 ≤ _
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hs

theorem affine_enlarged_near_original (l σ : ℝ) (hl : 0 < l) (hσ : 0 ≤ σ)
    (e : E ≃ₗᵢ[ℝ] E) (z : E) (q : E)
    (hq : q ∈ (fun t => z+e t) '' enlargedPrism l σ) :
    ∃ p ∈ (fun t => z+e t) '' prism l, dist q p ≤ 2*σ := by
  obtain ⟨q₀,hq₀,rfl⟩ := hq
  obtain ⟨p,hp,hd⟩ := enlarged_near_original l σ hl hσ _ hq₀
  refine ⟨z+e p,⟨p,hp,rfl⟩,?_⟩
  rwa [dist_add_left,e.isometry.dist_eq]

/-- A separation exceeding 4σ between original prisms ensures pairwise
disjoint closed expanded boxes, even under independent rotations. -/
theorem enlarged_disjoint_of_gap (l σ gap : ℝ) (hl : 0 < l) (hσ : 0 ≤ σ)
    (hgap : 4*σ < gap) (e f : E ≃ₗᵢ[ℝ] E) (x y : E)
    (hsep : ∀ p ∈ (fun t => x+e t) '' prism l, ∀ q ∈ (fun t => y+f t) '' prism l,
      gap ≤ dist p q) :
    Disjoint ((fun t => x+e t) '' enlargedPrism l σ)
      ((fun t => y+f t) '' enlargedPrism l σ) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨p,hp,hd⟩ := affine_enlarged_near_original l σ hl hσ e x z hz
  obtain ⟨q,hq,hd'⟩ := affine_enlarged_near_original l σ hl hσ f y z hz'
  have h := hsep p hp q hq
  have ht := dist_triangle p z q
  rw [dist_comm p z] at ht
  linarith

/-- The same affine map written in the coordinate type of the box module. -/
def affineFrame (e : E ≃ₗᵢ[ℝ] E) (z : E) : BoxV ≃ᴬ[ℝ] E :=
  (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.trans
    e.toContinuousLinearEquiv).toContinuousAffineEquiv).trans
    (ContinuousAffineEquiv.constVAdd ℝ E z)

theorem affineFrame_apply (e : E ≃ₗᵢ[ℝ] E) (z : E) (x : BoxV) :
    affineFrame e z x = z+e (WithLp.toLp 2 x) := rfl

theorem affine_enlarged_eq (l σ : ℝ) (e : E ≃ₗᵢ[ℝ] E) (z : E) :
    (fun t => z+e t) '' enlargedPrism l σ =
      affineFrame e z '' box ![-l-σ,-l-σ,-l-σ] ![l+σ,l+σ,σ] := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨WithLp.ofLp q, ?_, ?_⟩
    · exact mem_box.mpr hq
    · rw [affineFrame_apply]
  · rintro ⟨q,hq,rfl⟩
    refine ⟨WithLp.toLp 2 q, ?_, ?_⟩
    · exact mem_box.mp hq
    · rw [affineFrame_apply]

def familyPrism {I : Type*} (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l : ℝ)
    (i : I) : Set E := (fun t => z i+e i t) '' prism l

def familyEnlarged {I : Type*} (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ : ℝ)
    (i : I) : Set E := (fun t => z i+e i t) '' enlargedPrism l σ

theorem familyPrism_closed {I : Type*} (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l : ℝ)
    (i : I) : IsClosed (familyPrism e z l i) := by
  let f : E ≃ₜ E := (e i).toHomeomorph.trans (Homeomorph.addLeft (z i))
  exact f.isClosedMap _ (coordBox_closed _ _)

theorem familyEnlarged_closed {I : Type*} (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ : ℝ)
    (i : I) : IsClosed (familyEnlarged e z l σ i) := by
  let f : E ≃ₜ E := (e i).toHomeomorph.trans (Homeomorph.addLeft (z i))
  exact f.isClosedMap _ (coordBox_closed _ _)

theorem familyEnlarged_convex {I : Type*} (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ : ℝ)
    (i : I) : Convex ℝ (familyEnlarged e z l σ i) := by
  unfold familyEnlarged
  rw [affine_enlarged_eq]
  exact (box_convex _ _).affine_image (affineFrame (e i) (z i)).toAffineEquiv.toAffineMap

/-- Assembly: geometric separation of the actual original prisms, their
equal volumes and expanded diameters imply an explicit length bound for
detouring the entire original segment. -/
theorem affine_family_detour_bound {I : Type*} [DecidableEq I] (s : Finset I)
    (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ gap : ℝ) (hl : 0 < l)
    (hσ : 0 ≤ σ) (hsmall : σ ≤ l/16) (hgap : 4*σ < gap)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ familyPrism e z l i, ∀ q ∈ familyPrism e z l j,
      gap ≤ dist p q) (S : Set E)
    (hSub : ∀ i ∈ s, familyEnlarged e z l σ i ⊆ S)
    (x y : E) (hseg : segment ℝ x y ⊆ S)
    (hx : ∀ i ∈ s, x ∉ familyEnlarged e z l σ i)
    (hy : ∀ i ∈ s, y ∉ familyEnlarged e z l σ i)
    (N : ℕ) (hN : 0 < N) (hlen : dist x y ≤ N*l) :
    ∃ L ≤ dist x y + 4000*(N:ℝ)*l,
      PolyLength {q | q ∈ S ∧ ∀ i ∈ s, q ∉ interior (familyEnlarged e z l σ i)} x y L := by
  classical
  let A := familyPrism e z l
  let K := familyEnlarged e z l σ
  have hD (i : I) : ∀ p ∈ K i, ∀ q ∈ K i, dist p q ≤ 4*l :=
    fun p hp q hq => affine_enlarged_diameter l σ hl hσ hsmall (e i) (z i) p q hp hq
  have hAK (i : I) : A i ⊆ K i :=
    Set.image_mono (prism_subset_enlarged l σ hσ)
  have hDisj (i j : I) (hne : i ≠ j) : Disjoint (K i) (K j) :=
    enlarged_disjoint_of_gap l σ gap hl hσ hgap (e i) (e j) (z i) (z j) (hsep i j hne)
  have hDisjA (i j : I) (hne : i ≠ j) : Disjoint (A i) (A j) :=
    (hDisj i j hne).mono (hAK i) (hAK j)
  have hcount := segment_hit_count s A K x y l hl N hN hlen
    (fun i _ => (familyPrism_closed e z l i).measurableSet)
    (fun i _ j _ hne => hDisjA i j hne)
    (fun i _ => affine_prism_volume l hl (e i) (z i))
    (fun i _ => hAK i) (fun i _ => hD i)
  have hbridge (i : I) (_hi : i ∈ s) (p : E) (hp : p ∈ frontier (K i)) (q : E)
      (hq : q ∈ frontier (K i)) :
      ∃ L ≤ 16*l, PolyLength (frontier (K i)) p q L := by
    have heq : K i = affineFrame (e i) (z i) '' box ![-l-σ,-l-σ,-l-σ] ![l+σ,l+σ,σ] :=
      affine_enlarged_eq l σ (e i) (z i)
    have hlo : ∀ j : Fin 3, (![-l-σ,-l-σ,-l-σ] : BoxV) j ≤ (![(l+σ),l+σ,σ] : BoxV) j := by
      intro j
      fin_cases j <;> simp <;> linarith
    have hdiam := hD i
    rw [heq] at hp hq hdiam ⊢
    obtain ⟨L,hL,hp⟩ := affine_box_boundary_len (affineFrame (e i) (z i)) hlo
      (4*l) hdiam p q hp hq
    exact ⟨L,by linarith,hp⟩
  obtain ⟨L,hL,hpath⟩ := finite_convex_detour_length s K S (16*l)
    (familyEnlarged_closed e z l σ) (familyEnlarged_convex e z l σ)
    hDisj hSub hbridge x y hseg hx hy
  have hc : ((s.filter (fun i => (hitTimes (K i) x y).Nonempty)).card : ℝ) ≤ 250*(N:ℝ) := by
    exact_mod_cast hcount
  have hm := mul_le_mul_of_nonneg_right hc (show 0≤16*l by positivity)
  exact ⟨L,by linarith [hL,hm],hpath⟩

theorem polyCost_mono {S T : Set V} {d : V → ℝ} {x y : V} {C : ℝ}
    (h : PolyCost S d x y C) (hST : S ⊆ T) : PolyCost T d x y C := by
  induction h with
  | edge hseg hint => exact .edge (hseg.trans hST) hint
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- If the buffer separates every external complementary point from the
route, the affine-box result gives an actual quasihyperbolic path. The
external condition is a geometric separation premise for other periodic
copies or generations, not an assumption on the path length. -/
theorem affine_family_detour_cost {I : Type*} [DecidableEq I] (s : Finset I)
    (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ gap : ℝ) (hl : 0 < l)
    (hσ : 0 < σ) (hsmall : σ ≤ l/16) (hgap : 4*σ < gap)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ familyPrism e z l i, ∀ q ∈ familyPrism e z l j,
      gap ≤ dist p q) (S F : Set E) (hF : IsClosed F) (hFne : F.Nonempty)
    (hSub : ∀ i ∈ s, familyEnlarged e z l σ i ⊆ S)
    (hMeet : ∀ i ∈ s, (F ∩ familyPrism e z l i).Nonempty)
    (hOutside : ∀ q ∈ S, ∀ p ∈ F, (∀ i ∈ s, p ∉ familyPrism e z l i) →
      σ ≤ dist q p)
    (x y : E) (hseg : segment ℝ x y ⊆ S)
    (hx : 4*l < infDist x F) (hy : 4*l < infDist y F)
    (N : ℕ) (hN : 0 < N) (hlen : dist x y ≤ N*l) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ (dist x y + 4000*(N:ℝ)*l)/σ ∧
      PolyCost Fᶜ (fun p => infDist p F) x y C := by
  classical
  let A := familyPrism e z l
  let K := familyEnlarged e z l σ
  let W := {q | q ∈ S ∧ ∀ i ∈ s, q ∉ interior (K i)}
  have hAK (i : I) : A i ⊆ K i := Set.image_mono (prism_subset_enlarged l σ hσ.le)
  have hOut (q : E) (hq : 4*l < infDist q F) (i : I) (hi : i ∈ s) : q ∉ K i := by
    intro hqK
    obtain ⟨p,hpF,hpA⟩ := hMeet i hi
    have hd := affine_enlarged_diameter l σ hl hσ.le hsmall (e i) (z i) _ _ hqK (hAK i hpA)
    exact (not_le_of_gt hq) ((infDist_le_dist_of_mem hpF).trans hd)
  obtain ⟨L,hL,hp⟩ := affine_family_detour_bound s e z l σ gap hl hσ.le hsmall hgap hsep
    S hSub x y hseg (hOut x hx) (hOut y hy) N hN hlen
  have hclear (q : E) (hq : q ∈ W) : σ ≤ infDist q F := by
    apply (Metric.le_infDist hFne).2
    intro p hpF
    by_cases h : ∃ i ∈ s, p ∈ A i
    · obtain ⟨i,hi,hpA⟩ := h
      exact affine_enlarged_clearance l σ (e i) (z i) p q hpA (hq.2 i hi)
    · exact hOutside q hq.1 p hpF (by simpa using h)
  have hWF : W ⊆ Fᶜ := fun q hq => (hF.notMem_iff_infDist_pos hFne).2 (hσ.trans_le (hclear q hq))
  have hd : ContinuousOn (fun p => infDist p F) W :=
    (lipschitz_infDist_pt F).continuous.continuousOn
  obtain ⟨C,hC,hCle,hCpath⟩ := PolyLength.polyCost_le hp hd hσ hclear
  exact ⟨C,hC,hCle.trans (div_le_div_of_nonneg_right hL hσ.le),polyCost_mono hCpath hWF⟩

/-- The locally finite version selects exactly the finitely many expanded
boxes hit by the original compact segment. All unselected boxes are avoided
automatically, both on straight pieces and on the selected boundaries.
Only genuinely external complementary points require the extra separation
hypothesis (vacuous if the whole complement is covered). -/
theorem locallyFinite_affine_detour_cost {I : Type*}
    (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E) (l σ gap : ℝ) (hl : 0 < l)
    (hσ : 0 < σ) (hsmall : σ ≤ l/16) (hgap : 4*σ < gap)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ familyPrism e z l i, ∀ q ∈ familyPrism e z l j,
      gap ≤ dist p q) (hloc : LocallyFinite (familyEnlarged e z l σ))
    (F : Set E) (hF : IsClosed F) (hFne : F.Nonempty)
    (hMeet : ∀ i, (F ∩ familyPrism e z l i).Nonempty)
    (x y : E) (hx : 4*l < infDist x F) (hy : 4*l < infDist y F)
    (hExtra : ∀ q ∈ segment ℝ x y ∪ (⋃ i, familyEnlarged e z l σ i),
      ∀ p ∈ F, (∀ i, p ∉ familyPrism e z l i) → σ ≤ dist q p)
    (N : ℕ) (hN : 0 < N) (hlen : dist x y ≤ N*l) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ (dist x y + 4000*(N:ℝ)*l)/σ ∧
      PolyCost Fᶜ (fun p => infDist p F) x y C := by
  classical
  let A := familyPrism e z l
  let K := familyEnlarged e z l σ
  let J := {i | (K i ∩ segment ℝ x y).Nonempty}
  have hfin : J.Finite := hloc.finite_nonempty_inter_compact (segment_compact x y)
  let s := hfin.toFinset
  let S := segment ℝ x y ∪ (⋃ i ∈ s, K i)
  have hS (i : I) (hi : i ∈ s) : K i ⊆ S := by
    intro q hq
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hq⟩)
  have hDisj (i j : I) (hne : i ≠ j) : Disjoint (K i) (K j) :=
    enlarged_disjoint_of_gap l σ gap hl hσ.le hgap (e i) (e j) (z i) (z j) (hsep i j hne)
  have hOutside (q : E) (hq : q ∈ S) (p : E) (hp : p ∈ F)
      (hpout : ∀ i ∈ s, p ∉ A i) : σ ≤ dist q p := by
    by_cases h : ∃ j, p ∈ A j
    · obtain ⟨j,hj⟩ := h
      have hjnot : j ∉ s := fun hj' => hpout j hj' hj
      have hqnot : q ∉ K j := by
        intro hqK
        rcases hq with hqseg|hqK'
        · exact hjnot (hfin.mem_toFinset.mpr ⟨q,hqK,hqseg⟩)
        · obtain ⟨i,hi,hqi⟩ := mem_iUnion₂.mp hqK'
          have hne : i ≠ j := fun h => hjnot (h ▸ hi)
          exact Set.disjoint_left.mp (hDisj i j hne) hqi hqK
      exact affine_enlarged_clearance l σ (e j) (z j) p q hj
        (fun h => hqnot (interior_subset h))
    · have hq' : q ∈ segment ℝ x y ∪ (⋃ i, K i) := by
        rcases hq with hq'|hq'
        · exact Or.inl hq'
        · obtain ⟨i,_,hqi⟩ := mem_iUnion₂.mp hq'
          exact Or.inr (mem_iUnion.mpr ⟨i,hqi⟩)
      exact hExtra q hq' p hp (by simpa using h)
  exact affine_family_detour_cost s e z l σ gap hl hσ hsmall hgap hsep S F hF hFne
    hS (fun i _ => hMeet i) hOutside x y (fun p hp => Or.inl hp) hx hy N hN hlen

set_option exponentiation.threshold 1024
set_option maxRecDepth 10000

def netMesh : ℝ := ((2:ℝ)^512)⁻¹
def netPadding : ℝ := ((2:ℝ)^536)⁻¹
def netGap : ℝ := ((2:ℝ)^531)⁻¹
def netPieces : ℕ := 2^536

/-- All the explicit numerical constants used in the effective net. We can
use the slightly sharper exact count 250·2^536 instead of 432·2^537. -/
theorem net_numeric :
    0 < netMesh ∧ 0 < netPadding ∧ netPadding ≤ netMesh/16 ∧
    4*netPadding < netGap ∧ 0 < netPieces ∧
    (netPieces:ℝ)*netMesh = (2:ℝ)^24 ∧
    (2:ℝ)^24+4000*(netPieces:ℝ)*netMesh < (2:ℝ)^40 := by
  norm_num [netMesh,netPadding,netGap,netPieces]

theorem net_cost_numeric (L : ℝ) (hL : L ≤ (2:ℝ)^24+4000*(netPieces:ℝ)*netMesh) :
    L/netPadding < (2:ℝ)^576 := by
  have hh : L < (2:ℝ)^40 := hL.trans_lt net_numeric.2.2.2.2.2.2
  have hσ := net_numeric.2.1
  apply (div_lt_iff₀ hσ).2
  have he : (2:ℝ)^576*netPadding=(2:ℝ)^40 := by norm_num [netPadding]
  rwa [he]

/-- The exact quantitative net detour (before the final ≤30 central ascent).
Hypotheses describe the actual depth-two Euclidean prisms, their separation,
the actual complement, and its clearance at the two endpoints. -/
theorem explicit_net_detour {I : Type*}
    (e : I → E ≃ₗᵢ[ℝ] E) (z : I → E)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ familyPrism e z netMesh i,
      ∀ q ∈ familyPrism e z netMesh j, netGap ≤ dist p q)
    (hloc : LocallyFinite (familyEnlarged e z netMesh netPadding))
    (F : Set E) (hF : IsClosed F) (hFne : F.Nonempty)
    (hMeet : ∀ i, (F ∩ familyPrism e z netMesh i).Nonempty)
    (x y : E) (hx : 4*netMesh < infDist x F) (hy : 4*netMesh < infDist y F)
    (hExtra : ∀ q ∈ segment ℝ x y ∪ (⋃ i, familyEnlarged e z netMesh netPadding i),
      ∀ p ∈ F, (∀ i, p ∉ familyPrism e z netMesh i) → netPadding ≤ dist q p)
    (hlen : dist x y ≤ (2:ℝ)^24) :
    ∃ C : ℝ, 0 ≤ C ∧ C < (2:ℝ)^576 ∧ PolyCost Fᶜ (fun p => infDist p F) x y C := by
  have hn := net_numeric
  obtain ⟨C,hC,hCle,hp⟩ := locallyFinite_affine_detour_cost e z netMesh netPadding netGap
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hsep hloc F hF hFne hMeet x y hx hy hExtra
    netPieces hn.2.2.2.2.1 (by rwa [hn.2.2.2.2.2.1])
  exact ⟨C,hC,hCle.trans_lt (net_cost_numeric _ (by linarith)),hp⟩

/-- The final numerical slack in D=2^580. -/
theorem explicit_net_append {F : Set V} {d : V → ℝ} {x y o : V}
    {C A : ℝ} (hC : C < (2:ℝ)^576) (hA : A ≤ 30)
    (hp : PolyCost Fᶜ d x y C) (hq : PolyCost Fᶜ d y o A) :
    ∃ L < (2:ℝ)^580, PolyCost Fᶜ d x o L := by
  refine ⟨C+A,?_,hp.trans hq⟩
  have hh : (2:ℝ)^576+30 < (2:ℝ)^580 := by norm_num
  linarith

#print axioms locallyFinite_affine_detour_cost
#print axioms net_numeric
#print axioms net_cost_numeric
#print axioms explicit_net_detour
#print axioms explicit_net_append

#print axioms familyPrism_closed
#print axioms familyEnlarged_closed
#print axioms familyEnlarged_convex
#print axioms affine_family_detour_bound
#print axioms affine_family_detour_cost

#print axioms clamp_interval
#print axioms enlarged_near_original
#print axioms affine_enlarged_near_original
#print axioms enlarged_disjoint_of_gap
#print axioms affineFrame_apply
#print axioms affine_enlarged_eq

#print axioms prism_subset_enlarged
#print axioms enlargedPrism_diameter
#print axioms ball_prism_enlarged
#print axioms outside_enlarged_clearance
#print axioms affine_enlarged_diameter
#print axioms affine_enlarged_clearance

#print axioms parameter_partition
#print axioms segment_hit_count

#print axioms coordBox_closed
#print axioms coordBox_volume
#print axioms prism_volume
#print axioms affine_prism_volume
#print axioms cube_volume
#print axioms cube_packing
#print axioms piece_hit_packing

#print axioms hit_endpoints_frontier
#print axioms finite_convex_detour_length

#print axioms ordered_interval_routing
#print axioms subsegment_eq
#print axioms subsegment_length
#print axioms PolyLength.polyCost_le
#print axioms affine_frontier_to_corner_len
#print axioms affine_box_boundary_len

end
end HardyQuantitativeDetour

end AvkhadievHardyProblem8
