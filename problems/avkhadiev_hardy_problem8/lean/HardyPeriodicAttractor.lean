module
public import problems.avkhadiev_hardy_problem8.lean.HardyObstacleDetour
public import Mathlib.Topology.Compactness.LocallyFinite

@[expose] public section

namespace AvkhadievHardyProblem8

open Set Metric Topology Bornology
open HardyObstacleDetour
namespace HardyPeriodicAttractor

abbrev V := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ

def center (T : ℝ) (z : Z) : V := fun i => T * (z i : ℝ)

def translated (T : ℝ) (F : Set V) (z : Z) : Set V :=
  (fun x : V => center T z + x) '' F

def periodic (T : ℝ) (F : Set V) : Set V := ⋃ z, translated T F z

theorem centers_separated {T : ℝ} (hT : 0 < T) {z w : Z} (h : z ≠ w) :
    T ≤ dist (center T z) (center T w) := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ w i := by
    by_contra! hh
    exact h (funext hh)
  have hz : (1 : ℤ) ≤ |z i - w i| := by
    have hh : z i - w i ≠ 0 := sub_ne_zero.mpr hi
    rcases lt_or_gt_of_ne hh with hneg|hpos
    · rw [abs_of_neg hneg]; omega
    · rw [abs_of_pos hpos]; omega
  have hh : (1 : ℝ) ≤ |(z i : ℝ) - (w i : ℝ)| := by exact_mod_cast hz
  calc
    T ≤ T * |(z i : ℝ) - (w i : ℝ)| := by nlinarith
    _ = dist (center T z i) (center T w i) := by
      rw [Real.dist_eq]
      simp only [center]
      rw [← mul_sub, abs_mul, abs_of_pos hT]
    _ ≤ _ := dist_le_pi_dist _ _ i

theorem bounded_centers_finite {T : ℝ} (hT : 0 < T) (R : ℝ) :
    {z : Z | ‖center T z‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R / T)
  let A : Set ℤ := Icc (-(N : ℤ)) (N : ℤ)
  have hA : A.Finite := Set.finite_Icc _ _
  apply (Set.Finite.pi (t := fun _ : Fin 3 => A) (fun _ => hA)).subset
  intro z hz
  apply Set.mem_pi.mpr
  intro i _
  have hi := (norm_le_pi_norm (center T z) i).trans hz
  change ‖T * (z i : ℝ)‖ ≤ R at hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hT] at hi
  have hle : |(z i : ℝ)| ≤ R / T := (le_div_iff₀ hT).mpr (by simpa [mul_comm] using hi)
  have hle' : |(z i : ℝ)| ≤ (N : ℝ) := hle.trans hN.le
  have hh : |z i| ≤ (N : ℤ) := by exact_mod_cast hle'
  exact abs_le.mp hh

set_option maxHeartbeats 1000000 in
theorem locallyFinite_translated {T : ℝ} (hT : 0 < T) {F : Set V}
    (hF : IsBounded F) : LocallyFinite (translated T F) := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall (0 : V)
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  apply (bounded_centers_finite hT (R + ‖x‖ + 1)).subset
  rintro z ⟨y, ⟨u, hu, rfl⟩, hy⟩
  have hu' : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hu
  have hxy : ‖center T z + u - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
  have heq : center T z = (center T z + u - x) + x - u := by abel
  calc
    ‖center T z‖ = ‖(center T z + u - x) + x - u‖ := congrArg (fun v : V => ‖v‖) heq
    _ ≤ ‖(center T z + u - x) + x‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ (‖center T z + u - x‖ + ‖x‖) + ‖u‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by linarith

theorem periodic_closed {T : ℝ} (hT : 0 < T) {F : Set V} (hF : IsCompact F) :
    IsClosed (periodic T F) := by
  apply (locallyFinite_translated hT hF.isBounded).isClosed_iUnion
  intro z
  exact (hF.image (continuous_const.add continuous_id)).isClosed

theorem periodic_nonempty {T : ℝ} {F : Set V} (hF : F.Nonempty) :
    (periodic T F).Nonempty := by
  obtain ⟨x, hx⟩ := hF
  exact ⟨center T 0 + x, mem_iUnion.mpr ⟨0, ⟨x,hx,rfl⟩⟩⟩

/-- A direct gap witness when the root set lies in the centered coordinate cube
of radius R with 2R<T. -/
theorem periodic_gap {T R : ℝ} (hT : 0 < T) (hR : 2*R < T) {F : Set V}
    (hF : F ⊆ closedBall 0 R) : (periodic T F)ᶜ.Nonempty := by
  let x : V := fun _ => T / 2
  refine ⟨x, ?_⟩
  rintro h
  obtain ⟨z,u,hu,heq⟩ := mem_iUnion.mp h
  have hu' : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hF hu
  have hi := (norm_le_pi_norm u (0 : Fin 3)).trans hu'
  rw [Real.norm_eq_abs] at hi
  have he : T * (z 0 : ℝ) + u 0 = T/2 := congrFun heq 0
  have hzi : z 0 ≤ 0 ∨ 1 ≤ z 0 := by omega
  rcases hzi with hz|hz
  · have hz' : (z 0 : ℝ) ≤ 0 := by exact_mod_cast hz
    have hm := mul_nonpos_of_nonneg_of_nonpos hT.le hz'
    linarith [(abs_le.mp hi).2]
  · have hz' : (1 : ℝ) ≤ z 0 := by exact_mod_cast hz
    have hm := mul_le_mul_of_nonneg_left hz' hT.le
    linarith [(abs_le.mp hi).1]

/-- The locally finite, pairwise separated closed obstacles which actually
meet the initial segment are the only ones requiring a detour.
The route is constrained to that segment and those obstacles. -/
theorem locallyFinite_polygonal_detour {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {I : Type*} (K : I → Set W) (q : I → W)
    (hloc : LocallyFinite K) (hclosed : ∀ i, IsClosed (K i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hq : ∀ i, q i ∈ frontier (K i))
    (hfront : ∀ i, ∀ x ∈ frontier (K i), ∀ y ∈ frontier (K i),
      PolyJoined (frontier (K i)) x y)
    {x y : W} (hx : ∀ i, x ∉ interior (K i))
    (hy : ∀ i, y ∉ interior (K i)) :
    PolyJoined (⋃ i, interior (K i))ᶜ x y := by
  classical
  let J := {i : I | (K i ∩ segment ℝ x y).Nonempty}
  have hfin : J.Finite := hloc.finite_nonempty_inter_compact (segment_compact x y)
  let S := segment ℝ x y ∪ ⋃ i : J, K i.val
  have hsub : ∀ i : J, K i.val ⊆ S := by
    intro i z hz
    exact Or.inr (mem_iUnion.mpr ⟨i,hz⟩)
  let _ : Finite J := hfin
  let _ : Fintype J := Fintype.ofFinite J
  have hroute := finite_polygonal_detour (Finset.univ : Finset J)
    S (fun i => K i.val) (fun i => q i.val)
    (fun i => hclosed i.val) hsub
    (fun i j h => hdisj i.val j.val (fun he => h (Subtype.ext he)))
    (fun i => hq i.val) (fun i => hfront i.val)
    (PolyJoined.edge (show segment ℝ x y ⊆ S from subset_union_left))
    (fun i _ => hx i.val) (fun i _ => hy i.val)
  apply hroute.mono
  intro z hz hbad
  obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
  by_cases hiJ : i ∈ J
  · exact hz.2 ⟨i,hiJ⟩ (Finset.mem_univ _) hi
  · rcases hz.1 with hseg|hK
    · exact hiJ ⟨z,interior_subset hi,hseg⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hK
      have hne : i ≠ j.val := fun h => hiJ (h ▸ j.property)
      exact Set.disjoint_left.mp (hdisj i j.val hne) (interior_subset hi) hj

/-- Connectivity of a closed set's exterior from arbitrarily fine separated
obstacle covers. Each enlarged obstacle lies within radius r of an actual
point of F; F is covered by their interiors. No connectivity or path
condition on the desired exterior occurs among the hypotheses. -/
theorem shrinking_cover_exterior_polygonal {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : Set W} (hF : IsClosed F)
    (hcovers : ∀ r : ℝ, 0 < r → ∃ (I : Type*) (K : I → Set W) (q : I → W),
      LocallyFinite K ∧ (∀ i, IsClosed (K i)) ∧
      (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      (∀ i, q i ∈ frontier (K i)) ∧
      (∀ i, ∀ x ∈ frontier (K i), ∀ y ∈ frontier (K i),
        PolyJoined (frontier (K i)) x y) ∧
      F ⊆ ⋃ i, interior (K i) ∧
      (∀ i z, z ∈ K i → ∃ f ∈ F, dist z f ≤ r))
    {x y : W} (hx : x ∈ Fᶜ) (hy : y ∈ Fᶜ) :
    PolyJoined Fᶜ x y := by
  obtain ⟨rx, hrx, hxball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x hx
  obtain ⟨ry, hry, hyball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl y hy
  let r := min rx ry / 2
  have hr : 0 < r := half_pos (lt_min hrx hry)
  have hrx' : r < rx := by
    have := min_le_left rx ry
    dsimp [r]; linarith
  have hry' : r < ry := by
    have := min_le_right rx ry
    dsimp [r]; linarith
  obtain ⟨I,K,q,hloc,hclosed,hdisj,hq,hfront,hcover,hnear⟩ := hcovers r hr
  have hxK : ∀ i, x ∉ interior (K i) := by
    intro i h
    obtain ⟨f,hf,hxf⟩ := hnear i x (interior_subset h)
    exact hxball (show f ∈ ball x rx by rw [mem_ball,dist_comm]; exact hxf.trans_lt hrx') hf
  have hyK : ∀ i, y ∉ interior (K i) := by
    intro i h
    obtain ⟨f,hf,hyf⟩ := hnear i y (interior_subset h)
    exact hyball (show f ∈ ball y ry by rw [mem_ball,dist_comm]; exact hyf.trans_lt hry') hf
  exact (locallyFinite_polygonal_detour K q hloc hclosed hdisj hq hfront hxK hyK).mono
    (compl_subset_compl.mpr hcover)

/-- Distinct period translates of a set of diameter strictly less than the
period cannot meet. The metric here is the coordinate sup metric; Euclidean
diameter bounds imply the same strict coordinate diameter bound. -/
theorem translates_disjoint {T : ℝ} (hT : 0 < T) {F : Set V}
    (hdiam : ∀ a ∈ F, ∀ b ∈ F, dist a b < T) {z w : Z} (hne : z ≠ w) :
    Disjoint (translated T F z) (translated T F w) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
  have he : center T z - center T w = b-a := by
    have hh := ea.trans eb.symm
    change center T z + a = center T w + b at hh
    calc
      center T z - center T w = (center T z + a) - center T w - a := by abel
      _ = b-a := by rw [hh]; abel
  have hs := centers_separated hT hne
  rw [dist_eq_norm, he, ← dist_eq_norm] at hs
  exact (not_lt_of_ge hs) (hdiam b hb a ha)

#print axioms centers_separated
#print axioms bounded_centers_finite
#print axioms locallyFinite_translated
#print axioms periodic_closed
#print axioms periodic_nonempty
#print axioms periodic_gap
#print axioms locallyFinite_polygonal_detour
#print axioms shrinking_cover_exterior_polygonal
#print axioms translates_disjoint

end HardyPeriodicAttractor

end AvkhadievHardyProblem8
