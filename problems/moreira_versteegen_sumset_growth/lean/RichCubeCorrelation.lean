module
public import problems.moreira_versteegen_sumset_growth.lean.RichCubeBoxes
public import problems.moreira_versteegen_sumset_growth.lean.RichCriterion
public import problems.moreira_versteegen_sumset_growth.lean.RichStepInputs

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Set Filter Topology MeasureTheory Metric
open scoped ENNReal

/-- The actual face metric appearing in Li–Su Lemma 2.18 and Claim B. -/
theorem oldClose_iff_face_ball {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (w : Cube X m) (i : Fin m) (δ : ℝ) (hδ : 0 < δ) (β : ℤ) :
    OldClose T w i δ β ↔ faceAction T β (cubeLower i w) ∈ Metric.ball (cubeUpper i w) δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  constructor
  · intro h Z
    have hi : i ∈ insert i Z.1 := mem_insert_self _ _
    have he : (insert i Z.1).erase i = Z.1 := by simp [Z.2]
    simpa [faceAction,cubeLower,cubeUpper,he] using h (insert i Z.1) hi
  · intro h Z hi
    let W : {Z : Finset (Fin m) // i ∉ Z} := ⟨Z.erase i, by simp⟩
    have he : insert i (Z.erase i) = Z := insert_erase hi
    simpa [faceAction,cubeLower,cubeUpper,W,he] using h W

/-- Upper face of the product ball V. This is the box U_i(V) in the source. -/
theorem cube_ball_subset_upper_preimage {X : Type*} [MetricSpace X] {m : ℕ}
    (c : Cube X m) (i : Fin m) (ρ : ℝ) (hρ : 0 < ρ) :
    Metric.ball c ρ ⊆ (cubeUpper i) ⁻¹' Metric.ball (cubeUpper i c) ρ := by
  intro x hx
  rw [Set.mem_preimage, Metric.mem_ball, dist_pi_lt_iff hρ]
  intro Z
  exact (mem_cube_ball c x hρ).mp hx Z.1

/-- The set W_i(V,β) of Li–Su equation (5) is literally the set used by
the proved nested-box step, not a surrogate positive-measure event. -/
theorem wiggle_eq_face_preimage {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (c : Cube X m) (i : Fin m) (ρ : ℝ) (hρ : 0 < ρ) (β : ℤ) :
    Wiggle T c ρ i β =
      Metric.ball c ρ ∩ (fun x => faceAction T β (cubeLower i x)) ⁻¹'
        Metric.ball (cubeUpper i c) ρ := by
  ext x
  change (x ∈ Metric.ball c ρ ∧ ∀ Z, i ∈ Z → dist (T β (x Z)) (c (Z.erase i)) < ρ) ↔ _
  rw [mem_inter_iff, Set.mem_preimage]
  have hface : faceAction T β (cubeLower i x) ∈ Metric.ball (cubeUpper i c) ρ ↔
      ∀ Z, dist (faceAction T β (cubeLower i x) Z) (cubeUpper i c Z) < ρ :=
    dist_pi_lt_iff hρ
  rw [hface]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun Z => ?_⟩
    have hi : i ∈ insert i Z.1 := mem_insert_self _ _
    have he : (insert i Z.1).erase i = Z.1 := by simp [Z.2]
    simpa [faceAction,cubeLower,cubeUpper,he] using h (insert i Z.1) hi
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun Z hi => ?_⟩
    let W : {Z : Finset (Fin m) // i ∉ Z} := ⟨Z.erase i, by simp⟩
    have he : insert i (Z.erase i) = Z := insert_erase hi
    simpa [faceAction,cubeLower,cubeUpper,W,he] using h W

section SourceEstimates

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {m : ℕ}
    {T : ℤ → X → X} {mass : Measure (Cube X m)} (rel : CubeRelativeInputs T mass)
    (i : Fin m)

abbrev faceOffset : (rel.faces i).group := (rel.faces i).phaseUpper - (rel.faces i).phaseLower

theorem face_phase_difference :
    ∀ᵐ x ∂mass, (rel.faces i).iota (cubeUpper i x) =
      (rel.faces i).iota (cubeLower i x) + faceOffset rel i := by
  filter_upwards [(rel.faces i).upper_ae,(rel.faces i).lower_ae] with x hx hx'
  rw [hx,hx']
  dsimp [faceOffset]
  abel

/-- The analytical input consists only of the displayed estimates BEFORE the
return-time selection in the proof of Li–Su Proposition 2.22, Claim B.
The functions Fc,Fw are its structured and weak parts of 1_W; eta is its
integral over V of Fc composed with the upper face. There is no richness,
generic point, Følner sequence selection, or recurrence conclusion here.
The source proves the structured assertion by positivity of conditional
expectation and continuity of Haar translations; the weak assertion by
Lemmas 2.8(c) and 2.6(d). The split is its displayed equation (5). -/
structure FaceCorrelationEstimates
    (V : Set (Cube X m)) (W : Set (CubeFace X m i)) where
  Fc : CubeFace X m i → ℝ
  Fw : CubeFace X m i → ℝ
  positive : 0 < ∫ x in V, Fc (cubeUpper i x) ∂mass
  O : Set (rel.faces i).group
  openO : IsOpen O
  zeroO : 0 ∈ O
  structured : ∀ t : ℤ, (rel.faces i).rotation t - faceOffset rel i ∈ O →
    3 * (∫ x in V, Fc (cubeUpper i x) ∂mass) / 4 ≤
      ∫ x in V, Fc (faceAction T t (cubeLower i x)) ∂mass
  split : ∀ t : ℤ,
    mass.real (V ∩ (fun x => faceAction T t (cubeLower i x)) ⁻¹' W) =
      (∫ x in V, Fc (faceAction T t (cubeLower i x)) ∂mass) +
      (∫ x in V, Fw (faceAction T t (cubeLower i x)) ∂mass)
  weak : ∀ F : ℕ → Finset ℤ, OrdinaryFolner F →
    Tendsto (fun n => avg (F n) fun t =>
      |∫ x in V, Fw (faceAction T t (cubeLower i x)) ∂mass|) atTop (𝓝 0)

/-- Source estimate availability for each face of an ergodic measure having
equal face marginals and positive open return boxes. The Kronecker map's equivariance is the qualitative
factor assertion of Li–Su Lemma 2.8; estimates are the analytic parts of its
Claim B, independent of the growth function and of the generic point. -/
structure CubeCorrelationInputs where
  equiv : ∀ (i : Fin m) (t : ℤ), ∀ᵐ y ∂(mass.map (cubeUpper i)),
    (rel.faces i).iota (faceAction T t y) =
      (rel.faces i).iota y + (rel.faces i).rotation t
  estimates : ∀ (i : Fin m) (V : Set (Cube X m)) (W : Set (CubeFace X m i)),
      IsOpen V → IsOpen W → 0 < mass V →
      V ⊆ (cubeUpper i) ⁻¹' W → Nonempty (FaceCorrelationEstimates rel i V W)

end SourceEstimates

/-- It suffices to have rich phase returns for the actual face and its fixed
phase offset. This is supplied by the separately proved rich phase-rebasing
theorem. The type mentions only positive-frequency phase neighborhoods, not
Claim B's positive-measure intersections. -/
def RichPhaseReturns {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {m : ℕ} {T : ℤ → X → X} {mass : Measure (Cube X m)}
    (rel : CubeRelativeInputs T mass) (h : ℕ → ℕ) (w : Cube X m) : Prop := by
  classical
  exact ∀ (i : Fin m) (V : Set (CubeFace X m i)) (O : Set (rel.faces i).group),
    IsOpen V → cubeUpper i w ∈ V → IsOpen O → 0 ∈ O →
    ∃ (F : ℕ → Finset ℤ) (M : ℕ → ℕ) (c : ℝ), 0 < c ∧ RichSequence h F M ∧
      ∀ᶠ n in atTop, c * ((F n).card : ℝ) ≤
        ((F n).filter (fun t => faceAction T t (cubeLower i w) ∈ V ∧
          (rel.faces i).rotation t - faceOffset rel i ∈ O)).card

/-- The complete quantitative Claim B follows from the literal correlation
estimates and the actual rich phase return theorem. The Markov estimate,
positive fractions and simultaneous positive-measure intersections are
proved in claimB_rich and retain the original prefix endpoints. -/
theorem ballClaimB_of_phase_returns {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {T : ℤ → X → X}
    (hT : ∀ t, Continuous (T t)) {mass : Measure (Cube X m)} [IsProbabilityMeasure mass]
    (rel : CubeRelativeInputs T mass) (corr : CubeCorrelationInputs rel)
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N) (w : Cube X m)
    (hphase : RichPhaseReturns rel h w) :
    BallClaimB h T mass w := by
  classical
  intro c ρ hρ hμ i δ hδ r L
  let V := Metric.ball c ρ
  let W := Metric.ball (cubeUpper i c) ρ
  obtain ⟨e⟩ := corr.estimates i V W Metric.isOpen_ball
    Metric.isOpen_ball hμ (cube_ball_subset_upper_preimage c i ρ hρ)
  let Nδ := Metric.ball (cubeUpper i w) δ
  obtain ⟨F,M,a,ha,hr,hfrac⟩ := hphase i Nδ e.O Metric.isOpen_ball
    (mem_ball_self hδ) e.openO e.zeroO
  let P : ℤ → Prop := fun t => faceAction T t (cubeLower i w) ∈ Nδ ∧
    (rel.faces i).rotation t - faceOffset rel i ∈ e.O
  let η := ∫ x in V, e.Fc (cubeUpper i x) ∂mass
  let u := fun t : ℤ => ∫ x in V, e.Fc (faceAction T t (cubeLower i x)) ∂mass
  let v := fun t : ℤ => ∫ x in V, e.Fw (faceAction T t (cubeLower i x)) ∂mass
  have hcorr : ∀ t, P t → u t + v t ≤ mass.real (Wiggle T c ρ i t) := by
    intro t _
    rw [wiggle_eq_face_preimage T c i ρ hρ t]
    exact (e.split t).ge
  obtain ⟨N,hN,S,hSP,_,hsc,hSf,hSμ⟩ :=
    claimB_rich mass hr hh P (Wiggle T c ρ i) u v ha (show 0 < η from e.positive)
      hfrac (fun t _ => (isOpen_wiggle T hT c ρ i t).measurableSet)
      (fun t ht => e.structured t ht.2) hcorr (e.weak F hr.ordinary) ∅ L r
  exact ⟨N,hN,S,hSP,hsc,fun t ht =>
    (oldClose_iff_face_ball T w i δ hδ t).mpr (hSf t ht).1,hSμ⟩

#print axioms oldClose_iff_face_ball
#print axioms wiggle_eq_face_preimage
#print axioms face_phase_difference
#print axioms ballClaimB_of_phase_returns

end MoreiraVersteegenGrowth
