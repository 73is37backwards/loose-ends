module
public import problems.moreira_versteegen_sumset_growth.lean.GreedyRich
public import problems.moreira_versteegen_sumset_growth.lean.RichStepGeometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section
open Set Finset Metric MeasureTheory
open scoped BigOperators

namespace MoreiraVersteegenGrowth

abbrev ZeroCube (X : Type*) (m : ℕ) := Finset (Fin m) → X

/-- A ball in the finite sup-metric product is exactly an open box with all
    coordinate radii equal. -/
theorem mem_cube_ball {X : Type*} [MetricSpace X] {m : ℕ}
    (c x : ZeroCube X m) {ρ : ℝ} (hρ : 0 < ρ) :
    x ∈ Metric.ball c ρ ↔ ∀ Z, dist (x Z) (c Z) < ρ := by
  exact dist_pi_lt_iff hρ

/-- The box of paired-coordinate return constraints from Claim B. -/
def Wiggle {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (c : ZeroCube X m) (ρ : ℝ)
    (i : Fin m) (β : ℤ) : Set (ZeroCube X m) :=
  {x | x ∈ Metric.ball c ρ ∧
    ∀ Z, i ∈ Z → dist (T β (x Z)) (c (Z.erase i)) < ρ}

theorem isOpen_wiggle {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (hcont : ∀ t, Continuous (T t))
    (c : ZeroCube X m) (ρ : ℝ) (i : Fin m) (β : ℤ) :
    IsOpen (Wiggle T c ρ i β) := by
  classical
  have heq : Wiggle T c ρ i β = Metric.ball c ρ ∩
      ⋂ Z : Finset (Fin m), if i ∈ Z then
        (fun x : ZeroCube X m => T β (x Z)) ⁻¹' Metric.ball (c (Z.erase i)) ρ
      else Set.univ := by
    ext x
    simp only [Wiggle, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hb, h⟩
      refine ⟨hb, ?_⟩
      intro Z
      by_cases hi : i ∈ Z
      · simpa [hi] using h Z hi
      · simp [hi]
    · rintro ⟨hb, h⟩
      refine ⟨hb, ?_⟩
      intro Z hi
      simpa [hi] using h Z
  rw [heq]
  apply Metric.isOpen_ball.inter
  apply isOpen_iInter_of_finite
  intro Z
  by_cases hi : i ∈ Z
  · simp only [hi, ite_true]
    exact Metric.isOpen_ball.preimage ((hcont β).comp (continuous_apply Z))
  · simp [hi]

/-- Directional returns of the old lower face, measured coordinatewise. -/
def OldClose {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (w : ZeroCube X m) (i : Fin m) (δ : ℝ) (β : ℤ) : Prop :=
  ∀ Z, i ∈ Z → dist (T β (w Z)) (w (Z.erase i)) < δ

/-- The quantitative Claim A supplied from the H-rich generic point. -/
def BallClaimA {X : Type*} [MetricSpace X] [MeasurableSpace X] {m : ℕ}
    (h : ℕ → ℕ) (T : ℤ → X → X) (μ : Measure (ZeroCube X m))
    (w : ZeroCube X m) : Prop :=
  ∀ c ρ, 0 < ρ → 0 < μ (Metric.ball c ρ) → ∀ r L : ℕ,
    ∃ M ≥ L, ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (M : ℤ) ∧ r * h M ≤ S.card ∧
      ∀ β ∈ S, (fun Z => T β (w Z)) ∈ Metric.ball c ρ

/-- The quantitative Claim B from phase and weak-mixing estimates and
    simultaneous_intersection in RichCriterion. -/
def BallClaimB {X : Type*} [MetricSpace X] [MeasurableSpace X] {m : ℕ}
    (h : ℕ → ℕ) (T : ℤ → X → X) (μ : Measure (ZeroCube X m))
    (w : ZeroCube X m) : Prop :=
  ∀ c ρ, 0 < ρ → 0 < μ (Metric.ball c ρ) → ∀ (i : Fin m) (δ : ℝ), 0 < δ →
    ∀ r L : ℕ, ∃ M ≥ L, ∃ S : Finset ℤ,
      S ⊆ Finset.Icc 1 (M : ℤ) ∧ r * h M ≤ S.card ∧
      (∀ β ∈ S, OldClose T w i δ β) ∧ 0 < μ (⋂ β ∈ S, Wiggle T c ρ i β)

/-- A positive-measure open set contains the closure of a positive-measure
    ball of arbitrarily small radius. No full-support measure is assumed. -/
theorem small_pos_ball {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) {V : Set Y}
    (hVo : IsOpen V) (hVp : 0 < μ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ρ, 0 < ρ ∧ 2 * ρ < ε ∧ 0 < μ (Metric.ball c ρ) ∧
      closure (Metric.ball c ρ) ⊆ V := by
  obtain ⟨c, hcV, hcs⟩ := μ.nonempty_inter_support_of_pos hVp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo c hcV
  let ρ := min (r/2) (ε/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (by linarith)
  have hρeps : 2 * ρ < ε := by
    have := min_le_right (r/2) (ε/4)
    dsimp [ρ]
    linarith
  refine ⟨c, ρ, hρ,hρeps, ?_, ?_⟩
  · exact (Measure.mem_support_iff_forall c).mp hcs _ (Metric.ball_mem_nhds c hρ)
  · exact Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball hρr).trans hball)

/-- Directional closeness in the enlarged cube, before identifying its
    vertices with zero subsets of Fin (m+1). -/
def DirectionClose {X : Type*} [MetricSpace X] {m : ℕ}
    (T : ℤ → X → X) (w x : ZeroCube X m) (i : Fin (m+1)) (δ : ℝ) (β : ℤ) : Prop :=
  Fin.cases (∀ Z, dist (T β (w Z)) (x Z) < δ)
    (fun j => ∀ Z, j ∈ Z →
      dist (T β (w Z)) (w (Z.erase j)) < δ ∧
      dist (T β (x Z)) (x (Z.erase j)) < δ) i

/-- An entire finite block of return times works for all points of V. -/
def BlockWitness {X : Type*} [MetricSpace X] {m : ℕ}
    (h : ℕ → ℕ) (T : ℤ → X → X) (w : ZeroCube X m)
    (i : Fin (m+1)) (δ : ℝ) (r L : ℕ) (V : Set (ZeroCube X m)) : Prop :=
  ∃ M ≥ L, ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (M : ℤ) ∧ r * h M ≤ S.card ∧
    ∀ x ∈ V, ∀ β ∈ S, DirectionClose T w x i δ β

theorem blockWitness_subset {X : Type*} [MetricSpace X] {m : ℕ}
    {h : ℕ → ℕ} {T : ℤ → X → X} {w : ZeroCube X m}
    {i : Fin (m+1)} {δ : ℝ} {r L : ℕ} {V W : Set (ZeroCube X m)}
    (hWV : W ⊆ V) (hb : BlockWitness h T w i δ r L V) :
    BlockWitness h T w i δ r L W := by
  obtain ⟨M,hM,S,hSP,hsc,hx⟩ := hb
  exact ⟨M,hM,S,hSP,hsc,fun x hxW => hx x (hWV hxW)⟩

/-- One nested-box step, including an entire rich block in the chosen
    direction. -/
theorem grow_ball_direction {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (hcont : ∀ β, Continuous (T β))
    (μ : Measure (ZeroCube X m)) (w : ZeroCube X m)
    (hA : BallClaimA h T μ w) (hB : BallClaimB h T μ w)
    (c : ZeroCube X m) (ρ : ℝ) (hρ : 0 < ρ)
    (hc : 0 < μ (Metric.ball c ρ)) (ε : ℝ) (hε : 0 < ε) (hsmall : 2 * ρ < ε)
    (i : Fin (m+1)) (r L : ℕ) (hr : 0 < r) :
    ∃ d σ, 0 < σ ∧ 2 * σ < ε ∧ 0 < μ (Metric.ball d σ) ∧
      closure (Metric.ball d σ) ⊆ Metric.ball c ρ ∧
      BlockWitness h T w i ε r L (closure (Metric.ball d σ)) := by
  classical
  refine Fin.cases ?_ (fun j => ?_) i
  · obtain ⟨M,hM,S,hSP,hsc,hS⟩ := hA c ρ hρ hc r L
    obtain ⟨d,σ,hσ,hσε,hμ,hsub⟩ := small_pos_ball μ Metric.isOpen_ball hc hε
    refine ⟨d,σ,hσ,hσε,hμ,hsub,M,hM,S,hSP,hsc,?_⟩
    intro x hx β hβ
    simp only [DirectionClose, Fin.cases_zero]
    intro Z
    have hwZ := (mem_cube_ball c _ hρ).mp (hS β hβ) Z
    have hxZ := (mem_cube_ball c x hρ).mp (hsub hx) Z
    calc
      dist (T β (w Z)) (x Z) ≤ dist (T β (w Z)) (c Z) + dist (c Z) (x Z) :=
        dist_triangle _ _ _
      _ < ε := by rw [dist_comm (c Z) (x Z)]; linarith
  · obtain ⟨M,hM,S,hSP,hsc,hS,hμW⟩ := hB c ρ hρ hc j ε hε r L
    let W := ⋂ β ∈ S, Wiggle T c ρ j β
    have hWo : IsOpen W := isOpen_biInter_finset (fun β _ => isOpen_wiggle T hcont c ρ j β)
    have hSpos : 0 < S.card := lt_of_lt_of_le (Nat.mul_pos hr (lt_of_lt_of_le zero_lt_one (hh M))) hsc
    obtain ⟨β0,hβ0⟩ := Finset.card_pos.mp hSpos
    have hWsub : W ⊆ Metric.ball c ρ := by
      intro x hx
      exact (Set.mem_iInter.mp (Set.mem_iInter.mp hx β0) hβ0).1
    obtain ⟨d,σ,hσ,hσε,hμ,hsub⟩ := small_pos_ball μ hWo hμW hε
    refine ⟨d,σ,hσ,hσε,hμ,hsub.trans hWsub,M,hM,S,hSP,hsc,?_⟩
    intro x hx β hβ
    simp only [DirectionClose, Fin.cases_succ]
    intro Z hZi
    refine ⟨hS β hβ Z hZi, ?_⟩
    have hxW : x ∈ W := hsub hx
    have hxwig : x ∈ Wiggle T c ρ j β :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hxW β) hβ
    have hxZ := (mem_cube_ball c x hρ).mp hxwig.1 (Z.erase j)
    calc
      dist (T β (x Z)) (x (Z.erase j)) ≤
          dist (T β (x Z)) (c (Z.erase j)) + dist (c (Z.erase j)) (x (Z.erase j)) :=
        dist_triangle _ _ _
      _ < ε := by rw [dist_comm (c (Z.erase j)) (x (Z.erase j))]; linarith [hxwig.2 Z hZi]


/-- Finitely many directions can be imposed successively on shrinking boxes;
    every previously selected block remains valid on smaller closures. -/
theorem grow_ball_all {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (hcont : ∀ β, Continuous (T β))
    (μ : Measure (ZeroCube X m)) (w : ZeroCube X m)
    (hA : BallClaimA h T μ w) (hB : BallClaimB h T μ w)
    (c : ZeroCube X m) (ρ : ℝ) (_hρ : 0 < ρ)
    (hc : 0 < μ (Metric.ball c ρ)) (ε : ℝ) (hε : 0 < ε) (_hsmall : 2 * ρ < ε)
    (r L : ℕ) (hr : 0 < r) (s : Finset (Fin (m+1))) :
    ∃ d σ, 0 < σ ∧ 2 * σ < ε ∧ 0 < μ (Metric.ball d σ) ∧
      closure (Metric.ball d σ) ⊆ Metric.ball c ρ ∧
      ∀ i ∈ s, BlockWitness h T w i ε r L (closure (Metric.ball d σ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨d,σ,hσ,hσε,hμ,hsub⟩ := small_pos_ball μ Metric.isOpen_ball hc hε
      exact ⟨d,σ,hσ,hσε,hμ,hsub,by simp⟩
  | @insert i s hi ih =>
      obtain ⟨d,σ,hσ,hσε,hμ,hsub,hblocks⟩ := ih
      obtain ⟨e,τ,hτ,hτε,hμ',hsub',hblock⟩ :=
        grow_ball_direction h hh T hcont μ w hA hB d σ hσ hμ ε hε hσε i r L hr
      have hclosed : closure (Metric.ball e τ) ⊆ closure (Metric.ball d σ) :=
        hsub'.trans subset_closure
      refine ⟨e,τ,hτ,hτε,hμ',hclosed.trans hsub,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji|hjs
      · simpa [hji] using hblock
      · exact blockWitness_subset hclosed (hblocks j hjs)

def AllDirectionalRich {X : Type*} [MetricSpace X] {m : ℕ}
    (h : ℕ → ℕ) (T : ℤ → X → X) (w x : ZeroCube X m) : Prop :=
  ∀ (i : Fin (m+1)) (δ : ℝ), 0 < δ → ∀ r L : ℕ,
    ∃ M ≥ L, ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 (M : ℤ) ∧ r * h M ≤ S.card ∧
      ∀ β ∈ S, DirectionClose T w x i δ β

theorem directionClose_mono {X : Type*} [MetricSpace X] {m : ℕ}
    {T : ℤ → X → X} {w x : ZeroCube X m} {i : Fin (m+1)} {δ ε : ℝ}
    {β : ℤ} (hδε : δ ≤ ε) (h : DirectionClose T w x i δ β) :
    DirectionClose T w x i ε β := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h
    have hw : ∀ Z, dist (T β (w Z)) (x Z) < δ := by
      simpa only [DirectionClose, Fin.cases_zero] using h
    simpa only [DirectionClose, Fin.cases_zero] using fun Z => (hw Z).trans_le hδε
  · intro h
    have hw : ∀ Z, j ∈ Z →
        dist (T β (w Z)) (w (Z.erase j)) < δ ∧
        dist (T β (x Z)) (x (Z.erase j)) < δ := by
      simpa only [DirectionClose, Fin.cases_succ] using h
    simpa only [DirectionClose, Fin.cases_succ] using
      fun Z hZ => ⟨(hw Z hZ).1.trans_le hδε, (hw Z hZ).2.trans_le hδε⟩

/-- Rich cube criterion from the literal quantitative Claims A and B. The
    nested closures have a common point, and each selected block still works
    there. No new recurrence claim is assumed in this step. -/
theorem nested_ball_cube {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (hcont : ∀ β, Continuous (T β))
    (μ : Measure (ZeroCube X m)) (w : ZeroCube X m)
    (hA : BallClaimA h T μ w) (hB : BallClaimB h T μ w)
    (E : Set X) (hE : IsOpen E)
    (hμ : 0 < μ ((fun x : ZeroCube X m => x ∅) ⁻¹' E)) :
    ∃ x : ZeroCube X m, x ∅ ∈ E ∧ AllDirectionalRich h T w x := by
  classical
  let V0 : Set (ZeroCube X m) := (fun x : ZeroCube X m => x ∅) ⁻¹' E
  obtain ⟨c,ρ,hρ,_,hc,hsub⟩ :=
    small_pos_ball μ (hE.preimage (continuous_apply ∅)) hμ (show (0:ℝ)<1 by norm_num)
  let Good := {p : ZeroCube X m × ℝ // 0 < p.2 ∧ 0 < μ (Metric.ball p.1 p.2)}
  let C0 : Good := ⟨(c,ρ),hρ,hc⟩
  let V : Good → Set (ZeroCube X m) := fun p => Metric.ball p.val.1 p.val.2
  let eps : ℕ → ℝ := fun n => 1 / ((n+1 : ℕ) : ℝ)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have step (n : ℕ) (g : Good) : ∃ q : Good, closure (V q) ⊆ V g ∧
      ∀ i, BlockWitness h T w i (eps n) (n+1) (n+1) (closure (V q)) := by
    obtain ⟨d,σ,hσ,hσε,hμd,hdsub⟩ :=
      small_pos_ball μ (show IsOpen (V g) from Metric.isOpen_ball) g.property.2 (heps n)
    obtain ⟨e,τ,hτ,_,hμe,heSub,hblocks⟩ :=
      grow_ball_all h hh T hcont μ w hA hB d σ hσ hμd (eps n) (heps n) hσε
        (n+1) (n+1) (Nat.succ_pos n) Finset.univ
    exact ⟨⟨(e,τ),hτ,hμe⟩,heSub.trans (subset_closure.trans hdsub),
      fun i => hblocks i (Finset.mem_univ _)⟩
  let C : ℕ → Good := Nat.rec C0 (fun n g => (step n g).choose)
  have hstep (n : ℕ) : closure (V (C (n+1))) ⊆ V (C n) ∧
      ∀ i, BlockWitness h T w i (eps n) (n+1) (n+1) (closure (V (C (n+1)))) :=
    (step n (C n)).choose_spec
  have hclosed : (⋂ n : ℕ, closure (V (C n))).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · exact fun n => (hstep n).1.trans subset_closure
    · intro n
      refine ⟨(C n).val.1, subset_closure ?_⟩
      exact Metric.mem_ball_self (C n).property.1
    · exact isClosed_closure.isCompact
    · exact fun _ => isClosed_closure
  obtain ⟨x,hx⟩ := hclosed
  have hxn (n : ℕ) : x ∈ closure (V (C n)) := Set.mem_iInter.mp hx n
  refine ⟨x, ?_, ?_⟩
  · exact hsub (hxn 0)
  · intro i δ hδ r L
    obtain ⟨a, ha⟩ := exists_nat_gt (1/δ)
    let n := max a (max r L)
    have hna : a ≤ n := le_max_left _ _
    have hnR : r ≤ n := (le_max_left r L).trans (le_max_right a _)
    have hnL : L ≤ n := (le_max_right r L).trans (le_max_right a _)
    have he : eps n < δ := by
      dsimp [eps]
      have hle : (a : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast hna.trans (Nat.le_succ n)
      have hp : 0 < ((n+1 : ℕ) : ℝ) := by positivity
      have hh' : 1 < (a : ℝ)*δ := (div_lt_iff₀ hδ).mp ha
      exact (div_lt_iff₀ hp).mpr (by nlinarith [mul_le_mul_of_nonneg_right hle hδ.le])
    obtain ⟨M,hM,S,hSP,hsc,hb⟩ := (hstep n).2 i
    refine ⟨M,(hnL.trans (Nat.le_succ n)).trans hM,S,hSP,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ (hnR.trans (Nat.le_succ n))).trans hsc
    · intro β hβ
      exact directionClose_mono he.le (hb x (hxn (n+1)) β hβ)


@[simp] theorem dropZero_erase_zero {m : ℕ} (Z : Finset (Fin (m+1))) :
    dropZero (Z.erase 0) = dropZero Z := by
  ext j
  simp [Fin.succ_ne_zero]

@[simp] theorem dropZero_erase_succ {m : ℕ} (Z : Finset (Fin (m+1))) (j : Fin m) :
    dropZero (Z.erase j.succ) = (dropZero Z).erase j := by
  ext l
  simp

/-- Coordinatewise identification with the actual enlarged Boolean cube. -/
theorem directionClose_cubeExtend {X : Type*} [MetricSpace X] {m : ℕ}
    {T : ℤ → X → X} {w x : ZeroCube X m} {i : Fin (m+1)} {δ : ℝ} {β : ℤ}
    (h : DirectionClose T w x i δ β) :
    ∀ Z, i ∈ Z →
      dist (T β (cubeExtend (w,x) Z)) (cubeExtend (w,x) (Z.erase i)) < δ := by
  revert h
  refine Fin.cases ?_ (fun j => ?_) i
  · intro h Z hZi
    have hc : ∀ V, dist (T β (w V)) (x V) < δ := by
      simpa only [DirectionClose, Fin.cases_zero] using h
    simpa [cubeExtend,hZi] using hc (dropZero Z)
  · intro h Z hZi
    have hc : ∀ V, j ∈ V →
        dist (T β (w V)) (w (V.erase j)) < δ ∧
        dist (T β (x V)) (x (V.erase j)) < δ := by
      simpa only [DirectionClose, Fin.cases_succ] using h
    have hj : j ∈ dropZero Z := mem_dropZero.mpr hZi
    by_cases h0 : 0 ∈ Z
    · have h0' : 0 ∈ Z.erase j.succ := Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm,h0⟩
      simpa [cubeExtend,h0,h0'] using (hc (dropZero Z) hj).1
    · have h0' : 0 ∉ Z.erase j.succ := fun hz => h0 (Finset.mem_of_mem_erase hz)
      simpa [cubeExtend,h0,h0'] using (hc (dropZero Z) hj).2

/-- Positive integer return blocks transfer to natural-number prefixes without
    changing either their cardinality or their endpoint. -/
theorem prefixRich_of_int_blocks (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n) (Q : ℕ → Prop)
    (hr : ∀ r L : ℕ, ∃ M ≥ L, ∃ S : Finset ℤ,
      S ⊆ Finset.Icc 1 (M : ℤ) ∧ r * h M ≤ S.card ∧
      ∀ t ∈ S, Q t.toNat) :
    PrefixRich h {b | Q b} := by
  classical
  intro r L
  obtain ⟨M,hM,S,hSP,hsc,hSQ⟩ := hr r L
  have hnonneg : ∀ t ∈ S, 0 ≤ t := fun t ht =>
    (by have := (Finset.mem_Icc.mp (hSP ht)).1; omega)
  have hinj : Set.InjOn Int.toNat (↑S : Set ℤ) := by
    intro a ha b hb hab
    have ha' := hnonneg a ha
    have hb' := hnonneg b hb
    omega
  refine ⟨M,hM,S.image Int.toNat,?_,?_,?_⟩
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    have htI := Finset.mem_Icc.mp (hSP ht)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
    exact hSQ t ht
  · rw [Finset.card_image_of_injOn hinj, max_eq_right (hh M)]
    exact hsc

/-- Passing from metric simultaneous returns to arbitrary open neighborhoods
    of finitely many cube coordinates. -/
theorem richCube_of_metric {X : Type*} [MetricSpace X] {k : ℕ}
    (h : ℕ → ℕ) (T : ℕ → X → X) (y : ZeroCube X k)
    (hr : ∀ (i : Fin k) (δ : ℝ), 0 < δ →
      PrefixRich h {b | ∀ Z, i ∈ Z → dist (T b (y Z)) (y (Z.erase i)) < δ}) :
    RichCube h T y := by
  classical
  intro i U hU
  let v : ZeroCube X k := fun Z => y (Z.erase i)
  let O : Set (ZeroCube X k) := ⋂ Z : Finset (Fin k), if i ∈ Z then
    (fun p : ZeroCube X k => p Z) ⁻¹' U Z else Set.univ
  have hOo : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro Z
    by_cases hi : i ∈ Z
    · simp only [hi, ite_true]
      exact (hU Z hi).1.preimage (continuous_apply Z)
    · simp [hi]
  have hv : v ∈ O := by
    simp only [O, Set.mem_iInter]
    intro Z
    by_cases hi : i ∈ Z
    · simpa [hi,v] using (hU Z hi).2
    · simp [hi]
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hOo v hv
  intro r L
  obtain ⟨M,hM,S,hSP,hSR,hcard⟩ := hr i δ hδ r L
  refine ⟨M,hM,S,hSP,?_,hcard⟩
  intro b hb Z hZi
  let p : ZeroCube X k := fun V => if i ∈ V then T b (y V) else v V
  have hp : p ∈ Metric.ball v δ := by
    apply (mem_cube_ball v p hδ).mpr
    intro V
    by_cases hi : i ∈ V
    · simpa [p,v,hi] using hSR hb V hi
    · simp [p,hi,hδ]
  have hpO := hsub hp
  have hpZ := Set.mem_iInter.mp hpO Z
  simpa [O,hZi,p] using hpZ

/-- Final rich-cube criterion, with the original bottom vertex and a top
    vertex in the positive target. Its premises BallClaimA/B are the exact
    quantitative outputs proved by the return and measure-selection lemmas. -/
theorem rich_cube_criterion {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (hcont : ∀ β, Continuous (T β))
    (μ : Measure (ZeroCube X m)) (w : ZeroCube X m)
    (hA : BallClaimA h T μ w) (hB : BallClaimB h T μ w)
    (E : Set X) (hE : IsOpen E)
    (hμ : 0 < μ ((fun x : ZeroCube X m => x ∅) ⁻¹' E)) :
    ∃ y : ZeroCube X (m+1), y Finset.univ = w Finset.univ ∧ y ∅ ∈ E ∧
      RichCube h (fun n => T (n : ℤ)) y := by
  obtain ⟨x,hxE,hx⟩ := nested_ball_cube h hh T hcont μ w hA hB E hE hμ
  refine ⟨cubeExtend (w,x), by simp [cubeExtend], by simpa [cubeExtend] using hxE, ?_⟩
  apply richCube_of_metric
  intro i δ hδ
  apply prefixRich_of_int_blocks h hh
  intro r L
  obtain ⟨M,hM,S,hSP,hsc,hSf⟩ := hx i δ hδ r L
  refine ⟨M,hM,S,hSP,hsc,?_⟩
  intro t ht Z hZi
  have htI := Finset.mem_Icc.mp (hSP ht)
  have htNonneg : 0 ≤ t := by omega
  simpa [Int.toNat_of_nonneg htNonneg] using directionClose_cubeExtend (hSf t ht) Z hZi

end MoreiraVersteegenGrowth
