module
public import problems.moreira_versteegen_sumset_growth.lean.RichCubeBoxes
public import problems.moreira_versteegen_sumset_growth.lean.PhaseWindows
public import problems.moreira_versteegen_sumset_growth.lean.RichCriterion

@[expose] public section
open Set Finset Metric MeasureTheory
open scoped BigOperators

namespace MoreiraVersteegenGrowth

/-- Claim A for the actual sup-metric product ball, directly from genericity
    on a rich sequence. -/
theorem ballClaimA_of_generic {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (μ : Measure (ZeroCube X m)) [IsProbabilityMeasure μ]
    (w : ZeroCube X m) {F : ℕ → Finset ℤ} {M : ℕ → ℕ}
    (hr : RichSequence h F M) (hg : Generic (cubeAction T) w F μ) :
    BallClaimA h T μ w := by
  classical
  intro c ρ _ hμ r L
  obtain ⟨a,ha,hfrac⟩ := generic_open_positive_fraction hg hr.nonempty Metric.isOpen_ball hμ
  let P : ℤ → Prop := fun t => cubeAction T t w ∈ Metric.ball c ρ
  obtain ⟨N,hN,S,hSP,_,hsc,hSf⟩ :=
    claimA_rich hr hh P ha hfrac ∅ L r
  exact ⟨N,hN,S,hSP,hsc,hSf⟩

/-- Richness is unchanged by replacing a natural-valued target by its maximum
    with one, since the finite-prefix definition already makes this replacement. -/
theorem prefixRich_max_one (h : ℕ → ℕ) (B : Set ℕ) :
    PrefixRich (fun n => max 1 (h n)) B ↔ PrefixRich h B := by
  simp [PrefixRich]

/-- End-to-end assembly of the rich cube criterion and the batch sumset lemma.
    The two quantitative ball claims are discharged by the analytic phase and
    genericity results, separately from this finite/topological proof. -/
theorem sumsets_from_ball_claims {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ}
    (h : ℕ → ℕ) (hh : ∀ N, 1 ≤ h N)
    (T : ℤ → X → X) (hcont : ∀ β, Continuous (T β))
    (hzero : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (μ : Measure (ZeroCube X m)) (w : ZeroCube X m)
    (hA : BallClaimA h T μ w) (hB : BallClaimB h T μ w)
    (E : Set X) (hE : IsOpen E)
    (hμ : 0 < μ ((fun x : ZeroCube X m => x ∅) ⁻¹' E)) :
    ∃ B : Fin (m+1) → Set ℕ,
      (∀ i, PrefixRich h (B i)) ∧ (∀ i, (B i).Infinite) ∧
      (∀ i x, x ∈ B i → 0 < x) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ b : Fin (m+1) → ℕ, (∀ i, b i ∈ B i) →
        T ((∑ i, b i : ℕ) : ℤ) (w Finset.univ) ∈ E := by
  obtain ⟨y,hbot,htop,hy⟩ := rich_cube_criterion h hh T hcont μ w hA hB E hE hμ
  obtain ⟨B,hBr,hBi,hBp,hBd,hBs⟩ := richCube_sumsets h (fun n => T (n:ℤ)) y E
    (by simpa using hzero)
    (fun a b x => by simpa using hadd (a:ℤ) (b:ℤ) x)
    (fun n => hcont _) hE htop hy
  exact ⟨B,hBr,hBi,hBp,hBd, by simpa [hbot] using hBs⟩

end MoreiraVersteegenGrowth
