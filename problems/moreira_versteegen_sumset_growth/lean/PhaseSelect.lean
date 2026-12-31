module
public import problems.moreira_versteegen_sumset_growth.lean.PhaseWindows

@[expose] public section

namespace MoreiraVersteegenGrowth
open Finset Filter Topology MeasureTheory
open scoped BigOperators BoundedContinuousFunction ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] [NormalSpace X]

lemma block_translate (L : ℕ) (s : ℤ) :
    block L s = (block L 0).image (fun t => t+s) := by
  ext x
  rw [mem_block,mem_image]
  constructor
  · intro hx
    refine ⟨x-s, mem_block.mpr ?_, by omega⟩
    omega
  · rintro ⟨t,ht,rfl⟩
    rw [mem_block] at ht
    omega

lemma block_average_translate (L : ℕ) (s : ℤ) (v : ℤ → ℝ) :
    prefixAverage (block L s) v =
      prefixAverage (block L 0) (fun t => v (t+s)) := by
  have he : Function.Injective (fun t : ℤ => t+s) := by
    intro x y h; change x+s = y+s at h; omega
  unfold prefixAverage
  rw [block_translate, Finset.sum_image (fun _ _ _ _ hxy => he hxy),
    card_image_of_injective _ he]

/-- Every weakly supported ergodic component is accessible along selected honest prefixes.
The only analytical premises here are decomposition barycenter, measurability of
measure evaluation, and Birkhoff convergence on the components. -/
theorem select_supported_component
    {T : ℤ → X → X} (hT : ∀ t, Continuous (T t))
    (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    {w : X} {h : ℕ → ℕ} (hh : ∀ n, 0 < h n) {F : ℕ → Finset ℤ}
    {M : ℕ → ℕ} (hr : RichSequence h F M)
    (ν μ : ProbabilityMeasure X) (hgen : Generic T w F ν)
    [MeasurableSpace (ProbabilityMeasure X)] (D : Measure (ProbabilityMeasure X))
    (tests : ℕ → X →ᵇ ℝ) (hdense : DenseRange tests)
    (hs : μ ∈ D.support)
    (hBary : ∀ U : Set X, IsOpen U →
      (ν : Measure X) U = ∫⁻ η : ProbabilityMeasure X, (η : Measure X) U ∂D)
    (hEval : ∀ U : Set X, IsOpen U → Measurable (fun η : ProbabilityMeasure X => (η : Measure X) U))
    (hBirk : ∀ᵐ η : ProbabilityMeasure X ∂D, ∀ᵐ x ∂(η : Measure X), ∀ j,
      Tendsto (fun L : ℕ => prefixAverage (block L 0) (fun t => tests j (T t x)))
        atTop (𝓝 (∫ y, tests j y ∂η))) :
    ∃ (σ : ℕ → ℕ) (G : ℕ → Finset ℤ), StrictMono σ ∧
      (∀ n, G n ⊆ F (σ n)) ∧ RichSequence h G (M ∘ σ) ∧ Generic T w G μ := by
  classical
  let v : ℕ → ℤ → ℝ := fun j t => tests j (T t w)
  let a : ℕ → ℝ := fun j => ∫ y, tests j y ∂μ
  have hloc : LocalGoodWindows F v a := by
    intro r
    let ε : ℝ := 1/(r+1 : ℝ)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨L,hL,hpos⟩ := exists_positive_goodOpen T hT ν μ D tests hs
      hBary hEval hBirk r (r+1) ε hε
    let U := goodOpen T tests μ r L ε
    have hU : IsOpen U := isOpen_goodOpen T hT tests μ r L ε
    obtain ⟨c,hc,hfreq⟩ := generic_open_positive_fraction hgen hr.nonempty hU hpos
    refine ⟨L,hL,c,hc,?_⟩
    filter_upwards [hfreq] with n hn
    have hsub : ((F n).filter fun t => T t w ∈ U) ⊆
        goodWindowStarts (F n) v a r L := by
      intro t ht
      obtain ⟨htF,htU⟩ := mem_filter.mp ht
      apply mem_filter.mpr
      refine ⟨htF,?_⟩
      intro j hj
      change ∀ j : Fin r, _ < _ at htU
      have hh := htU ⟨j,hj⟩
      have he : prefixAverage (block L 0) (fun s => tests j (T s (T t w))) =
          avg (block L t) (v j) := by
        change _ = prefixAverage (block L t) (v j)
        rw [block_average_translate L t (v j)]
        simp only [v,hadd]
      rw [he] at hh
      exact hh.le
    exact hn.trans (by exact_mod_cast card_le_card hsub)
  obtain ⟨σ,G,hσ,hsub,hG,hg⟩ := select_generic_tests hr hh hloc
  refine ⟨σ,G,hσ,hsub,hG,generic_of_dense_tests hG.nonempty tests hdense ?_⟩
  intro j
  exact hg j

end MoreiraVersteegenGrowth
