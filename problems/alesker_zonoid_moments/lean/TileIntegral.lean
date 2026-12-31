module
public import problems.alesker_zonoid_moments.lean.MixedTile
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp MeasureTheory
namespace AleskerMoment
noncomputable section

/-- The coefficientwise integral is not affected by enlarging its finite
support beyond the support of every member of the polynomial family. -/
theorem polynomialAverage_coeff_exact {ι T : Type*} [MeasurableSpace T] (μ : Measure T)
    (S : Finset (ι →₀ ℕ)) (P : T → MvPolynomial ι ℝ) (e : ι →₀ ℕ)
    (hS : ∀ t, (P t).support ⊆ S) :
    (polynomialAverage μ S P).coeff e = ∫ t, (P t).coeff e ∂μ := by
  classical
  rw [coeff_polynomial_average]
  by_cases he : e ∈ S
  · simp [he]
  · have hz : ∀ t, (P t).coeff e = 0 := fun t =>
      MvPolynomial.notMem_support_iff.mp fun hm => he (hS t hm)
    simp [he,hz]

/-- Common finite support for polynomials of total degree at most N. -/
def boundedExponents (ι : Type*) [Fintype ι] (N : ℕ) : Finset (ι →₀ ℕ) := by
  classical
  exact univ.image (fun g : ι → Fin (N+1) => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))

theorem support_subset_boundedExponents {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (N : ℕ) (h : P.totalDegree ≤ N) :
    P.support ⊆ boundedExponents ι N := by
  classical
  intro e he
  have hd : ∀ i, e i ≤ N := fun i => (monomial_le_degreeOf i he).trans ((degreeOf_le_totalDegree P i).trans h)
  unfold boundedExponents
  apply Finset.mem_image.mpr
  refine ⟨fun i => ⟨e i, Nat.lt_succ_of_le (hd i)⟩, Finset.mem_univ _, ?_⟩
  ext i
  rfl

theorem linearForm_degree {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (linearForm a).totalDegree ≤ 1 := by
  unfold linearForm
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_smul_le _ _).trans (by simp)

theorem tile_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (a : ι → ℝ) (c : ℝ) :
    (monomial (squarefreeIndex I) c * (linearForm a)^((univ\I).card)).totalDegree ≤ Fintype.card ι := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  have h' := (totalDegree_monomial_le (squarefreeIndex I) c)
  change (monomial (squarefreeIndex I) c : MvPolynomial ι ℝ).totalDegree ≤ (squarefreeIndex I).sum (fun _ n => n) at h'
  rw [squarefreeIndex_sum] at h'
  calc
    _ ≤ (monomial (squarefreeIndex I) c : MvPolynomial ι ℝ).totalDegree + ((linearForm a)^((univ\I).card)).totalDegree := totalDegree_mul _ _
    _ ≤ I.card + (univ\I).card := Nat.add_le_add h' (by
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (linearForm_degree a)))
    _ = _ := by simpa [Nat.add_comm] using h

theorem tile_coeff_continuous {ι T : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace T] (I : Finset ι) (a : T → ι → ℝ) (c : ℝ)
    (ha : ∀ i, Continuous (fun t => a t i)) (e : ι →₀ ℕ) :
    Continuous (fun t => (monomial (squarefreeIndex I) c *
      (linearForm (a t))^((univ\I).card)).coeff e) := by
  classical
  simp only [coeff_monomial_mul', linearForm, coeff_linearCombination_X_pow_of_fintype]
  split_ifs
  · unfold Finsupp.prod
    exact continuous_const.mul (continuous_const.mul (continuous_finsetProd _ fun i _=> (ha i).pow _))
  all_goals exact continuous_const

end
#print axioms polynomialAverage_coeff_exact
#print axioms tile_degree
#print axioms tile_coeff_continuous
end AleskerMoment
