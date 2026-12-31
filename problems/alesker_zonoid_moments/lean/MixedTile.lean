module
public import problems.alesker_zonoid_moments.lean.PlanarAlgebra
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp MeasureTheory

namespace AleskerMoment
noncomputable section

/-- The squarefree exponent vector with support S. -/
def squarefreeIndex {ι : Type*} [DecidableEq ι] (S : Finset ι) : ι →₀ ℕ :=
  Finsupp.onFinset S (fun i => if i∈S then 1 else 0) (by simp)

@[simp] theorem squarefreeIndex_apply {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (i : ι) : squarefreeIndex S i = if i∈S then 1 else 0 := rfl

@[simp] theorem squarefreeIndex_support {ι : Type*} [DecidableEq ι]
    (S : Finset ι) : (squarefreeIndex S).support = S := by
  ext i
  simp [Finsupp.mem_support_iff]

theorem squarefreeIndex_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (squarefreeIndex S).sum (fun _ n => n) = S.card := by
  unfold Finsupp.sum
  simp

theorem squarefreeIndex_multinomial {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (squarefreeIndex S).multinomial = S.card.factorial := by
  unfold Finsupp.multinomial
  change ((squarefreeIndex S).sum (fun _ n => n)).factorial /
    ((squarefreeIndex S).prod (fun _ n => n.factorial)) = S.card.factorial
  rw [squarefreeIndex_sum]
  unfold Finsupp.prod
  simp [apply_ite]

theorem squarefreeIndex_prod {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℝ) :
    (squarefreeIndex S).prod (fun i n => a i ^ n) = ∏ i∈S, a i := by
  unfold Finsupp.prod
  rw [squarefreeIndex_support]
  apply Finset.prod_congr rfl
  intro i hi
  simp [hi]

/-- The full mixed coefficient of a directional power is the expected
multinomial. Basis-variable factors do not enter its complementary
squarefree coefficient. -/
theorem squarefree_linear_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (a : ι → ℝ) :
    ((linearForm a)^S.card).coeff (squarefreeIndex S) =
      (S.card.factorial:ℝ)*(∏ i∈S,a i) := by
  rw [linearForm, coeff_linearCombination_X_pow_of_fintype,
    ite_eq_left (squarefreeIndex_sum S), squarefreeIndex_multinomial, squarefreeIndex_prod]

theorem squarefreeIndex_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) : squarefreeIndex I + squarefreeIndex (univ\I) = squarefreeIndex univ := by
  ext i
  by_cases hi : i∈I <;> simp [hi]

/-- For a tile with determinant/measure prefactor c, this identity makes
the removal of all basis-coordinate contributions exact, uniformly in
the internal cube coordinate, before any integration. -/
theorem tile_fullmixed_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (a : ι → ℝ) (c : ℝ) :
    (monomial (squarefreeIndex I) c *
      (linearForm a)^((univ\I).card)).coeff (squarefreeIndex univ) =
      c * (((univ\I).card.factorial:ℝ) * (∏ i∈univ\I, a i)) := by
  rw [← squarefreeIndex_split I, coeff_monomial_mul, squarefree_linear_pow]

/-- Every variable identification preserves coefficientwise positivity.
This permits any number of centered segments to be grouped into each
summand of the original moment polynomial. -/
theorem coeff_positive_rename {ι κ : Type*} (P : MvPolynomial ι ℝ)
    (hP : CoeffPositive P) (f : ι → κ) :
    CoeffPositive (rename f P) := by
  classical
  intro c
  rw [show rename f P=rename f (∑ d∈P.support,monomial d (P.coeff d)) by
    conv_lhs => rw [P.as_sum]]
  simp only [map_sum, rename_monomial, coeff_sum]
  apply Finset.sum_nonneg
  intro d hd
  rw [coeff_monomial]
  split <;> simp_all [hP d]

/-- Internal affine tile coordinates do not affect complementary mixed
coefficients, because the coefficient already uses every basis variable. -/
theorem tile_fullmixed_internal {ι T : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (a : T → ι → ℝ) (b : ι → ℝ) (c : ℝ)
    (h : ∀ t i, i ∉ I → a t i = b i) (t : T) :
    (monomial (squarefreeIndex I) c *
      (linearForm (a t))^((univ\I).card)).coeff (squarefreeIndex univ) =
      c * (((univ\I).card.factorial:ℝ) * (∏ i∈univ\I, b i)) := by
  rw [tile_fullmixed_coefficient]
  have hp : (∏ i∈univ\I, a t i) = ∏ i∈univ\I, b i :=
    Finset.prod_congr rfl fun i hi => h t i (Finset.mem_sdiff.mp hi).2
  rw [hp]

/-- The integrated full mixed coefficient on a measure space, notably
the tile parameter cube with Lebesgue measure. -/
theorem tile_fullmixed_integrated {ι T : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace T] (μ : MeasureTheory.Measure T)
    (I : Finset ι) (a : T → ι → ℝ) (b : ι → ℝ) (c : ℝ)
    (h : ∀ t i, i ∉ I → a t i = b i) :
    (∫ t, (monomial (squarefreeIndex I) c *
      (linearForm (a t))^((univ\I).card)).coeff (squarefreeIndex univ) ∂μ) =
      μ.real Set.univ * (c * (((univ\I).card.factorial:ℝ) * (∏ i∈univ\I, b i))) := by
  let x := c * (((univ\I).card.factorial:ℝ) * (∏ i∈univ\I, b i))
  have heq : (fun t => (monomial (squarefreeIndex I) c *
      (linearForm (a t))^((univ\I).card)).coeff (squarefreeIndex univ)) =
      fun _ => x := by
    funext t
    exact tile_fullmixed_internal I a b c h t
  rw [heq, MeasureTheory.integral_const]
  simp [x]

end

#print axioms squarefree_linear_pow
#print axioms tile_fullmixed_coefficient
#print axioms coeff_positive_rename
#print axioms tile_fullmixed_integrated

end AleskerMoment
