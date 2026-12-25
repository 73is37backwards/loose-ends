module

public import problems.eberhard_nonschurian_cameron.lean.Fusion
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

set_option warningAsError true

open scoped BigOperators Polynomial
namespace Cameron
variable {α ι F S : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] [Field F]

/-- The partition refines histograms, expressed literally by the existence of
some permutation of the coordinates for equally labelled words. -/
def HistogramRefining (P : (ι → α) → S) : Prop :=
  ∀ x y, P x=P y → ∃ σ : Equiv.Perm ι, y=x ∘ σ

/-- The tensor transform of a fixed alphabet matrix preserves the cell space. -/
def MatrixStable (P : (ι → α) → S) (M : Matrix α α F) : Prop :=
  ∀ u, CellConstant P u → CellConstant P (wordTransform M u)

/-- Closure under the original tensor structure coefficients. -/
def ConvClosed (P : (ι → α) → S) (p : α → α → α → F) : Prop :=
  ∀ u v, CellConstant P u → CellConstant P v → CellConstant P (tensorConv p u v)

/-- Multiplication by a tensor power of a base coefficient vector is the
transform of its base left multiplication matrix. -/
theorem tensorConv_factor (p : α → α → α → F) (c : α → F) (u : (ι → α) → F)
    (x : ι → α) :
    tensorConv p (fun y => ∏ i, c (y i)) u x =
      wordTransform (fun i j => ∑ a, c a * p a j i) u x := by
  unfold tensorConv wordTransform
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [mul_comm (∏ i, p _ _ _), ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (a : α) => c a * p a (b i) (x i))).symm

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
/-- Histogram refinement makes every power of a coefficient vector constant. -/
theorem hist_factor_constant (P : (ι → α) → S) (hh : HistogramRefining P) (c : α → F) :
    CellConstant P (fun x => ∏ i, c (x i)) := by
  intro x y heq
  obtain ⟨σ,rfl⟩ := hh x y heq
  exact (Fintype.prod_equiv σ (fun i => c (x (σ i))) (fun i => c (x i)) (by intro i; rfl)).symm

/-- A diagonal matrix multiplies each word's coefficient by the product of its
letter-diagonal entries. -/
theorem wordTransform_diagonal_apply (d : α → F) (u : (ι → α) → F) (x : ι → α) :
    wordTransform (Matrix.diagonal d) u x = (∏ i, d (x i))*u x := by
  unfold wordTransform
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    have hz : (∏ j, (Matrix.diagonal d) (x j) (y j))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Matrix.diagonal_apply_ne d (Ne.symm hi)
    simp [hz]
  · simp

theorem stable_diagonal (P : (ι → α) → S) (hh : HistogramRefining P) (d : α → F) :
    MatrixStable P (Matrix.diagonal d) := by
  intro u hu x y heq
  rw [wordTransform_diagonal_apply,wordTransform_diagonal_apply]
  exact congrArg₂ (· * ·) (hist_factor_constant P hh d x y heq) (hu x y heq)

/-- Closure under matrix multiplication follows from tensor composition. -/
theorem stable_mul (P : (ι → α) → S) (M N : Matrix α α F)
    (hm : MatrixStable P M) (hn : MatrixStable P N) : MatrixStable P (M*N) := by
  intro u hu x y heq
  rw [wordTransform_mul,wordTransform_mul]
  exact hm _ (hn _ hu) x y heq

def rankOneMatrix (v : α → F) (t : F) : Matrix α α F := 1 + Matrix.of (fun _ j => t*v j)

/-- A histogram-refining fusion necessarily preserves the transforms of
I+tJv^T. No assumption of coherence for any other base is used. -/
theorem stable_rankOne (P : (ι → α) → S) (hh : HistogramRefining P)
    (p : α → α → α → F) (hc : ConvClosed P p) (e : α) (v : α → F)
    (hunit : ∀ a b, p e a b = if a=b then 1 else 0)
    (hval : ∀ a b, (∑ z, p z a b)=v a) (t : F) :
    MatrixStable P (rankOneMatrix v t) := by
  let c : α → F := fun a => (if a=e then 1 else 0)+t
  have heq : (show Matrix α α F from fun i j => (∑ a, c a * p a j i)) = rankOneMatrix v t := by
    ext i j
    change (∑ a, ((if a=e then 1 else 0)+t) * p a j i) = (1 : Matrix α α F) i j + t*v j
    simp only [add_mul,Finset.sum_add_distrib, ite_mul, one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [← Finset.mul_sum,hval,hunit,Matrix.one_apply]
    by_cases h : i=j <;> simp [h,eq_comm]
  intro u hu x y hxy
  have h := hc _ u (hist_factor_constant P hh c) hu x y hxy
  simpa only [tensorConv_factor,heq] using h

/-- A finite family of polynomial alphabet matrices that preserves cells at
all nonzero scalars also preserves them at zero, over any infinite field. -/
theorem stable_polynomial_zero [Infinite F] (P : (ι → α) → S)
    (Q : Matrix α α F[X])
    (h : ∀ t : F, t≠0 → MatrixStable P (fun i j => (Q i j).eval t)) :
    MatrixStable P (fun i j => (Q i j).eval 0) := by
  intro u hu x y hxy
  let px := wordTransform Q (fun z => Polynomial.C (u z)) x
  let py := wordTransform Q (fun z => Polynomial.C (u z)) y
  have hEval (w : ι → α) (t : F) :
      (wordTransform Q (fun z => Polynomial.C (u z)) w).eval t =
        wordTransform (fun i j => (Q i j).eval t) u w := by
    change Polynomial.evalRingHom t _ = _
    simp [wordTransform,map_sum,Polynomial.evalRingHom, Polynomial.eval_prod]
  have hevals : ∀ t : F, t≠0 → px.eval t=py.eval t := by
    intro t ht
    exact (hEval x t).trans ((h t ht u hu x y hxy).trans (hEval y t).symm)
  have hinf : Set.Infinite {t : F | px.eval t=py.eval t} := by
    refine (Set.finite_singleton (0:F)).infinite_compl.mono ?_
    intro t ht
    exact hevals t (by simpa using ht)
  have heq := Polynomial.eq_of_infinite_eval_eq px py hinf
  exact (hEval x 0).symm.trans ((congrArg (Polynomial.eval 0) heq).trans (hEval y 0))

/-- The diagonal conjugation weights isolate precisely one off-diagonal
matrix position as the scalar parameter specializes to zero. -/
def lowExp (i j a : α) : ℕ := if a=i then 0 else if a=j then 2 else 1

def highExp (i j b : α) : ℕ := if b=j then 0 else if b=i then 2 else 1

omit [Fintype α] [Field F] [Fintype ι] [DecidableEq ι] in
private theorem weight_sum (i j a : α) (hij : i≠j) : lowExp i j a + highExp i j a=2 := by
  by_cases hi : a=i <;> by_cases hj : a=j <;> simp_all [lowExp,highExp]

noncomputable def polyShear (i j : α) (v : α → F) (s : F) : Matrix α α F[X] :=
  fun a b => Polynomial.C ((1 : Matrix α α F) a b) +
    Polynomial.C (s*v b) * Polynomial.X ^ (lowExp i j a + highExp i j b)

/-- The nonzero evaluations are products of diagonal matrices with a rank-one
transform already known to preserve the partition. -/
private theorem polyShear_eval_nonzero (i j : α) (hij : i≠j) (v : α → F) (s t : F) (ht : t≠0) :
    (show Matrix α α F from fun a b => (polyShear i j v s a b).eval t) =
      Matrix.diagonal (fun a => t ^ lowExp i j a) * rankOneMatrix v (s*t^2) *
        Matrix.diagonal (fun b => t ^ highExp i j b / t^2) := by
  ext a b
  simp only [polyShear, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Matrix.mul_diagonal, Matrix.diagonal_mul,
    rankOneMatrix, Matrix.add_apply, Matrix.of_apply, pow_add]
  by_cases hab : a=b
  · subst b
    rw [Matrix.one_apply_eq]
    have hp : t^lowExp i j a * t^highExp i j a = t^2 := by
      rw [← pow_add,weight_sum i j a hij]
    calc
      _ = 1 + (s*v a)*(t^lowExp i j a * t^highExp i j a) := by ring
      _ = (t^lowExp i j a * t^highExp i j a) / t^2 +
            (s*v a)*(t^lowExp i j a * t^highExp i j a) := by simp [hp,ht]
      _ = _ := by field_simp [ht]
  · rw [Matrix.one_apply_ne hab]
    field_simp [ht]
    ring

omit [Fintype α] in
/-- Evaluation at zero isolates the desired single transvection. -/
private theorem polyShear_eval_zero (i j : α) (hij : i≠j) (v : α → F) (s : F) :
    (show Matrix α α F from fun a b => (polyShear i j v s a b).eval 0) =
      Matrix.transvection i j (s*v j) := by
  ext a b
  simp only [polyShear, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X,Matrix.transvection, Matrix.add_apply]
  by_cases ha : a=i <;> by_cases hb : b=j <;> by_cases haj : a=j <;> by_cases hbi : b=i <;>
    simp_all [lowExp,highExp,Matrix.single]
  all_goals aesop

/-- Rank-one transforms and diagonal transforms force every transvection.
The argument uses polynomial specialization, not analytic limits or a power
series. -/
theorem stable_transvection [Infinite F] (P : (ι → α) → S)
    (hh : HistogramRefining P) (v : α → F) (hv : ∀ a, v a≠0)
    (hRank : ∀ t, MatrixStable P (rankOneMatrix v t)) (i j : α) (hij : i≠j) (c : F) :
    MatrixStable P (Matrix.transvection i j c) := by
  have hz : MatrixStable P (fun a b => (polyShear i j v (c/v j) a b).eval 0) := by
    apply stable_polynomial_zero
    intro t ht
    rw [polyShear_eval_nonzero i j hij v (c/v j) t ht]
    apply stable_mul
    · apply stable_mul
      · exact stable_diagonal P hh _
      · exact hRank _
    · exact stable_diagonal P hh _
  rw [polyShear_eval_zero i j hij v (c/v j), div_mul_cancel₀ _ (hv j)] at hz
  exact hz

/-- **Necessity of the universal criterion.** A histogram-refining partition
whose tensor convolution is closed for one base with a unit relation and
nonzero valencies is stable under every alphabet matrix. -/
theorem convolution_closed_implies_all_transforms [Infinite F] (P : (ι → α) → S)
    (hh : HistogramRefining P) (p : α → α → α → F) (hc : ConvClosed P p)
    (e : α) (v : α → F) (hv : ∀ a, v a≠0)
    (hunit : ∀ a b, p e a b = if a=b then 1 else 0)
    (hval : ∀ a b, (∑ z, p z a b)=v a) (M : Matrix α α F) : MatrixStable P M := by
  apply Matrix.diagonal_transvection_induction (MatrixStable P) M
  · intro d _
    exact stable_diagonal P hh d
  · intro t
    exact stable_transvection P hh v hv (stable_rankOne P hh p hc e v hunit hval) t.i t.j t.hij t.c
  · exact stable_mul P

/-- Consequently the convolution closure transfers to every second base with
an invertible character matrix, using its literal structure constants. -/
theorem universal_convolution_transfer [Infinite F] (P : (ι → α) → S)
    (hh : HistogramRefining P) (p : α → α → α → F) (hc : ConvClosed P p)
    (e : α) (v : α → F) (hv : ∀ a, v a≠0)
    (hunit : ∀ a b, p e a b = if a=b then 1 else 0)
    (hval : ∀ a b, (∑ z, p z a b)=v a)
    (q : α → α → α → F) (M N : Matrix α α F) (hinv : N*M=1)
    (hM : ∀ i a b, (∑ j, M i j*q a b j)=M i a*M i b) : ConvClosed P q := by
  let stable := convolution_closed_implies_all_transforms P hh p hc e v hv hunit hval
  intro u w hu hw
  exact tensorConv_cellConstant P q M N hinv hM (stable M) (stable N) u w hu hw

end Cameron
