module
public import problems.alesker_zonoid_moments.lean.MixedTile
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp
namespace AleskerMoment
noncomputable section

/-- Replace variable i by the sum of all variables in its clone fiber. -/
def cloneHom {ι κ : Type*} [Fintype κ] [DecidableEq ι] (f : κ→ι) :
    MvPolynomial ι ℝ →+* MvPolynomial κ ℝ :=
  eval₂Hom C (fun i=>∑ j∈univ.filter (fun j=>f j=i), X j)

theorem eval_cloneHom {ι κ:Type*} [Fintype κ] [DecidableEq ι]
    (f:κ→ι) (x:κ→ℝ) (P:MvPolynomial ι ℝ) :
    eval x (cloneHom f P) = eval (fun i=>∑j∈univ.filter (fun j=>f j=i), x j) P := by
  have h : (eval x).comp (cloneHom f) = eval (fun i=>∑j∈univ.filter (fun j=>f j=i), x j) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [cloneHom]
    · intro i; simp [cloneHom]
  exact DFunLike.congr_fun h P

theorem pderiv_clone_X {ι κ:Type*} [Fintype κ] [DecidableEq ι] (f:κ→ι)
    (i:ι) (j:κ) : pderiv j (cloneHom f (X i)) = cloneHom f (pderiv (f j) (X i)) := by
  classical
  simp [cloneHom, pderiv_X, Pi.single_apply, eq_comm]

theorem pderiv_clone {ι κ:Type*} [Fintype κ] [DecidableEq ι] (f:κ→ι)
    (j:κ) (P:MvPolynomial ι ℝ) : pderiv j (cloneHom f P) = cloneHom f (pderiv (f j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [cloneHom]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [map_mul,hp,pderiv_clone_X f i j]

def countIndex {ι:Type*} (l:List ι) : ι→₀ℕ :=
  l.foldr (fun i c=>c+Finsupp.single i 1) 0

def iterDerivative {ι:Type*} (l:List ι) (P:MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  l.foldl (fun Q i=>pderiv i Q) P

@[simp] theorem countIndex_nil {ι:Type*} : countIndex ([]:List ι)=0 := rfl
@[simp] theorem countIndex_cons {ι:Type*} (i:ι) (l:List ι) :
    countIndex (i::l)=countIndex l+Finsupp.single i 1 := rfl

@[simp] theorem countIndex_apply {ι:Type*} [DecidableEq ι] (l:List ι) (i:ι) :
    countIndex l i = l.count i := by
  induction l with
  | nil => simp
  | cons j l ih => by_cases h : j=i <;> simp [h,ih]

theorem countIndex_map {ι κ:Type*} (f:κ→ι) (l:List κ) :
    countIndex (l.map f) = (countIndex l).mapDomain f := by
  induction l with
  | nil => simp
  | cons j l ih => simp [Finsupp.mapDomain_add,Finsupp.mapDomain_single,ih]

theorem countIndex_univ {ι:Type*} [Fintype ι] [DecidableEq ι] :
    countIndex (univ:Finset ι).toList = squarefreeIndex univ := by
  ext i
  rw [countIndex_apply, List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  simp

theorem factorialProd_add_single {ι:Type*} [Fintype ι] [DecidableEq ι]
    (c:ι→₀ℕ) (i:ι) :
    (∏ j, (((c+Finsupp.single i 1 : ι→₀ℕ) j).factorial : ℝ)) =
      ((c i:ℝ)+1)*(∏ j, ((c j).factorial : ℝ)) := by
  classical
  have hp : (∏ j∈univ.erase i, (((c+Finsupp.single i 1 : ι→₀ℕ) j).factorial:ℝ)) =
      ∏ j∈univ.erase i, ((c j).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [ne_of_mem_erase hj]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hp,
    ← Finset.mul_prod_erase _ (fun j=>((c j).factorial:ℝ)) (Finset.mem_univ i)]
  simp [Nat.factorial_succ,Nat.cast_mul]
  ring

theorem iterDerivative_coeff_zero {ι:Type*} [Fintype ι] [DecidableEq ι]
    (l:List ι) (P:MvPolynomial ι ℝ) :
    (iterDerivative l P).coeff 0 = P.coeff (countIndex l)*(∏i,((countIndex l i).factorial:ℝ)) := by
  induction l generalizing P with
  | nil => simp [iterDerivative]
  | cons i l ih =>
    change (iterDerivative l (pderiv i P)).coeff 0 = _
    rw [ih, coeff_pderiv, countIndex_cons, factorialProd_add_single]
    ring

theorem iterDerivative_clone {ι κ:Type*} [Fintype κ] [DecidableEq ι]
    (f:κ→ι) (l:List κ) (P:MvPolynomial ι ℝ) :
    iterDerivative l (cloneHom f P) = cloneHom f (iterDerivative (l.map f) P) := by
  induction l generalizing P with
  | nil => rfl
  | cons j l ih =>
    change iterDerivative l (pderiv j (cloneHom f P)) = cloneHom f (iterDerivative (l.map f) (pderiv (f j) P))
    rw [pderiv_clone,ih]

theorem clone_coeff_zero {ι κ:Type*} [Fintype κ] [DecidableEq ι]
    (f:κ→ι) (P:MvPolynomial ι ℝ) : (cloneHom f P).coeff 0 = P.coeff 0 := by
  have h := eval_cloneHom f (fun _=>0) P
  simpa [eval_zero',constantCoeff] using h

/-- Cloning formula for any finite map of clones into original variables. -/
theorem clone_squarefree_coeff {ι κ:Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f:κ→ι) (P:MvPolynomial ι ℝ) :
    (cloneHom f P).coeff (squarefreeIndex univ) =
      P.coeff ((squarefreeIndex (univ:Finset κ)).mapDomain f)*
        ∏ i, ((((squarefreeIndex (univ:Finset κ)).mapDomain f) i).factorial:ℝ) := by
  classical
  let l := (univ:Finset κ).toList
  have h := iterDerivative_coeff_zero l (cloneHom f P)
  rw [show countIndex l = squarefreeIndex (univ:Finset κ) from countIndex_univ] at h
  simp only [squarefreeIndex_apply,Finset.mem_univ,ite_true,Nat.factorial_one,Nat.cast_one,Finset.prod_const_one,mul_one] at h
  rw [← h,iterDerivative_clone,clone_coeff_zero,iterDerivative_coeff_zero,countIndex_map]
  rw [show countIndex l = squarefreeIndex (univ:Finset κ) from countIndex_univ]

/-- Exactly α_i clones of variable i. -/
abbrev Clones {ι:Type*} (α:ι→₀ℕ) := Σ i:ι, Fin (α i)

theorem clone_mapDomain {ι:Type*} [Fintype ι] [DecidableEq ι] (α:ι→₀ℕ) :
    (squarefreeIndex (univ:Finset (Clones α))).mapDomain Sigma.fst = α := by
  classical
  ext i
  rw [Finsupp.mapDomain_apply]
  unfold Finsupp.sum
  rw [squarefreeIndex_support]
  simp only [squarefreeIndex_apply, Finset.mem_univ, ite_true, Finsupp.single_apply]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji; simp [hji]
  · simp

theorem clones_card {ι:Type*} [Fintype ι] (α:ι→₀ℕ) :
    Fintype.card (Clones α) = α.sum (fun _ n=>n) := by
  classical
  rw [Fintype.card_sigma]
  simp [Finsupp.sum_fintype]

/-- Exact reverse polarization, valid even for nonhomogeneous polynomials. -/
theorem clone_full_polarization {ι:Type*} [Fintype ι] [DecidableEq ι]
    (α:ι→₀ℕ) (P:MvPolynomial ι ℝ) :
    (cloneHom (κ:=Clones α) Sigma.fst P).coeff (squarefreeIndex univ) =
      P.coeff α * ∏ i, ((α i).factorial:ℝ) := by
  rw [clone_squarefree_coeff,clone_mapDomain]

theorem coeff_nonneg_of_clone {ι:Type*} [Fintype ι] [DecidableEq ι]
    (α:ι→₀ℕ) (P:MvPolynomial ι ℝ)
    (h:0≤(cloneHom (κ:=Clones α) Sigma.fst P).coeff (squarefreeIndex univ)) :
    0≤P.coeff α := by
  rw [clone_full_polarization] at h
  exact nonneg_of_mul_nonneg_left h (Finset.prod_pos fun i _=> by exact_mod_cast Nat.factorial_pos (α i))

/-- Reindex the clones into Fin n for direct use with geometric families. -/
def cloneFinEquiv {ι:Type*} [Fintype ι] (α:ι→₀ℕ) (n:ℕ)
    (h:α.sum (fun _ k=>k)=n) : Fin n ≃ Clones α :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,clones_card,h])

def cloneFinMap {ι:Type*} [Fintype ι] (α:ι→₀ℕ) (n:ℕ)
    (h:α.sum (fun _ k=>k)=n) : Fin n→ι := Sigma.fst ∘ cloneFinEquiv α n h

theorem squarefreeIndex_mapDomain_equiv {ι κ:Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e:ι≃κ) :
    (squarefreeIndex (univ:Finset ι)).mapDomain e = squarefreeIndex (univ:Finset κ) := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  simp

theorem cloneFinMap_full_polarization {ι:Type*} [Fintype ι] [DecidableEq ι]
    (α:ι→₀ℕ) (n:ℕ) (h:α.sum (fun _ k=>k)=n) (P:MvPolynomial ι ℝ) :
    (cloneHom (cloneFinMap α n h) P).coeff (squarefreeIndex univ) =
      P.coeff α * ∏ i,((α i).factorial:ℝ) := by
  rw [clone_squarefree_coeff,cloneFinMap,Finsupp.mapDomain_comp,
    squarefreeIndex_mapDomain_equiv,clone_mapDomain]

theorem coeff_nonneg_of_cloneFin {ι:Type*} [Fintype ι] [DecidableEq ι]
    (α:ι→₀ℕ) (n:ℕ) (h:α.sum (fun _ k=>k)=n) (P:MvPolynomial ι ℝ)
    (hc:0≤(cloneHom (cloneFinMap α n h) P).coeff (squarefreeIndex univ)) :
    0≤P.coeff α := by
  rw [cloneFinMap_full_polarization] at hc
  exact nonneg_of_mul_nonneg_left hc (Finset.prod_pos fun i _=> by exact_mod_cast Nat.factorial_pos (α i))

end
#print axioms pderiv_clone
#print axioms clone_full_polarization
#print axioms coeff_nonneg_of_clone
#print axioms cloneFinMap_full_polarization
#print axioms coeff_nonneg_of_cloneFin
end AleskerMoment
