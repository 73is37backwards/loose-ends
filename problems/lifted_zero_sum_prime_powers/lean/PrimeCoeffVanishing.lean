module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeLiftDefs
public import problems.lifted_zero_sum_prime_powers.lean.PrimeMaximal
public import problems.lifted_zero_sum_prime_powers.lean.PrimePowerNilpotent
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped BigOperators
namespace PrimeLift

/-- The signed subset count is precisely a group-algebra coefficient. -/
theorem signedCoeff_eq_prod_coeff {p q r m : ℕ} (a : Fin m → Fin r → ZMod q)
    (S : Finset (Fin m)) (y : Fin r → ZMod q) :
    signedCoeff (R:=ZMod p) a S y =
      (∏ i ∈ S, (1 - delta (p:=p) (a i))).coeff y := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
      simp [signedCoeff, AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]
  | @insert j S hj ih =>
      rw [signedCoeff_insert a S j hj y, Finset.prod_insert hj, sub_mul, one_mul]
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      simp only [delta, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
      rw [ih y, ih (y-a j)]
      congr 2
      abel

theorem signedCoeff_primePower_zero {p e r m : ℕ} [Fact p.Prime]
    (a : Fin m → Fin r → ZMod (p^e)) (S : Finset (Fin m))
    (y : Fin r → ZMod (p^e)) (h : r*(p^e-1)<S.card) :
    signedCoeff (R:=ZMod p) a S y = 0 := by
  classical
  let en : Fin S.card ≃ {i : Fin m // i ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card {i : Fin m // i ∈ S} = S.card)).symm
  have hz := delta_product_zero (p:=p) (e:=e) (fun i : Fin S.card => a (en i).1) h
  have he : (∏ i : Fin S.card, (1-delta (p:=p) (a (en i).1))) =
      ∏ i ∈ S, (1-delta (p:=p) (a i)) := by
    calc
      _ = ∏ i : {i : Fin m // i ∈ S}, (1-delta (p:=p) (a i.1)) :=
        en.prod_comp _
      _ = _ := Finset.prod_coe_sort S (fun i : Fin m => (1 - delta (p:=p) (a i)))
  rw [signedCoeff_eq_prod_coeff, ← he, hz]
  simp

/-- Integer-vector specialization matching the assembly interface. -/
theorem primePower_vanishing {p e : ℕ} [Fact p.Prime]
    (m r : ℕ) (D : Fin m → Fin r → ℤ)
    (S : Finset (Fin m)) (y : Fin r → ZMod (p^e))
    (h : r*(p^e-1)<S.card) :
    signedCoeff (R:=ZMod p) (res (p:=p^e) D) S y = 0 :=
  signedCoeff_primePower_zero (res (p:=p^e) D) S y h

end PrimeLift
