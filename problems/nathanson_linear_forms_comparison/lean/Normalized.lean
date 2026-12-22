module

public import problems.nathanson_linear_forms_comparison.lean.FieldCount
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section

/-- Primitive integer coefficient lists admit only the scalar ±1 under a
rational proportionality and permutation. -/
theorem primitive_proportional_sign {h : ℕ} (u w : Fin h→ℤ)
    (hu : (univ.gcd (fun i => (u i).natAbs))=1)
    (hw : (univ.gcd (fun i => (w i).natAbs))=1)
    (e : Fin h ≃ Fin h) (c : ℚ)
    (hc : ∀ i,(w i:ℚ)=c*(u (e i):ℚ)) :
    (∀ i,w i=u (e i)) ∨ (∀ i,w i= -u (e i)) := by
  classical
  have H (i : Fin h) : w i*(c.den:ℤ)=c.num*u (e i) := by
    have H := hc i
    rw [←c.num_div_den,div_mul_eq_mul_div] at H
    have Hd : (c.den:ℚ)≠0 := by exact_mod_cast c.den_nz
    have H' := (eq_div_iff Hd).mp H
    exact_mod_cast H'
  have Habs (i : Fin h) : (w i).natAbs*c.den=c.num.natAbs*(u (e i)).natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (H i)
  have hdiv (j : Fin h) : c.den∣(u j).natAbs := by
    obtain ⟨i,rfl⟩ := e.surjective j
    apply c.reduced.symm.dvd_of_dvd_mul_left
    rw [←Habs i]
    exact dvd_mul_left _ _
  have hD : c.den∣1 := by
    rw [←hu]
    exact dvd_gcd (fun i _ => hdiv i)
  have hd : c.den=1 := Nat.dvd_one.mp hD
  have hMul (i : Fin h) : w i=c.num*u (e i) := by
    simpa [hd] using H i
  have hNum : c.num.natAbs∣1 := by
    rw [←hw]
    apply Finset.dvd_gcd
    intro i _
    rw [hMul i,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hn : c.num.natAbs=1 := Nat.dvd_one.mp hNum
  have hs : c.num=1 ∨ c.num= -1 := by omega
  rcases hs with hs|hs
  · left; intro i; simpa [hs] using hMul i
  · right; intro i; simpa [hs] using hMul i

theorem primitive_inequivalent_rat {h : ℕ} (u w : Fin h→ℤ)
    (hu : univ.gcd (fun i => (u i).natAbs)=1)
    (hw : univ.gcd (fun i => (w i).natAbs)=1)
    (hn : ∀ e : Fin h ≃ Fin h, (¬∀ i,w i=u (e i)) ∧ (¬∀ i,w i= -u (e i))) :
    ∀ e : Fin h ≃ Fin h, ∀ c : ℚ, ¬∀ i,(w i:ℚ)=c*(u (e i):ℚ) := by
  intro e c hc
  rcases primitive_proportional_sign u w hu hw e c hc with H|H
  · exact (hn e).1 H
  · exact (hn e).2 H

#print axioms primitive_inequivalent_rat
end
end NathansonComparison
