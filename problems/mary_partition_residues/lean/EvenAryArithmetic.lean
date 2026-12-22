module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace EvenAryArithmetic

theorem odd_unit (v : ℕ) (hv : 5 ≤ v) (hvodd : v % 2 = 1) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ 2*v ∧ u % 4 = 3 ∧ u.Coprime (2*v) := by
  by_cases hv1 : v % 4 = 1
  · let u := v-2
    have hu : u % 4 = 3 := by dsimp [u]; omega
    have h2 : u.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have h4 : u.Coprime 4 := by simpa using h2.pow_right 2
    refine ⟨u, by dsimp [u]; omega, by dsimp [u]; omega, hu, ?_⟩
    unfold Nat.Coprime at *
    rw [show 2*v = 4+2*u by dsimp [u]; omega, Nat.gcd_add_mul_right_right]
    exact h4
  · let u := v-4
    have hu : u % 4 = 3 := by dsimp [u]; omega
    have h2 : u.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have h8 : u.Coprime 8 := by simpa using h2.pow_right 3
    refine ⟨u, by dsimp [u]; omega, by dsimp [u]; omega, hu, ?_⟩
    unfold Nat.Coprime at *
    rw [show 2*v = 8+2*u by dsimp [u]; omega, Nat.gcd_add_mul_right_right]
    exact h8

theorem witness (v a : ℕ) (hv : 5 ≤ v) (hvodd : v % 2 = 1)
    (_ha : 1 ≤ a) (ha' : a ≤ 2*v) (haodd : a % 2 = 1) :
    ∃ u j k : ℕ, 1 ≤ u ∧ u ≤ 2*v ∧ u % 4 = 3 ∧
      1 ≤ j ∧ j ≤ 2*v ∧ j % 2 = 1 ∧ u*j = a+2*v*k := by
  obtain ⟨u, hu, hu', hu4, hcop⟩ := odd_unit v hv hvodd
  let : NeZero (2*v) := ⟨by omega⟩
  let w : (ZMod (2*v))ˣ := ZMod.unitOfCoprime u hcop
  let z : ZMod (2*v) := ↑w⁻¹ * (a : ZMod (2*v))
  let j := z.val
  have hjlt : j < 2*v := ZMod.val_lt z
  have heq : (u : ZMod (2*v)) * (j : ZMod (2*v)) = a := by
    rw [← ZMod.coe_unitOfCoprime u hcop]
    change (↑w : ZMod (2*v)) * (z.val : ZMod (2*v)) = a
    rw [ZMod.natCast_zmod_val]
    change (↑w : ZMod (2*v)) * (↑w⁻¹ * (a : ZMod (2*v))) = a
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hmod : u*j % (2*v) = a % (2*v) := by
    apply (ZMod.natCast_eq_natCast_iff (u*j) a (2*v)).mp
    simpa using heq
  have hmod2 := Nat.ModEq.of_dvd (show 2 ∣ 2*v from ⟨v, rfl⟩) (show u*j ≡ a [MOD 2*v] from hmod)
  have hjodd : j%2 = 1 := by
    change u*j%2 = a%2 at hmod2
    rw [Nat.mul_mod, show u%2=1 by omega, one_mul, Nat.mod_mod] at hmod2
    omega
  have hamod : a%(2*v)=a := Nat.mod_eq_of_lt (by omega)
  refine ⟨u, j, (u*j)/(2*v), hu, hu', hu4, by omega, by omega, hjodd, ?_⟩
  have hdiv := Nat.mod_add_div (u*j) (2*v)
  rw [hmod, hamod] at hdiv
  exact hdiv.symm

end EvenAryArithmetic
