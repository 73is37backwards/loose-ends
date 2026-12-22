module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeLiftDefs
public import problems.lifted_zero_sum_prime_powers.lean.PrimeMaximal
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Push

@[expose] public section
open scoped BigOperators
namespace PrimeLift
open Classical
noncomputable section

variable {p q m r : Nat} [Fact p.Prime]

theorem prefix_nonzero (A : Fin m → Fin r → ℤ) (hq : 1 < q)
    (hcol : ∀ i, res (p:=q) A i ≠ 0)
    (heq : ∀ P Q : Finset (Fin m),
      (∑ i ∈ P, res (p:=q) A i) = (∑ i ∈ Q, res (p:=q) A i) →
      ∀ j, (q:ℤ)^2 ∣ (∑ i ∈ P, A i j) - ∑ i ∈ Q, A i j)
    (S : Finset (Fin m)) :
      ∃ y : Fin r → ZMod q, signedCoeff (R:=ZMod p) (res (p:=q) A) S y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp [signedCoeff]⟩
  | @insert i S hi ih =>
      obtain ⟨y, hy⟩ := ih
      by_contra! hno
      have hinv (z : Fin r → ZMod q) :
          signedCoeff (R:=ZMod p) (res (p:=q) A) S (z+res (p:=q) A i) =
          signedCoeff (R:=ZMod p) (res (p:=q) A) S z := by
        have h := hno (z+res (p:=q) A i)
        rw [signedCoeff_insert (res (p:=q) A) S i hi, add_sub_cancel_right] at h
        exact sub_eq_zero.mp h
      have horbit (k : ℕ) :
          signedCoeff (R:=ZMod p) (res (p:=q) A) S (y+k • res (p:=q) A i) =
          signedCoeff (R:=ZMod p) (res (p:=q) A) S y := by
        induction k with
        | zero => simp
        | succ k ih =>
            rw [succ_nsmul, ← add_assoc, hinv, ih]
      have hrep (k : ℕ) : ∃ I ⊆ S,
          (∑ j ∈ I, res (p:=q) A j) = y+k • res (p:=q) A i := by
        have hnz : signedCoeff (R:=ZMod p) (res (p:=q) A) S
              (y+k • res (p:=q) A i) ≠ 0 := by rwa [horbit]
        exact signedCoeff_support (res (p:=q) A) S _ hnz
      choose I hIS hIts using hrep
      have hni (k : ℕ) : i ∉ I k := fun h => hi (hIS k h)
      have hstep (k : ℕ) (j : Fin r) :
          (q:ℤ)^2 ∣ (∑ z ∈ I (k+1), A z j) -
            (∑ z ∈ I k, A z j) - A i j := by
        have he : (∑ z ∈ I (k+1), res (p:=q) A z) =
            ∑ z ∈ insert i (I k), res (p:=q) A z := by
          rw [hIts, Finset.sum_insert (hni k), hIts, succ_nsmul]
          abel
        have hd := heq (I (k+1)) (insert i (I k)) he j
        rw [Finset.sum_insert (hni k)] at hd
        convert hd using 1; ring
      have htele (k : ℕ) (j : Fin r) :
          (q:ℤ)^2 ∣ (∑ z ∈ I k, A z j) -
            (∑ z ∈ I 0, A z j) - (k:ℤ)*A i j := by
        induction k with
        | zero => simp
        | succ k ih =>
            have hh := Int.dvd_add (hstep k j) ih
            convert hh using 1; simp only [Nat.cast_add, Nat.cast_one]; ring
      have hpz : q • res (p:=q) A i = 0 := by
        funext j
        change q • res (p:=q) A i j = (0 : ZMod q)
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hcycle : (∑ z ∈ I q, res (p:=q) A z) =
          ∑ z ∈ I 0, res (p:=q) A z := by
        rw [hIts, hIts, hpz, zero_nsmul]
      apply hcol i
      funext j
      have hh := Int.dvd_sub (heq (I q) (I 0) hcycle j) (htele q j)
      have hmul : (q:ℤ)^2 ∣ (q:ℤ)*A i j := by convert hh using 1; ring
      rw [pow_two] at hmul
      have hq0 : (q:ℤ) ≠ 0 := by omega
      have hd := (Int.mul_dvd_mul_iff_left hq0).mp hmul
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

theorem nonzero_signed_count (A : Fin m → Fin r → ℤ) (hq : 1 < q)
    (hcol : ∀ i, res (p:=q) A i ≠ 0)
    (heq : ∀ P Q : Finset (Fin m),
      (∑ i ∈ P, res (p:=q) A i) = (∑ i ∈ Q, res (p:=q) A i) →
      ∀ j, (q:ℤ)^2 ∣ (∑ i ∈ P, A i j) - ∑ i ∈ Q, A i j) :
    ∃ y : Fin r → ZMod q,
      signedCoeff (R:=ZMod p) (res (p:=q) A) Finset.univ y ≠ 0 :=
  prefix_nonzero A hq hcol heq Finset.univ

end
end PrimeLift
