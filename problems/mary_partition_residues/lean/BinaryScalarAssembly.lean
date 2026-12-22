module

public import problems.mary_partition_residues.lean.BinaryScalarOrbit
public import Mathlib.Algebra.Group.Hom.Basic

@[expose] public section

namespace BinaryScalar

/-- Stable seed powers are reached by the two actual additive operations.
A word W is allowed to be a projected multi-digit macro. -/
theorem reachable_scaled {S : Type*} [AddMonoid S]
    (Reach : S→Prop) (E W : S→+S) (v : S) (α β : ℕ)
    (hv : Reach v) (hE : ∀ s,Reach s→Reach (E s)) (hW : ∀ s,Reach s→Reach (W s))
    (hα : E v=α•v) (hβ : E (W v)=β•v) (i k : ℕ) (hi : i≤1) :
    Reach ((α^i*β^k)•v) := by
  let G := E.comp W
  have hG : ∀ s,Reach s→Reach (G s) := fun s hs=>hE _ (hW _ hs)
  have hg : G v=β•v := hβ
  have hk : ∀ k : ℕ,Reach ((β^k)•v) := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have h := hG _ ih
      have heq : G ((β^k)•v) = (β^(k+1))•v := by
        rw [map_nsmul,hg,pow_succ,mul_nsmul']
      exact heq ▸ h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
  · simpa using hk k
  · have h := hE _ (hk k)
    have heq : E ((β^k)•v)=(α^1*β^k)•v := by
      rw [map_nsmul,hα,pow_one,mul_nsmul]
    exact heq ▸ h

/-- Abstract coverage theorem. The four terminal forms can read an unprojected
digit continuation; they need not return a stable state. -/
theorem abstract_coverage {S : Type*} [AddMonoid S] {a α β r : ℕ}
    (ha : 4≤a) (hαmod:α%8=7) (hβmod:β%16=9)
    (Reach : S→Prop) (E W : S→+S) (v : S)
    (hv : Reach v) (hE : ∀ s,Reach s→Reach (E s)) (hW : ∀ s,Reach s→Reach (W s))
    (hα : E v=α•v) (hβ : E (W v)=β•v)
    (P : Fin 4→S→+ZMod (2^(a+1))) (f : Fin 4→ℕ)
    (hP : ∀ j,P j v=(f j:ZMod (2^(a+1))))
    (hf0:f 0%16=10) (hf1:f 1%16=14) (hf2:f 2%32=4) (hf3:f 3%32=12)
    (hr:2∣r) (hr8:r%8≠0) :
    ∃ s : S,Reach s ∧ ∃ j : Fin 4,P j s=(r:ZMod (2^(a+1))) := by
  obtain ⟨j,i,k,hi,hk,hval⟩ := select_terminal ha hαmod hβmod f hf0 hf1 hf2 hf3 hr hr8
  let s := (α^i*β^k)•v
  refine ⟨s,reachable_scaled Reach E W v α β hv hE hW hα hβ i k hi,j,?_⟩
  change P j ((α^i*β^k)•v)=(r:ZMod (2^(a+1)))
  rw [map_nsmul,hP,nsmul_eq_mul,←Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa only [Nat.mul_comm] using hval)

end BinaryScalar
