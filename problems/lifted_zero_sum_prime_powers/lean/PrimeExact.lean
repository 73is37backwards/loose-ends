module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeLower
public import problems.lifted_zero_sum_prime_powers.lean.PrimePowerComplete
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped BigOperators
namespace PrimeLift

def Good {q m r : Nat} (A : Fin m → Fin r → ℤ) : Prop :=
  ∃ I : Finset (Fin m), I.Nonempty ∧ (∑ i∈I,res (p:=q) A i)=0 ∧
    ∃ j, ¬ ((q:ℤ)^2) ∣ ∑ i∈I,A i j

theorem bad_iff_not_good {q m r : Nat} {A : Fin m → Fin r → ℤ}
    (hcol : ∀ i,res (p:=q) A i ≠0) : Bad (p:=q) A ↔ ¬ Good (q:=q) A := by
  constructor
  · intro hb ⟨I,_,hz,j,hj⟩
    exact hj (hb.2 I hz j)
  · intro h
    refine ⟨hcol,?_⟩
    intro I hI j
    by_cases hn : I.Nonempty
    · by_contra hh
      exact h ⟨I,hn,hI,j,hh⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem threshold_res {p e r m : Nat} (hp : p.Prime) (he : 0<e) :
    (∀ A : Fin m → Fin r → ℤ, (∀ i,res (p:=p^e) A i ≠0) →
      Good (q:=p^e) A) ↔ 2*r*(p^e-1)<m := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1<p^e := one_lt_pow₀ hp.one_lt he.ne'
  constructor
  · intro h
    by_contra hh
    have hm : m≤2*(p^e-1)*r := by
      rw [show 2*(p^e-1)*r=2*r*(p^e-1) by ac_rfl]
      omega
    obtain ⟨A,hA⟩ := exists_bad_below (p^e) r m hq hm
    exact (bad_iff_not_good hA.1).mp hA (h A hA.1)
  · intro h A hcol
    classical
    by_contra hng
    have hb := (bad_iff_not_good hcol).mpr hng
    have hu := primePower_bad_bound he A hb
    omega

theorem zero_res_iff {q m r : Nat} (A : Fin m → Fin r → ℤ)
    (I : Finset (Fin m)) :
    (∑ i∈I,res (p:=q) A i)=0 ↔ ∀ j, (q:ℤ) ∣ ∑ i∈I,A i j := by
  constructor
  · intro hz j
    have h := congrFun hz j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [res,Finset.sum_apply] using h
  · intro hz
    ext j
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz j)
    simpa [res,Finset.sum_apply] using h

theorem admissible_iff {q m r : Nat} (A : Fin m → Fin r → ℤ) :
    (∀ i,res (p:=q) A i ≠0) ↔ ∀ i, ∃ j, ¬ (q:ℤ) ∣ A i j := by
  classical
  constructor
  · intro h i
    by_contra hh
    push Not at hh
    apply h i
    ext j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hh j)
  · intro h i hh
    obtain ⟨j,hj⟩ := h i
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hh j))

theorem threshold_integer {p e r m : Nat} (hp : p.Prime) (he : 0<e) :
    (∀ A : Fin m → Fin r → ℤ, (∀ i, ∃ j, ¬ ((p^e:ℕ):ℤ) ∣ A i j) →
      ∃ I : Finset (Fin m), I.Nonempty ∧
        (∀ j, ((p^e:ℕ):ℤ) ∣ ∑ i∈I,A i j) ∧
        (∃ j, ¬ (((p^e:ℕ):ℤ)^2) ∣ ∑ i∈I,A i j)) ↔ 2*r*(p^e-1)<m := by
  have h := threshold_res (p:=p) (e:=e) (r:=r) (m:=m) hp he
  rw [←h]
  constructor
  · intro hh A hcol
    obtain ⟨I,hI,hz,hn⟩ := hh A ((admissible_iff (q:=p^e) A).mp hcol)
    exact ⟨I,hI,(zero_res_iff (q:=p^e) A I).mpr hz,hn⟩
  · intro hh A hcol
    obtain ⟨I,hI,hz,hn⟩ := hh A ((admissible_iff (q:=p^e) A).mpr hcol)
    exact ⟨I,hI,(zero_res_iff (q:=p^e) A I).mp hz,hn⟩

theorem sharp_prime_power {p e r : Nat} (hp : p.Prime) (he : 0<e) :
    IsLeast {m : Nat | 0<m ∧ ∀ A : Fin m → Fin r → ℤ,
        (∀ i, ∃ j, ¬ ((p^e:ℕ):ℤ) ∣ A i j) →
        ∃ I : Finset (Fin m), I.Nonempty ∧
          (∀ j, ((p^e:ℕ):ℤ) ∣ ∑ i∈I,A i j) ∧
          (∃ j, ¬ (((p^e:ℕ):ℤ)^2) ∣ ∑ i∈I,A i j)}
      (2*r*(p^e-1)+1) := by
  constructor
  · exact ⟨by omega,(threshold_integer (p:=p) (e:=e) (r:=r) (m:=2*r*(p^e-1)+1) hp he).mpr (by omega)⟩
  · intro m hm
    have h' := (threshold_integer (p:=p) (e:=e) (r:=r) (m:=m) hp he).mp hm.2
    omega

end PrimeLift
