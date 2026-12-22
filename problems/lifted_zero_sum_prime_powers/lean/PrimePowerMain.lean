module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeAssembly
public import problems.lifted_zero_sum_prime_powers.lean.PrimeMaximal
public import problems.lifted_zero_sum_prime_powers.lean.PrimeSignedCount

@[expose] public section

open scoped BigOperators
namespace PrimeLift

/-- Abstract signed-count vanishing input, furnished by the prime-power
    group algebra or any other valid coefficient-vanishing theorem. -/
theorem bad_bound_of_vanishing {p q m r : ℕ} [Fact p.Prime]
    (hq : 1<q) (A : Fin m → Fin r → ℤ) (hbad : Bad (p:=q) A)
    (hvan : ∀ (m' r' : ℕ) (D : Fin m' → Fin r' → ℤ)
      (S : Finset (Fin m')) (y : Fin r' → ZMod q),
      r'*(q-1)<S.card → signedCoeff (R:=ZMod p) (res (p:=q) D) S y = 0) :
    m ≤ 2*r*(q-1) := by
  classical
  let coeff := signedCoeff (R:=ZMod p) (res (p:=q) A)
  apply bound_assembly A hbad coeff
  · simp [coeff,signedCoeff]
  · intro S h
    exact hvan m r A S 0 h
  · intro B hB hmax T hT
    let C : Finset (Fin m) := Finset.univ \ B
    have hBC : Disjoint B C := by
      exact Finset.disjoint_left.mpr (fun x hx hc => (Finset.mem_sdiff.mp hc).2 hx)
    have hTsub : T ⊆ C := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb => Finset.disjoint_left.mp hT hi hb⟩
    apply maximal_adjust (R:=ZMod p) (res (p:=q) A) B C hBC hB _ T hTsub
    intro U hU hne
    have hd := hBC.mono_right hU
    have hc : B.card < (B∪U).card := by
      rw [Finset.card_union_of_disjoint hd]
      have hpos := Finset.card_pos.mpr hne
      omega
    exact hmax _ hc
  · intro m' r' D hcol heq
    by_contra! hbig
    obtain ⟨y,hy⟩ := nonzero_signed_count (p:=p) (q:=q) D hq hcol heq
    exact hy (hvan m' r' D Finset.univ y (by simpa using hbig))

end PrimeLift
