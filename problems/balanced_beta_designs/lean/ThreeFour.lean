module
public import problems.balanced_beta_designs.lean.SmallCharpoly
public import problems.balanced_beta_designs.lean.SpectralBridge
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem no_three_arithmetic {k A F : ℕ} (a : Fin 2→ℕ)
    (hparam : ∃ m : ℕ, 2≤m ∧ k=3*((3+1)*m+2))
    (hai : Function.Injective a) (ha : ∀ i, 0<a i ∧ a i<k)
    (hr : ∀ i, (Q k 3).charpoly.IsRoot (rootVal k (a i)))
    (hA : ∃ i, A=a i) (hmax : ∀ i,a i≤A)
    (hfac : 12*F=(k+1)*∏ i : Fin 2,(k-a i)*(k+a i+1))
    (s : ℕ→ℕ) (hloc : ∀ p, p.Prime → p∣F →
      0<s p ∧ k<p^s p ∧ p^s p≤k+A+1) : False := by
  obtain ⟨m,hm,hk⟩ := hparam
  have hk6 : 6<k := by omega
  have hk4 : k%4=2 := by omega
  have hk3 : k%3=0 := by omega
  obtain ⟨c,d,hdata,hd⟩ := q3_RootData a hk6 hk4 hk3 hai ha hr hfac
  have had : A=d := by
    rw [hd]
    apply le_antisymm
    · obtain ⟨i,hi⟩ := hA
      rw [hi]
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (hmax 0) (hmax 1)
  exact BalancedBetaThree.no_roots_localized hdata
    (fun p hp hpf => (hloc p hp hpf).2.1)
    (fun p hp hpf => by simpa [had] using (hloc p hp hpf).2.2)
theorem no_four_arithmetic {k : ℕ} (a : Fin 3→ℕ)
    (hparam : ∃ m : ℕ, 2≤m ∧ k=4*((4+1)*m+2))
    (hai : Function.Injective a) (ha : ∀ i, 0<a i ∧ a i<k)
    (hr : ∀ i, (Q k 4).charpoly.IsRoot (rootVal k (a i))) : False := by
  obtain ⟨m,hm,hk⟩ := hparam
  exact q4_no_three_roots a (by omega) (by omega) (by omega) hai ha hr
end BalancedBeta
