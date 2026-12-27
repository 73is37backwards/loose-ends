module
public import problems.balanced_beta_designs.lean.SpectralBridge
public import problems.balanced_beta_designs.lean.Intertwine
public import problems.balanced_beta_designs.lean.Steiner
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
variable {α : Type*} [DecidableEq α]
theorem beta_spectral_data {U : Finset α} {k R : ℕ} {C : Family α}
    (h : Beta U k R C) (hnt : Nontrivial C) (hR : 2≤R) :
    ∃ a : Fin (R-1)→ℕ, Function.Injective a ∧ (∀ i, 0<a i ∧ a i<k) ∧
      (∀ i,(a i)*(a i+1)≤4*(R-1)*k) ∧
      (R=3 → ∀ i,(a i)*(a i+1)≤7*k) ∧
      (Q k R).charpoly=(X-Polynomial.C ((k:ℚ)^2))*nonprincipal k (R-1) a ∧
      (∀ i, (Q k R).charpoly.IsRoot (rootVal k (a i))) ∧
      Polynomial.aeval (A U k) (nonprincipal k (R-1) a) (F U k C 0)=
        ((k:ℚ)*R*((R-1).factorial:ℚ)^2) • one U k := by
  obtain ⟨_,hk,_,_⟩ := beta_steiner_parameters h hnt hR
  have hkR : R<k := by nlinarith
  obtain ⟨B,hB,_,_,_,_⟩ := hnt
  have hC : C.Nonempty := ⟨B,hB⟩
  have hAnn := quotient_spectrum_annihilator h (by omega : 0<R) hkR.le hC
  change Polynomial.aeval (Q k R)
    (∏ j ∈ Finset.range (k+1), (X-Polynomial.C (((k:ℚ)-j)^2-j)))=0 at hAnn
  obtain ⟨a,hai,ha,hw,hw3,hpoly,hr,hproj⟩ := q_data hkR hR hAnn
  exact ⟨a,hai,ha,hw,hw3,hpoly,hr,projector_realized h (by omega) hkR.le hproj⟩
end BalancedBeta
