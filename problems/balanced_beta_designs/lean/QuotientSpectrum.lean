module
public import problems.balanced_beta_designs.lean.QuotientAlgebra
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem q_charpoly_eq_minpoly {k R : ℕ} (hk : 0<k) :
    (Q k R).charpoly = minpoly ℚ (Q k R) := by
  have hm := minpoly.monic (Matrix.isIntegral (Q k R))
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm (Matrix.charpoly_monic _)
    (Matrix.minpoly_dvd_charpoly _)
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  by_contra! h
  exact q_monic_nonzero_eval hk hm (by omega) (minpoly.aeval _ _)
theorem q_root_set {k R : ℕ} (hk : 0<k) (T : Finset ℚ)
    (hAnn : Polynomial.aeval (Q k R) (∏ x ∈ T, (X-C x)) = 0) :
    ∃ S : Finset ℚ, S⊆T ∧ S.card=R+1 ∧
      (Q k R).charpoly=∏ x ∈ S, (X-C x) := by
  classical
  let p := (Q k R).charpoly
  let g : ℚ[X] := ∏ x ∈ T, (X-C x)
  have hgM : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  have hgs : g.Splits := Polynomial.Splits.prod (fun _ _ => Polynomial.Splits.X_sub_C _)
  have hdiv : p∣g := by
    change (Q k R).charpoly ∣ g
    rw [q_charpoly_eq_minpoly hk]
    exact minpoly.dvd ℚ _ hAnn
  have hps : p.Splits := hgs.of_dvd hgM.ne_zero hdiv
  have hgr : g.roots = T.val := Polynomial.roots_prod_X_sub_C T
  have hsub : p.roots≤T.val := hgr ▸ Polynomial.roots.le_of_dvd hgM.ne_zero hdiv
  have hnodup : p.roots.Nodup := Multiset.nodup_of_le hsub T.nodup
  let S : Finset ℚ := ⟨p.roots,hnodup⟩
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    exact Multiset.mem_of_le hsub hx
  · change p.roots.card = R+1
    rw [← hps.natDegree_eq_card_roots]
    simp [p]
  · change p = (p.roots.map (fun x=>X-C x)).prod
    exact hps.eq_prod_roots_of_monic (Matrix.charpoly_monic _)
theorem q_eigenvector_of_root {k R : ℕ} (hk : 0<k) {x : ℚ}
    (hx : (Q k R).charpoly.IsRoot x) :
    ∃ f : Fin (R+1)→ℚ, f≠0 ∧ Q k R *ᵥ f = x • f := by
  have hroot : (minpoly ℚ (Matrix.toLin' (Q k R))).IsRoot x := by
    rw [Matrix.minpoly_toLin', ←q_charpoly_eq_minpoly hk]
    exact hx
  have hv := Module.End.hasEigenvalue_of_isRoot hroot
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp hv
  exact ⟨f,hne,by simpa [Matrix.toLin'_apply] using (Module.End.mem_eigenspace_iff.mp hf)⟩
theorem q_root_of_eigenvector {k R : ℕ} (hk : 0<k) {x : ℚ}
    {f : Fin (R+1)→ℚ} (hf : f≠0) (he : Q k R *ᵥ f = x • f) :
    (Q k R).charpoly.IsRoot x := by
  have hv : Module.End.HasEigenvalue (Matrix.toLin' (Q k R)) x := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    exact Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using he),hf⟩
  have hh := Module.End.isRoot_of_hasEigenvalue hv
  simpa [Matrix.minpoly_toLin',←q_charpoly_eq_minpoly hk] using hh
end BalancedBeta
