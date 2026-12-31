module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.MixedTile
@[expose] public section
namespace AleskerMoment
open scoped BigOperators
open Finset MvPolynomial Finsupp
noncomputable section

/-- Relabeling the Minkowski summands is literally a finite sum reindexing. -/
theorem weightedSum_reindex {d m n : ℕ} (e : Fin n ≃ Fin m)
    (K : Fin m → Set (Vec d)) (lam : Fin n → ℝ) :
    weightedSum (fun i=>K (e i)) lam = weightedSum K (lam ∘ e.symm) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fun i=>z (e.symm i),?_ ,?_⟩
    · intro i
      simpa using hz (e.symm i)
    · exact Fintype.sum_equiv e _ _ (by intro i; simp)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fun i=>z (e i),fun i=>hz (e i),?_⟩
    exact Fintype.sum_equiv e.symm _ _ (by intro i; simp)

theorem momentPoly_reindex {d m n : ℕ} (e : Fin n ≃ Fin m)
    (K : Fin m → Set (Vec d)) (w : Vec d → ℝ)
    (P : MvPolynomial (Fin m) ℝ) (h : MomentPoly K w P) :
    MomentPoly (fun i=>K (e i)) w (rename e.symm P) := by
  intro lam hlam
  rw [eval_rename]
  rw [h (lam ∘ e.symm) (fun i=>hlam (e.symm i)),weightedSum_reindex]

theorem squarefree_rename_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (P : MvPolynomial ι ℝ) :
    (rename e P).coeff (squarefreeIndex (univ:Finset κ)) =
      P.coeff (squarefreeIndex (univ:Finset ι)) := by
  have heq : (squarefreeIndex (univ:Finset ι)).mapDomain e =
      squarefreeIndex (univ:Finset κ) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  rw [←heq,coeff_rename_mapDomain e e.injective]

end
#print axioms weightedSum_reindex
#print axioms momentPoly_reindex
#print axioms squarefree_rename_equiv
end AleskerMoment
