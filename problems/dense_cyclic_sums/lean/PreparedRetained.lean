module

public import problems.dense_cyclic_sums.lean.PreparedTemplate

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {G C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq C]

omit [Fintype G] in
/-- The actual originally retained vertices are a subset of the full template
pair vertices, including after representative transport. -/
theorem PreparedTemplate.retained_actual_disjoint {X Y Z : Finset G} {ell : ℕ}
    {param : Fin ell→G×G} {ω : Marking (PartnerVertex G) (Fin ell)} {m : ℕ}
    (P : PreparedTemplate X Y Z param ω m) (f : G→C) (S : AbsPiece G C)
    (hd : (pieceUnion P.allPairs (signedTemplatePair f)).disj S) :
    Disjoint (tagPiece S) ((occupiedPairs (fun ij : Fin ell×Fin 3 => retainedPairs ω ij.1
      (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2))).image (liftPartnerVertex f)) := by
  have hsub : occupiedPairs (fun ij : Fin ell×Fin 3 => retainedPairs ω ij.1
      (signedPartnerPairs X Y Z (param ij.1).1 (param ij.1).2 ij.2)) ⊆ occupiedPairs P.Q := by
    intro v hv
    obtain ⟨ij,_,hp⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a,ha,hv'⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨ij,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨a,(P.retained_flexible ij).trans ((P.extend ij).2.1) ha,hv'⟩⟩
  have h := tagPiece_disj.mpr hd
  rw [show tagPiece (pieceUnion P.allPairs (signedTemplatePair f)) =
    (occupiedPairs P.Q).image (liftPartnerVertex f) from signedTemplate_tag_occupied f P.Q] at h
  exact h.symm.mono_right (Finset.image_subset_image hsub)

end DenseCyclicSums
