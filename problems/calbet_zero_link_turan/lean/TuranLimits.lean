module
public import problems.calbet_zero_link_turan.lean.TuranAveraging
public import problems.calbet_zero_link_turan.lean.BinaryBasisLift
@[expose] public section

namespace SignedDaisies
open Finset
open scoped BigOperators Topology
noncomputable section

/-- Closure of forbidden-copy-free families under deletion and link. -/
def DeletionClosed (P : ForbiddenFamily) : Prop :=
  ∀ (n r : ℕ) (v : Fin (n+1)) (E : EdgeFamily (n+1)),
    ¬ P (n+1) r E → ¬ P n r (deleteVertex v E)

def LinkClosed (P : ForbiddenFamily) : Prop :=
  ∀ (n r : ℕ) (v : Fin (n+1)) (E : EdgeFamily (n+1)),
    ¬ P (n+1) (r+1) E → ¬ P n r (linkVertex v E)

/-- The infima are taken only over the range where the binomial denominator
is positive; the ordinary limit can nevertheless be expressed on all n. -/
def turanLimit (P : ForbiddenFamily) (r : ℕ) : ℝ :=
  ⨅ m : ℕ, turanFinite P (m+r) r

def linkTuranLimit (P : ForbiddenFamily) (s : ℕ) : ℝ :=
  ⨅ m : ℕ, turanLimit P (m+s)

theorem turanFinite_tail_antitone {P : ForbiddenFamily} (hP : DeletionClosed P) (r : ℕ) :
    Antitone (fun m : ℕ => turanFinite P (m+r) r) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [show m+1+r=m+r+1 by omega]
  exact turanFinite_delete (by omega) (hP (m+r) r)

theorem turanFinite_tail_bddBelow (P : ForbiddenFamily) (r : ℕ) :
    BddBelow (Set.range (fun m : ℕ => turanFinite P (m+r) r)) := by
  refine ⟨0, ?_⟩
  rintro x ⟨m,rfl⟩
  exact turanFinite_nonneg P (m+r) r

theorem turanFinite_tendsto {P : ForbiddenFamily} (hP : DeletionClosed P) (r : ℕ) :
    Filter.Tendsto (fun n => turanFinite P n r) Filter.atTop (𝓝 (turanLimit P r)) := by
  apply (Filter.tendsto_add_atTop_iff_nat (f := fun n => turanFinite P n r) r).mp
  exact tendsto_atTop_ciInf (turanFinite_tail_antitone hP r) (turanFinite_tail_bddBelow P r)

theorem turanLimit_nonneg (P : ForbiddenFamily) (r : ℕ) : 0 ≤ turanLimit P r := by
  unfold turanLimit
  exact le_ciInf (fun m => turanFinite_nonneg P (m+r) r)

/-- Increasing the common-root size cannot increase the limiting density.
The comparison uses equal surplus host size m, then takes infima. -/
theorem turanLimit_link_le {P : ForbiddenFamily} (hP : LinkClosed P) (r : ℕ) :
    turanLimit P (r+1) ≤ turanLimit P r := by
  unfold turanLimit
  apply le_ciInf
  intro m
  exact (ciInf_le (turanFinite_tail_bddBelow P (r+1)) m).trans
    (by simpa only [Nat.add_assoc] using
      (turanFinite_link (P := P) (n := m+r) (r := r) (by omega) (hP (m+r) r)))

theorem turanLimit_tendsto {P : ForbiddenFamily} (hP : LinkClosed P) (s : ℕ) :
    Filter.Tendsto (turanLimit P) Filter.atTop (𝓝 (linkTuranLimit P s)) := by
  apply (Filter.tendsto_add_atTop_iff_nat (f := turanLimit P) s).mp
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro m
    rw [show m+1+s=m+s+1 by omega]
    exact turanLimit_link_le hP (m+s)
  · refine ⟨0, ?_⟩
    rintro x ⟨m,rfl⟩
    exact turanLimit_nonneg P (m+s)

private theorem map_basis_image {α : Type*} [Fintype α] {n : ℕ}
    (e : Fin n ↪ Fin (n+1)) (f : α → Fin n) :
    (univ.image f).map e = univ.image (fun i => e (f i)) := by
  simp only [map_eq_image,image_image,Function.comp_def]

/-- Every copy in the vertex deletion lifts with the same roots and petals. -/
theorem binary_copy_delete {n s r : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1))
    (h : BinaryBasisCopy s r (deleteVertex v E)) : BinaryBasisCopy s r E := by
  classical
  obtain ⟨S,f,hS,hf,hdis,hE⟩ := h
  let e := v.succAboveEmb
  refine ⟨S.map e, fun i => e (f i), ?_, e.injective.comp hf, ?_, ?_⟩
  · simpa only [card_map] using hS
  · intro i hi
    exact hdis i ((mem_map' e).mp hi)
  · intro u hu
    have H := mem_deleteVertex.mp (hE u hu)
    rw [map_union, map_basis_image] at H
    exact H

/-- A copy in a vertex link lifts to the next augmentation: put that vertex
among the common roots, not among the petals. -/
theorem binary_copy_link {n s r : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1))
    (h : BinaryBasisCopy s r (linkVertex v E)) : BinaryBasisCopy s (r+1) E := by
  classical
  obtain ⟨S,f,hS,hf,hdis,hE⟩ := h
  let e := v.succAboveEmb
  refine ⟨insert v (S.map e), fun i => e (f i), ?_, e.injective.comp hf, ?_, ?_⟩
  · rw [card_insert_of_notMem (deletedVertex_not_mem v S),card_map]
    omega
  · intro i hi
    rcases mem_insert.mp hi with hi | hi
    · exact Fin.succAbove_ne v (f i) hi
    · exact hdis i ((mem_map' e).mp hi)
  · intro u hu
    have H := mem_linkVertex.mp (hE u hu)
    rw [map_union,map_basis_image,← insert_union] at H
    exact H

theorem fano_copy_delete {n r : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1))
    (h : B3Copy r (deleteVertex v E)) : B3Copy r E := by
  classical
  obtain ⟨S,f,hS,hf,hdis,hE⟩ := h
  let e := v.succAboveEmb
  refine ⟨S.map e, fun i => e (f i), ?_, e.injective.comp hf, ?_, ?_⟩
  · simpa only [card_map] using hS
  · intro i hi
    exact hdis i ((mem_map' e).mp hi)
  · intro a b c habc
    have H := mem_deleteVertex.mp (hE a b c habc)
    rw [map_union,map_insert,map_insert,map_singleton] at H
    exact H

theorem fano_copy_link {n r : ℕ} (v : Fin (n+1)) (E : EdgeFamily (n+1))
    (h : B3Copy r (linkVertex v E)) : B3Copy (r+1) E := by
  classical
  obtain ⟨S,f,hS,hf,hdis,hE⟩ := h
  let e := v.succAboveEmb
  refine ⟨insert v (S.map e), fun i => e (f i), ?_, e.injective.comp hf, ?_, ?_⟩
  · rw [card_insert_of_notMem (deletedVertex_not_mem v S),card_map]
    omega
  · intro i hi
    rcases mem_insert.mp hi with hi | hi
    · exact Fin.succAbove_ne v (f i) hi
    · exact hdis i ((mem_map' e).mp hi)
  · intro a b c habc
    have H := mem_linkVertex.mp (hE a b c habc)
    rw [map_union,map_insert,map_insert,map_singleton,← insert_union] at H
    exact H

def binaryForbidden (s : ℕ) : ForbiddenFamily := fun _ r E => BinaryBasisCopy s r E

def fanoForbidden : ForbiddenFamily := fun _ r E => B3Copy r E

theorem binary_deletionClosed (s : ℕ) : DeletionClosed (binaryForbidden s) :=
  fun _ _ v E h hcopy => h (binary_copy_delete v E hcopy)

theorem binary_linkClosed (s : ℕ) : LinkClosed (binaryForbidden s) :=
  fun _ _ v E h hcopy => h (binary_copy_link v E hcopy)

theorem fano_deletionClosed : DeletionClosed fanoForbidden :=
  fun _ _ v E h hcopy => h (fano_copy_delete v E hcopy)

theorem fano_linkClosed : LinkClosed fanoForbidden :=
  fun _ _ v E h hcopy => h (fano_copy_link v E hcopy)

end
end SignedDaisies
