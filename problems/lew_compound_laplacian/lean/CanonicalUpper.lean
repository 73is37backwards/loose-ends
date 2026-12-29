module

public import problems.lew_compound_laplacian.lean.SectorUpper

@[expose] public section

namespace LewEnergy

open Lew.Pinning Lew.Fermion
open scoped BigOperators

noncomputable section

/-- The order on the vertices picks precisely one representative, matching the original
source-matrix convention. -/
def canonicalEdges {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] : Finset (Fin n×Fin n) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ A e.1 e.2)

theorem sum_allEdges {ι : Type*} [Fintype ι] (A : ι → ι → Prop) [DecidableRel A] (w : ι → ι → ℝ) :
    (∑ e ∈ allEdges A, w e.1 e.2) = ∑ i, ∑ j, if A i j then w i j else 0 := by
  simp only [allEdges, Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]

/-- Exact, signed double-counting between physical-edge and ordered-pair conventions. -/
theorem graph_energy_identity {n h : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A]
    (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i) (f : SectorCfg n h → ℝ) :
    (∑ e ∈ canonicalEdges A, Wave.energy (edgeK e.1 e.2) f) =
      ∑ e ∈ allEdges A, Wave.energy (halfK e) f := by
  classical
  let w := fun i j ↦ Wave.energy (edgeK i j) f
  have hw (i j : Fin n) : w i j=w j i := by
    have H : (edgeK i j : SectorCfg n h → SectorCfg n h → ℝ) = edgeK j i := by
      funext x y; unfold edgeK; ring
    exact congrArg (fun m ↦ Wave.energy m f) H
  have hset : canonicalEdges A = allEdges (fun i j ↦ i < j ∧ A i j) := by
    ext e; simp [canonicalEdges, allEdges]
  have Hor := sum_oriented Finset.univ (fun _ : Fin n ↦ (0:ℝ)) A w hirr hsym hw
  simp only [Finset.sum_filter,before,lt_self_iff_false,true_and,false_or] at Hor
  change (∑ e ∈ canonicalEdges A, w e.1 e.2) = _
  rw [hset, sum_allEdges]
  calc
    _ = ∑ i, ∑ j, if A i j ∧ i < j then w i j else 0 := by simp_rw [and_comm]
    _ = (∑ i, ∑ j, if A i j then w i j else 0)/2 := by linarith only [Hor]
    _ = ∑ e ∈ allEdges A, Wave.energy (halfK e) f := by
      rw [← sum_allEdges A w, Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ ↦ (halfK_energy e f).symm

/-- Actual normalized edge-energy estimate in the one-edge-per-pair convention. -/
theorem canonical_upper {n h : ℕ} (hn : 2 ≤ n) (hh : h < n) (A : Fin n → Fin n → Prop)
    [DecidableRel A] (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i)
    (f : SectorCfg n h → ℝ) :
    (∑ e ∈ (Finset.univ : Finset (Fin n×Fin n)).filter (fun e => e.1<e.2 ∧ A e.1 e.2),
      Wave.energy (edgeK e.1 e.2) f) ≤ 25*((n-h : ℕ):ℝ)^(4/3 : ℝ) :=
  (graph_energy_identity A hirr hsym f).le.trans (sector_upper hn hh A hirr hsym f)

end
end LewEnergy

#print axioms LewEnergy.graph_energy_identity
#print axioms LewEnergy.canonical_upper
