module
public import problems.calbet_zero_link_turan.lean.SignedDaisyMain
public import problems.calbet_zero_link_turan.lean.BinaryBasisLift
@[expose] public section

namespace SignedDaisies
open Finset Filter
open scoped Topology Classical
noncomputable section

/-- Literal maximum density avoiding the common-root augmentation of the
hypergraph of all binary vector-space bases of rank s. -/
noncomputable def binaryExtremalDensity (s n r : ℕ) : ℝ :=
  ((univ : Finset (Finset (Fin n))).powerset.filter
    (fun E=> E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ BinaryBasisCopy s r E)).sup
      (fun E=>E.card) / (n.choose r:ℝ)

/-- The signed-determinant construction also excludes the rank-s binary
basis augmentation, because it contains an augmented rank-three basis
hypergraph on seven petals. -/
theorem finite_binary_basis_turan_lower (s n r : ℕ) (hs : 3≤s) (hr : s≤r) (hn : r≤n) :
    (5/18:ℝ)≤binaryExtremalDensity s n r := by
  obtain ⟨V,c,_,hfree,hd⟩:=signed_fano_dense_host n r (by omega)
  have hc : ¬ BinaryBasisCopy s r (SignedEdges r (orderedDet V) c) := by
    intro h
    exact hfree (binaryBasisCopy_implies_B3Copy hs h)
  have hp : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [binaryExtremalDensity,le_div_iff₀ hp]
  exact hd.trans (by
    exact_mod_cast
      (le_sup (s:=(univ : Finset (Finset (Fin n))).powerset.filter
        (fun E=> E ⊆ (univ : Finset (Fin n)).powersetCard r ∧ ¬ BinaryBasisCopy s r E))
        (f:=fun E=>E.card)
        (b:=SignedEdges r (orderedDet V) c)
        (by
          apply mem_filter.mpr
          refine ⟨by simp,?_,hc⟩
          exact filter_subset _ _)))

theorem binary_basis_augmentation_turan_lower (s r : ℕ) (hs : 3≤s) (hr : s≤r)
    (p : ℝ) (hp : Tendsto (fun n=>binaryExtremalDensity s n r) atTop (𝓝 p)) :
    (5/18:ℝ)≤p :=
  ge_of_tendsto hp ((eventually_ge_atTop r).mono
    (fun n hn=>finite_binary_basis_turan_lower s n r hs hr hn))

/-- Every binary basis hypergraph of rank s≥3 has strictly positive
limiting link Turán density. No finite-field count or Plücker hypothesis
remains; the limits identify exactly the standard Turán quantities. -/
theorem binary_basis_positive_link_turan (s : ℕ) (hs : 3≤s)
    (π : ℕ → ℝ) (p : ℝ)
    (hπ : ∀ r≥s, Tendsto (fun n=>binaryExtremalDensity s n r) atTop (𝓝 (π r)))
    (hp : Tendsto π atTop (𝓝 p)) : (5/18:ℝ)≤p := by
  apply ge_of_tendsto hp
  filter_upwards [eventually_ge_atTop s] with r hr
  exact binary_basis_augmentation_turan_lower s r hs hr (π r) (hπ r hr)

end
#print axioms finite_binary_basis_turan_lower
#print axioms binary_basis_positive_link_turan
end SignedDaisies
