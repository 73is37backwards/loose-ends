module
public import problems.lew_compound_laplacian.lean.FermionSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

/-- Every admissible particle number has a nonempty basis, including k=0 and k=n. -/
theorem sector_card_pos {n k : ℕ} (H : k ≤ n) : 0 < Fintype.card (SectorCfg n k) := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin n))) (n:=k) (by simpa using H)
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨fun i => decide (i∈s),?_⟩⟩
  simpa [weight] using hs

def particleMatrix {n k α} (T : Finset α) (u v : α → Fin n) : Matrix (SectorCfg n k) (SectorCfg n k) ℝ :=
  lewMatrix T u v

theorem lew_hermitian {n k α} (T : Finset α) (u v : α → Fin n) (H : ∀ a∈T, u a≠v a) :
    (particleMatrix (k:=k) T u v).IsHermitian := by
  ext x y
  change (starRingEnd ℝ) (lewMatrix T u v y x) = lewMatrix T u v x y
  simpa only [starRingEnd_apply,star_trivial] using lewMatrix_symm T u v H y x

/-- A witness for every sorted eigenvalue, without requiring the caller to supply an
eigenvector or a diagonalization premise. Index 0 is largest by eigenvalues₀_antitone. -/
theorem eigenvalues_realized {Ω} [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℝ) (H : A.IsHermitian)
    (i : Fin (Fintype.card Ω)) :
    ∃ f : Ω → ℝ, f ≠ 0 ∧ H.eigenvalues₀ i = Pinning.Wave.energy A f := by
  let e : Fin (Fintype.card Ω) ≃ Ω := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j := e i
  have he : H.eigenvalues j = H.eigenvalues₀ i := by
    change H.eigenvalues₀ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  let f : Ω → ℝ := ⇑(H.eigenvectorBasis j)
  have hn : f ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (H.eigenvectorBasis.orthonormal.ne_zero j)
  refine ⟨f,hn,?_⟩
  rw [← he]
  apply eigenvalue_eq_energy A _ f hn
  intro x
  exact congrFun (H.mulVec_eigenvectorBasis j) x

def largestLew {n k α} (T : Finset α) (u v : α → Fin n) (H : ∀ a∈T, u a≠v a) (hk : k≤n) : ℝ :=
  (lew_hermitian (k:=k) T u v H).eigenvalues₀ ⟨0,sector_card_pos hk⟩

theorem largest_dominates {n k α} (T : Finset α) (u v : α → Fin n) (H : ∀ a∈T, u a≠v a)
    (hk : k≤n) (j : Fin (Fintype.card (SectorCfg n k))) :
    (lew_hermitian (k:=k) T u v H).eigenvalues₀ j ≤ largestLew T u v H hk :=
  (lew_hermitian (k:=k) T u v H).eigenvalues₀_antitone (Nat.zero_le j.val)

/-- One actual h-hole wave realizes the largest original M_k excess, including all
endpoint sectors where a fictitious missing eigenvalue might otherwise slip in. -/
theorem largest_hole_witness {n k α} (T : Finset α) (u v : α → Fin n)
    (H : ∀ a∈T, u a≠v a) (hk : k≤n) :
    ∃ f : SectorCfg n (n-k) → ℝ, (Pinning.Wave.wgt f).mass ≠ 0 ∧
      largestLew T u v H hk - T.card = ∑ a∈T, Pinning.Wave.energy (edgeK (u a) (v a)) f := by
  obtain ⟨g,hg,he⟩ := eigenvalues_realized (particleMatrix (k:=k) T u v) (lew_hermitian T u v H)
    ⟨0,sector_card_pos hk⟩
  refine ⟨holeSector g,?_,?_⟩
  · rw [mass_holeSector]; exact wave_mass_ne_zero _ hg
  · unfold largestLew
    rw [he]
    exact rayleigh_particle_hole T u v H g (wave_mass_ne_zero _ hg)

theorem low_order_edges_empty {n α} (hn : n≤1) (T : Finset α) (u v : α → Fin n)
    (H : ∀ a∈T, u a≠v a) : T=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha; apply H a ha
  have hu := (u a).isLt; have hv := (v a).isLt
  apply Fin.ext; omega

theorem low_order_excess {n k α} (hn : n≤1) (T : Finset α) (u v : α → Fin n)
    (H : ∀ a∈T, u a≠v a) (hk : k≤n) : largestLew T u v H hk - T.card = 0 := by
  obtain ⟨f,_,he⟩ := largest_hole_witness T u v H hk
  rw [he,low_order_edges_empty hn T u v H]
  simp

end
end Lew.Fermion
