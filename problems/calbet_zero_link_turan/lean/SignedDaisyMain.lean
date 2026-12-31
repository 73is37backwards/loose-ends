module
public import problems.calbet_zero_link_turan.lean.RankCount
public import problems.calbet_zero_link_turan.lean.FanoObstruction
@[expose] public section

namespace SignedDaisies
open Finset Filter
open scoped Topology
noncomputable section

/-- For every host size and augmentation rank at least three, an actual
ordered determinant hypergraph with no augmented binary rank-three basis
hypergraph has at least 5/18 of the possible edges. -/
theorem signed_fano_dense_host (n r : ℕ) (hr : 3≤r) :
    ∃ (V : Fin n → Fin r → ZMod 3) (c : ZMod 3),
      c≠0 ∧ ¬ B3Copy r (SignedEdges r (orderedDet V) c) ∧
      (5/18:ℝ)*n.choose r ≤ (SignedEdges r (orderedDet V) c).card := by
  obtain ⟨V,c,hc,hd⟩:=signed_minor_dense full_rank_count n r (by omega)
  exact ⟨V,c,hc,fano_signed_obstruction _ (orderedDet_plucker V) c hc,hd⟩

theorem finite_fano_turan_lower (n r : ℕ) (hr : 3≤r) (hn : r≤n) :
    (5/18:ℝ)≤extremalDensity n r := by
  obtain ⟨V,c,_,hfree,hd⟩:=signed_fano_dense_host n r hr
  exact extremalDensity_lower hn (orderedDet V) c hfree hd

/-- Uniform positive lower bound for the Turán density of every
augmentation of the binary rank-three basis hypergraph. The actual
finite max density is in extremalDensity; hlim merely identifies its
ordinary Turán limit. -/
theorem fano_augmentation_turan_lower (r : ℕ) (hr : 3≤r) (p : ℝ)
    (hlim : Tendsto (fun n=>extremalDensity n r) atTop (𝓝 p)) :
    (5/18:ℝ)≤p :=
  limit_density_lower r p (fun n hn=>finite_fano_turan_lower n r hr hn) hlim

/-- Positive limiting link Turán density, with no counting, determinant
or forbidden-configuration premise. The convergence hypotheses are
exactly the definitions of the ordinary and augmentation Turán limits. -/
theorem fano_positive_link_turan (π : ℕ → ℝ) (p : ℝ)
    (hπ : ∀ r≥3, Tendsto (fun n=>extremalDensity n r) atTop (𝓝 (π r)))
    (hp : Tendsto π atTop (𝓝 p)) :
    (5/18:ℝ)≤p := by
  apply ge_of_tendsto hp
  filter_upwards [eventually_ge_atTop (3:ℕ)] with r hr
  exact fano_augmentation_turan_lower r hr (π r) (hπ r hr)

end
#print axioms signed_fano_dense_host
#print axioms finite_fano_turan_lower
#print axioms fano_positive_link_turan
end SignedDaisies
