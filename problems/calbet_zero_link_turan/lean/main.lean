module
public import problems.calbet_zero_link_turan.lean.SignedDaisyMain
public import problems.calbet_zero_link_turan.lean.TuranLimits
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

/-- Ordinary and link Turán densities of the actual finite extremal families. -/
noncomputable def binaryTuranDensity (s r : ℕ) : ℝ :=
  turanLimit (binaryForbidden s) r

noncomputable def binaryLinkTuranDensity (s : ℕ) : ℝ :=
  linkTuranLimit (binaryForbidden s) s

noncomputable def fanoTuranDensity (r : ℕ) : ℝ :=
  turanLimit fanoForbidden r

noncomputable def fanoLinkTuranDensity : ℝ :=
  linkTuranLimit fanoForbidden 3

theorem binary_augmentation_turan_converges (s r : ℕ) :
    Tendsto (fun n => binaryExtremalDensity s n r) atTop (𝓝 (binaryTuranDensity s r)) := by
  exact turanFinite_tendsto (binary_deletionClosed s) r

theorem binary_link_turan_converges (s : ℕ) :
    Tendsto (binaryTuranDensity s) atTop (𝓝 (binaryLinkTuranDensity s)) :=
  turanLimit_tendsto (binary_linkClosed s) s

theorem fano_augmentation_turan_converges (r : ℕ) :
    Tendsto (fun n => extremalDensity n r) atTop (𝓝 (fanoTuranDensity r)) := by
  exact turanFinite_tendsto fano_deletionClosed r

theorem fano_link_turan_converges :
    Tendsto fanoTuranDensity atTop (𝓝 fanoLinkTuranDensity) :=
  turanLimit_tendsto fano_linkClosed 3

/-- All defining limits exist and the binary-basis link density is at least
5/18. The general classification is not asserted. -/
theorem binary_basis_positive_link_turan_unconditional (s : ℕ) (hs : 3≤s) :
    (∀ r≥s, Tendsto (fun n => binaryExtremalDensity s n r) atTop (𝓝 (binaryTuranDensity s r))) ∧
    Tendsto (binaryTuranDensity s) atTop (𝓝 (binaryLinkTuranDensity s)) ∧
    (5/18:ℝ) ≤ binaryLinkTuranDensity s := by
  refine ⟨fun r _ => binary_augmentation_turan_converges s r, binary_link_turan_converges s, ?_⟩
  exact binary_basis_positive_link_turan s hs (binaryTuranDensity s) (binaryLinkTuranDensity s)
    (fun r _ => binary_augmentation_turan_converges s r) (binary_link_turan_converges s)

/-- All defining limits exist for the augmented Fano complement as well. -/
theorem fano_positive_link_turan_unconditional :
    (∀ r≥3, Tendsto (fun n => extremalDensity n r) atTop (𝓝 (fanoTuranDensity r))) ∧
    Tendsto fanoTuranDensity atTop (𝓝 fanoLinkTuranDensity) ∧
    (5/18:ℝ) ≤ fanoLinkTuranDensity := by
  refine ⟨fun r _ => fano_augmentation_turan_converges r, fano_link_turan_converges, ?_⟩
  exact fano_positive_link_turan fanoTuranDensity fanoLinkTuranDensity
    (fun r _ => fano_augmentation_turan_converges r) fano_link_turan_converges

end
#print axioms finite_binary_basis_turan_lower
#print axioms binary_basis_positive_link_turan
#print axioms binary_basis_positive_link_turan_unconditional
#print axioms fano_positive_link_turan_unconditional
end SignedDaisies
