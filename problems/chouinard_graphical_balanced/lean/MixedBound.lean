module
public import problems.chouinard_graphical_balanced.lean.Descent
public import problems.chouinard_graphical_balanced.lean.OrbitBound
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- The orbit of an edge under the vertex automorphisms of a test graph. -/
noncomputable def edgeOrbit {n : ℕ} (T : Graph n) (e : Edge n) : Finset (Edge n) :=
  univ.filter (fun f => ∃ p : Equiv.Perm (Fin n), relabel p T=T ∧ edgePerm p e=f)

/-- Chee (2026), Lemmas 4.2, 4.3: for 72≤t≤n, three complete component
families (sizes 1,2,4), each ≥t/14 in number, give all missing edge orbits
of cardinality ≥t²/784. Integer inequality avoids rounding. -/
def PublishedTestGraph : Prop := ∀ n t, 72≤t → t≤n →
  ∃ T : Graph n, T.card=t ∧ ∀ e∉T, t*t≤784*(edgeOrbit T e).card

/-- This conclusion of Chee's orbit-union argument also works for mixed sizes,
using only that relabeling preserves the size of the particular block B. -/
theorem orbit_mixed {n t lam : ℕ} {D : Finset (Graph n)}
    (hD : NontrivialGraphicalDesign n t lam D) (T B : Graph n) (hT : T.card=t)
    (hB : B∈D) (hsub : T⊆B) (e : Edge n) (he : e∈B) (hne : e∉T) :
    (edgeOrbit T e).card ≤ lam * (B.card-t) := by
  let E := (D.filter (T⊆·)).filter (fun C => C.card=B.card)
  have hEc : E.card ≤ lam := (Finset.card_filter_le ..).trans_eq (hD.strength T hT)
  have hs : edgeOrbit T e ⊆ E.biUnion (· \ T) := by
    intro x hx
    obtain ⟨p,hp,hpe⟩ := (mem_filter.mp hx).2
    let C := relabel p B
    have hC : C∈D := (hD.invariant p B).mpr hB
    have hTC : T⊆C := by
      change T⊆relabel p B
      rw [←hp,relabel_eq_map,relabel_eq_map]
      exact map_subset_map.mpr hsub
    have hCsz : C.card=B.card := by simp [C,relabel_eq_map]
    refine mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨mem_filter.mpr ⟨hC,hTC⟩,hCsz⟩,mem_sdiff.mpr ⟨?_,?_⟩⟩
    · rw [←hpe]
      change edgePerm p e ∈ relabel p B
      rw [relabel_eq_map]
      exact mem_map.mpr ⟨e,he,rfl⟩
    · intro hxT
      rw [←hp,relabel_eq_map,←hpe] at hxT
      exact hne ((Finset.mem_map' (edgePerm p).toEmbedding).mp hxT)
  have hsum : ∑ C∈E, (C\T).card = E.card*(B.card-t) := by
    apply sum_const_nat
    intro C hC
    obtain ⟨hc,he⟩ := mem_filter.mp hC
    rw [card_sdiff_of_subset (mem_filter.mp hc).2,he,hT]
  exact (card_le_card hs).trans ((card_biUnion_le.trans_eq hsum).trans (Nat.mul_le_mul_right _ hEc))

end Chouinard
