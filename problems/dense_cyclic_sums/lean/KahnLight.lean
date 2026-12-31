module

public import problems.dense_cyclic_sums.lean.LightReweight

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

/-- Kahn's general weighted approximate-matching theorem in the simple
tripartite 3-uniform case (Kahn 1996; Keevash Theorem 5.17; precisely the
form quoted by Lu–Wang–Zhang, arXiv:2612.44549v1, Theorem 2.7).
Pairs within one class have degree zero; the three displayed cross-class
sums are the remaining weighted codegrees. All absent edges have weight zero.
No cyclic sum or density hypothesis appears in this imported theorem. -/
def GenericKahn : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ:ℝ, 0<δ ∧
    ∀ {G C : Type} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
      (H : Finset (Edge G C)) (w : Edge G C → ℝ),
      IsFractionalMatching H w →
      (∀ x y, ∑ z, w (x,y,z)<δ) →
      (∀ x z, ∑ y, w (x,y,z)<δ) →
      (∀ y z, ∑ x, w (x,y,z)<δ) →
      ∃ M, M⊆H ∧ IsMatching M ∧ totalWeight H w-ε*((Fintype.card C:ℝ)+2*Fintype.card G)≤M.card

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
  [AddCommGroup G]

omit [Fintype C] [DecidableEq C] in
lemma xy_codegree (I : DenseInstance G C) {v : Edge G C → ℝ}
    (hoff : ∀ e ∉ I.edges, v e=0) (x : C) (y : G) :
    ∑ z, v (x,y,z) = v (x,y,I.label x+y) := by
  calc
    _ = ∑ z : G, if z=I.label x+y then v (x,y,z) else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hz : z=I.label x+y
      · simp [hz]
      · simp [hz, hoff (x,y,z) (fun he => hz ((I.mem_edges _).mp he).2.2.2.symm)]
    _ = _ := by simp

omit [Fintype C] [DecidableEq C] in
lemma xz_codegree (I : DenseInstance G C) {v : Edge G C → ℝ}
    (hoff : ∀ e ∉ I.edges, v e=0) (x : C) (z : G) :
    ∑ y, v (x,y,z) = v (x,z-I.label x,z) := by
  calc
    _ = ∑ y : G, if y=z-I.label x then v (x,y,z) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases hy : y=z-I.label x
      · simp [hy]
      · simp [hy, hoff (x,y,z) (fun he => hy (eq_sub_iff_add_eq.mpr
            (by simpa only [add_comm y] using ((I.mem_edges _).mp he).2.2.2)))]
    _ = _ := by simp

/-- Specialize the generic theorem to one positive-support light sample, after
clipping. The chosen edges have positive original reweighted weight, ensuring
that they use only light copies and locations free of the heavy matching. -/
theorem round_one_light (I : DenseInstance G C) {w : Edge G C → ℝ} {p : G → G → ℝ}
    {cls : G → G} {η b d : ℝ} {B : ℕ} (D : LightData I w p cls η b d B)
    (ω : ClusterOutcome G) (ε δ : ℝ)
    (hK : ∀ H : Finset (Edge G C), ∀ v : Edge G C → ℝ,
      IsFractionalMatching H v →
      (∀ x y, ∑ z, v (x,y,z)<δ) → (∀ x z, ∑ y, v (x,y,z)<δ) →
      (∀ y z, ∑ x, v (x,y,z)<δ) →
      ∃ M, M⊆H ∧ IsMatching M ∧ totalWeight H v-ε*((Fintype.card C:ℝ)+2*Fintype.card G)≤M.card)
    (hb : b/η^2<δ) (hd : d/η^2<δ) :
    ∃ M, M⊆I.edges ∧ IsMatching M ∧
      (∀ e∈M, 0 < w e ∧ freeY p cls ω e.2.1=1 ∧ freeZ p cls ω e.2.2=1) ∧
      mass (reweight w p cls ω) - (∑ v : RoundingVertex G C, max (load (reweight w p cls ω) v-1) 0) -
      ε*((Fintype.card C:ℝ)+2*Fintype.card G) ≤ M.card := by
  classical
  let H := I.edges.filter (fun e => 0<reweight w p cls ω e)
  have hnon := D.reweight_nonneg ω
  have hoff : ∀ e ∉ H, reweight w p cls ω e=0 := by
    intro e he
    by_cases h : e∈I.edges
    · exact le_antisymm (le_of_not_gt (fun hp => he (mem_filter.mpr ⟨h,hp⟩))) (hnon e)
    · exact D.reweight_zero_off ω e h
  obtain ⟨v,hv,hvle,hvm⟩ := clip_rounding_weights H (reweight w p cls ω) hnon hoff
  have hvoff : ∀ e ∉ I.edges, v e=0 := fun e he => hv.zero_off _ (fun h => he (mem_filter.mp h).1)
  obtain ⟨M,hM,hm,hsize⟩ := hK H v hv
    (fun x y => by rw [xy_codegree I hvoff]; exact (hvle _).trans_lt ((D.reweight_edge_bound ω _).trans_lt hb))
    (fun x z => by rw [xz_codegree I hvoff]; exact (hvle _).trans_lt ((D.reweight_edge_bound ω _).trans_lt hb))
    (fun y z => by
      change pairMass v y z < δ
      exact (pairMass_mono hvle y z).trans_lt ((D.reweight_pair_bound ω y z).trans_lt hd))
  refine ⟨M,hM.trans (filter_subset _ _),hm,?_,?_⟩
  · intro e he
    have hp : 0<reweight w p cls ω e := (mem_filter.mp (hM he)).2
    refine ⟨?_,?_,?_⟩
    · by_contra! h
      have hh := le_antisymm h (D.nonneg e)
      simp [reweight, hh] at hp
    · rcases freeY_cases p cls ω e.2.1 with h|h
      · simp [reweight,h] at hp
      · exact h
    · rcases freeZ_cases p cls ω D.heavy_internal e.2.2 with h|h
      · simp [reweight,h] at hp
      · exact h
  · rw [← mass_eq_totalWeight hv.zero_off] at hsize
    linarith

end DenseCyclicSums
