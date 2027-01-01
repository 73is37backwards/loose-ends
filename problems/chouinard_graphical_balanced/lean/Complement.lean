module
public import problems.chouinard_graphical_balanced.lean.Counting
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
namespace Chouinard
open Finset

theorem complement_count {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) [DecidablePred P] (T : Finset α)
    (hR : Tᶜ.card = 9)
    (heq : ((Tᶜ.powersetCard 7).filter P).card = ((Tᶜ.powersetCard 8).filter P).card) :
    ((univ : Finset (Finset α)).filter (fun B => T ⊆ B ∧
      ((Bᶜ.card = 7 ∧ P Bᶜ) ∨ (Bᶜ.card = 8 ∧ ¬ P Bᶜ)))).card = 9 := by
  let S := (Tᶜ.powersetCard 7).filter P
  let U := (Tᶜ.powersetCard 8).filter (fun x => ¬ P x)
  let complEmb : Finset α ↪ Finset α := ⟨(·ᶜ),fun x y h => by simpa using congrArg (·ᶜ) h⟩
  have disj : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx7 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1).2
    have hx8 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hy).1).2
    omega
  have hre : ((univ : Finset (Finset α)).filter (fun B => T ⊆ B ∧
      ((Bᶜ.card = 7 ∧ P Bᶜ) ∨ (Bᶜ.card = 8 ∧ ¬ P Bᶜ)))) = (S ∪ U).map complEmb := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_union, S, U, mem_powersetCard]
    constructor
    · rintro ⟨hsub,h⟩
      have hc : Bᶜ ⊆ Tᶜ := Finset.compl_subset_compl.mpr hsub
      refine ⟨Bᶜ,?_,by change Bᶜᶜ = B; simp⟩
      rcases h with ⟨h7,hp⟩|⟨h8,hnp⟩
      · exact Or.inl ⟨⟨hc,h7⟩,hp⟩
      · exact Or.inr ⟨⟨hc,h8⟩,hnp⟩
    · rintro ⟨x,hx,rfl⟩
      change T ⊆ xᶜ ∧ ((xᶜᶜ.card = 7 ∧ P xᶜᶜ) ∨ (xᶜᶜ.card = 8 ∧ ¬P xᶜᶜ))
      simp only [compl_compl]
      rcases hx with ⟨⟨hx,h7⟩,hp⟩ | ⟨⟨hx,h8⟩,hnp⟩
      · exact ⟨Finset.subset_compl_comm.mp hx,Or.inl ⟨h7,hp⟩⟩
      · exact ⟨Finset.subset_compl_comm.mp hx,Or.inr ⟨h8,hnp⟩⟩
  rw [hre, Finset.card_map, Finset.card_union_of_disjoint disj]
  have hh := Finset.card_filter_add_card_filter_not (s:=Tᶜ.powersetCard 8) P
  rw [Finset.card_powersetCard,hR] at hh
  change S.card = ((Tᶜ.powersetCard 8).filter P).card at heq
  change ((Tᶜ.powersetCard 8).filter P).card + U.card = Nat.choose 9 8 at hh
  rw [heq,hh]
  decide
end Chouinard
