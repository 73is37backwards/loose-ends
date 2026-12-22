module

public import problems.nathanson_rminimal_bases.lean.Groups

@[expose] public section

namespace NathansonRMinimal
noncomputable section
open Finset
open scoped BigOperators
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
abbrev WitnessFree (α β : Type*) (k : ℕ) := (α × Fin (k-1)) ⊕ (β × Fin (k-1))
def witnessOwner (k : ℕ) : WitnessFree α β k → Option α
  | Sum.inl t => some t.1
  | Sum.inr _ => none
omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem witnessOwner_surj (k : ℕ) (hk : 2≤k) :
    ∀ a:α, ∃ f : WitnessFree α β k, witnessOwner k f=some a := by
  intro a
  exact ⟨Sum.inl (a,⟨0,by omega⟩),rfl⟩
theorem witness_dependentTags_eq (k : ℕ) (a : α) :
    dependentTags (witnessOwner (β:=β) k) a =
       (Finset.univ : Finset (Fin (k-1))).image (fun i => Sum.inl (a,i)) := by
  classical
  ext f
  cases f with
  | inl t =>
    rcases t with ⟨a',i⟩
    simp [dependentTags,witnessOwner,Prod.ext_iff,eq_comm]
  | inr t =>
    simp [dependentTags,witnessOwner]
    intro H
    have H' := (Finset.mem_filter.mp H).2
    change (none : Option α)=some a at H'
    cases H'
theorem witness_dependentTags_card (k : ℕ) (a : α) :
    (dependentTags (witnessOwner (β:=β) k) a).card=k-1 := by
  rw [witness_dependentTags_eq,Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using Sum.inl_injective h
theorem witness_group_card (k : ℕ) (hk : 1≤k) (a : α) :
    (groupLabels (witnessOwner (β:=β) k) a).card=k := by
  rw [groupLabels_card,witness_dependentTags_card]; omega
def witnessIndependent (k : ℕ) (b : β) : Finset (WitnessFree α β k) :=
  Finset.univ.image (fun i : Fin (k-1) => Sum.inr (b,i))
omit [Fintype α] [Fintype β] in
theorem witnessIndependent_card (k : ℕ) (b : β) :
    (witnessIndependent (α:=α) k b).card=k-1 := by
  rw [witnessIndependent,Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa using Sum.inr_injective h
def witnessBLabels (k : ℕ) (b : β) : Finset (TagLabel α (WitnessFree α β k)) :=
  (witnessIndependent k b).image Sum.inr
omit [Fintype α] [Fintype β] in
theorem witnessBLabels_card (k : ℕ) (b : β) :
    (witnessBLabels (α:=α) k b).card=k-1 := by
  rw [witnessBLabels,Finset.card_image_of_injective _ Sum.inr_injective,witnessIndependent_card]
theorem witnessCLabels_disjoint (k : ℕ) {a a' : α} (ha : a≠a') :
    Disjoint (groupLabels (witnessOwner (β:=β) k) a)
      (groupLabels (witnessOwner (β:=β) k) a') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  cases x with
  | inl c =>
    simp [groupLabels] at hx hy
    exact ha (hx.symm.trans hy)
  | inr f =>
    simp [groupLabels,dependentTags] at hx hy
    exact ha (Option.some.inj (hx.symm.trans hy))
omit [Fintype α] [Fintype β] in
theorem witnessBLabels_disjoint (k : ℕ) {b b' : β} (hb : b≠b') :
    Disjoint (witnessBLabels (α:=α) k b) (witnessBLabels (α:=α) k b') := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  simp [witnessBLabels,witnessIndependent] at hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact hb (by have H := Sum.inr_injective (Sum.inr_injective (hi.trans hj.symm)); exact congrArg Prod.fst H)
theorem witnessCBLabels_disjoint (k : ℕ) (a : α) (b : β) :
    Disjoint (groupLabels (witnessOwner (β:=β) k) a) (witnessBLabels (α:=α) k b) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  simp [witnessBLabels,witnessIndependent] at hy
  obtain ⟨i, rfl⟩ := hy
  simp [groupLabels,dependentTags,witnessOwner] at hx
  have H := (Finset.mem_filter.mp hx).2
  change (none : Option α)=some a at H
  cases H


omit [Fintype α] [Fintype β] in
theorem witnessIndependent_none (k : ℕ) (b : β) (f : WitnessFree α β k)
    (hf : f∈witnessIndependent k b) : witnessOwner k f=none := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
  rfl
omit [Fintype α] [Fintype β] in
theorem witnessIndependent_disjoint (k : ℕ) {b b' : β} (hb : b≠b') :
    Disjoint (witnessIndependent (α:=α) k b) (witnessIndependent (α:=α) k b') := by
  rw [Finset.disjoint_left]
  intro f hf hf'
  obtain ⟨i,hi,hie⟩ := Finset.mem_image.mp hf
  obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp hf'
  exact hb (congrArg Prod.fst (Sum.inr_injective (hie.trans hje.symm)))

end
end NathansonRMinimal

