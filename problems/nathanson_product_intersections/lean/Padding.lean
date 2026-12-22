module


public import problems.nathanson_product_intersections.lean.Minimal

@[expose] public section
namespace ProductIntersection
variable {α : Type}
theorem infinite_pad (mul : α→α→α) (h : Nat) (z s : α)
    (hi : ¬TupleFinite mul h z) : ¬TupleFinite mul (h+1) (mul s z) := by
  rintro ⟨L,hL⟩
  apply hi
  refine ⟨L.map List.tail,?_⟩
  intro l hl hp
  apply List.mem_map.mpr
  have he : prod mul (s::l)=some (mul s z) := by
    cases l with
    | nil => simp [prod] at hp
    | cons a t => simp [prod,hp]
  exact ⟨s::l,hL (s::l) (by simp [hl]) he,rfl⟩

theorem eventual_infinite_iff_pair (mul : α→α→α) :
    (∃ h0, ∀ h, h0≤h → ∃ z, ¬TupleFinite mul h z) ↔
      ∃ z, ¬PairFinite mul z := by
  constructor
  · rintro ⟨h0,h⟩
    obtain ⟨z,hz⟩ := h h0 (by omega)
    exact infinite_pairs_of_infinite_tuples mul h0 z hz
  · rintro ⟨z,hz⟩
    have hi : ¬TupleFinite mul 2 z := by
      rintro ⟨L,hL⟩
      apply hz
      let f : List α→List (α×α) := fun l =>
        match l with
        | [a,b] => [(a,b)]
        | _ => []
      refine ⟨L.flatMap f,?_⟩
      intro a b hab
      exact List.mem_flatMap.mpr ⟨[a,b],hL [a,b] rfl (by simp [prod,hab]),by simp [f]⟩
    refine ⟨2,?_⟩
    intro h hh
    induction h with
    | zero => omega
    | succ h ih =>
      by_cases he : h=1
      · subst h
        exact ⟨z,hi⟩
      · obtain ⟨w,hw⟩ := ih (by omega)
        exact ⟨mul z w,infinite_pad mul h w z hw⟩
end ProductIntersection
