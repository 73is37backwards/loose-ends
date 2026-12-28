module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

namespace LSZTightCycles.ShortCycle

universe u v
variable {I : Type u} {C : Type v}

def Reach (T : Finset (I → C)) : List I → (I → C) → (I → C) → Prop :=
  List.rec (motive := fun _ => (I → C) → (I → C) → Prop)
    (fun x y => x = y)
    (fun i _ rec x y => ∃ z ∈ T, x i = z i ∧ rec z y)

theorem reach_refl {T : Finset (I → C)} {x : I → C} (hx : x ∈ T) (l : List I) :
    Reach T l x x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ⟨x, hx, rfl, ih⟩

theorem reach_single {T : Finset (I → C)} {i : I} {x y : I → C}
    (hy : y ∈ T) (h : x i = y i) : Reach T [i] x y := ⟨y, hy, h, rfl⟩

theorem reach_append {T : Finset (I → C)} {l r : List I} {x y : I → C} :
    Reach T (l ++ r) x y ↔ ∃ z, Reach T l x z ∧ Reach T r z y := by
  induction l generalizing x with
  | nil => simp [Reach]
  | cons i l ih =>
    simp only [List.cons_append, Reach]
    constructor
    · rintro ⟨z, hz, hxz, h⟩
      obtain ⟨v, h₁, h₂⟩ := ih.mp h
      exact ⟨v, ⟨z, hz, hxz, h₁⟩, h₂⟩
    · rintro ⟨v, ⟨z, hz, hxz, h₁⟩, h₂⟩
      exact ⟨z, hz, hxz, ih.mpr ⟨v, h₁, h₂⟩⟩

theorem reach_join {T : Finset (I → C)} {l r : List I} {x y z : I → C}
    (h₁ : Reach T l x y) (h₂ : Reach T r y z) : Reach T (l ++ r) x z :=
  reach_append.mpr ⟨y, h₁, h₂⟩

theorem reach_endpoint_mem {T : Finset (I → C)} {l : List I} {x y : I → C}
    (hx : x ∈ T) (h : Reach T l x y) : y ∈ T := by
  induction l generalizing x with
  | nil => have he : x = y := h; simpa [← he] using hx
  | cons i l ih =>
    obtain ⟨z, hz, _, h₁⟩ := h
    exact ih hz h₁

theorem reach_reverse {T : Finset (I → C)} {l : List I} {x y : I → C}
    (hx : x ∈ T) (h : Reach T l x y) : Reach T l.reverse y x := by
  induction l generalizing x with
  | nil => exact Eq.symm h
  | cons i l ih =>
    obtain ⟨z, hz, hi, h₁⟩ := h
    rw [List.reverse_cons]
    exact reach_join (ih hz h₁) (reach_single hx hi.symm)

theorem reach_two_switch {T : Finset (I → C)} {l r : List I} {i j : I}
    {x z y : I → C} (hx : x ∈ T) (hz : z ∈ T) (hy : y ∈ T)
    (hi : x i = z i) (hj : z j = y j) (hmem : j ∈ r) :
    Reach T (l ++ i :: r) x y := by
  have hlast : Reach T r z y := by
    induction r with
    | nil => simp at hmem
    | cons a r ih =>
      rcases List.mem_cons.mp hmem with he | hm
      · subst a
        exact ⟨y, hy, hj, reach_refl hy r⟩
      · exact ⟨z, hz, rfl, ih hm⟩
  exact reach_join (reach_refl hx l) ⟨z, hz, hi, hlast⟩

theorem reach_middle {T : Finset (I → C)} {w a b : List I} {x y z : I → C}
    (hw : w = a ++ b) (hy : y ∈ T) (ha : Reach T a x z)
    (hb : Reach T b.reverse y z) : Reach T w x y := by
  rw [hw]
  exact reach_join ha (by simpa using reach_reverse hy hb)

end LSZTightCycles.ShortCycle
