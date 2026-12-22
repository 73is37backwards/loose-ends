module


public import problems.nathanson_product_intersections.lean.Problem8

@[expose] public section
namespace ProductIntersection
variable {α : Type}

def HasFiniteWindow (mul : α→α→α) (h : Nat) (z : α) : Prop :=
  ∃ U : List α, ∀ A : α→Prop,
    HasProduct mul h z A ↔ HasProduct mul h z (fun x => A x ∧ x∈U)

theorem finite_window_iff (mul : α→α→α) (h : Nat) (z : α) :
    FinSupp (MinSupp (Valid mul h z)) ↔ HasFiniteWindow mul h z := by
  constructor
  · intro hm
    obtain ⟨L,hL,hcover⟩ := (finite_basis_iff_minimal _).mpr hm
    refine ⟨L.flatten,?_⟩
    intro A
    constructor
    · rintro ⟨l,hl,hlp,hlA⟩
      obtain ⟨t,ht,htl⟩ := hcover l ⟨hl,hlp⟩
      have hv := hL t ht
      exact ⟨t,hv.1,hv.2,fun x hx =>
        ⟨hlA x (htl x hx),List.mem_flatten.mpr ⟨t,ht,hx⟩⟩⟩
    · rintro ⟨t,ht,htp,htA⟩
      exact ⟨t,ht,htp,fun x hx => (htA x hx).1⟩
  · rintro ⟨U,hU⟩
    refine ⟨Supports.words U h,?_⟩
    intro l hl
    have hh := (hU (fun x => x∈l)).mp ⟨l,hl.1.1,hl.1.2,fun _ hx => hx⟩
    obtain ⟨t,ht,htp,htl⟩ := hh
    have hlt : InSub l t := hl.2 t ⟨ht,htp⟩ (fun x hx => (htl x hx).1)
    have hlu : Supports.Sub l U := fun x hx => (htl x (hlt x hx)).2
    exact ⟨l,Supports.mem_words U l h hlu (Nat.le_of_eq hl.1.1),
      fun _ hx => hx,fun _ hx => hx⟩

theorem problem8_windows (mul : α→α→α) :
    Problem8 mul ↔ (∃ z, ¬PairFinite mul z) ∧
      ∀ h, 0<h → ∀ z, HasFiniteWindow mul h z := by
  rw [problem8_characterization]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun h hh z => (finite_window_iff mul h z).mp (h2 h hh z)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun h hh z => (finite_window_iff mul h z).mpr (h2 h hh z)⟩

end ProductIntersection
