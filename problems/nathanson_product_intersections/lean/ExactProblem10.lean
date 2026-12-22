module


public import problems.nathanson_product_intersections.lean.Examples

@[expose] public section
namespace ProductIntersection
variable {α : Type}

theorem fresh_element_of_infinite_pairs (mul : α→α→α) (z : α)
    (hi : ¬PairFinite mul z) (L : List α) : ∃ a, a∉L := by
  classical
  apply Classical.byContradiction
  intro hn
  have hall (a : α) : a∈L := by
    apply Classical.byContradiction
    intro ha
    exact hn ⟨a,ha⟩
  apply hi
  refine ⟨L.flatMap (fun a => L.map (fun b => (a,b))),?_⟩
  intro a b hab
  exact List.mem_flatMap.mpr ⟨a,hall a,List.mem_map.mpr ⟨b,hall b,rfl⟩⟩

noncomputable def pastElements (fresh : ∀ L : List α, ∃ a, a∉L) : Nat → List α
  | 0 => []
  | n+1 => let L := pastElements fresh n
           Classical.choose (fresh L)::L

noncomputable def nextElement (fresh : ∀ L : List α, ∃ a, a∉L) (n : Nat) : α :=
  Classical.choose (fresh (pastElements fresh n))

theorem next_old (fresh : ∀ L : List α, ∃ a, a∉L) (i j : Nat) (hij : i<j) :
    nextElement fresh i ∈ pastElements fresh j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change nextElement fresh i ∈ nextElement fresh j :: pastElements fresh j
    apply List.mem_cons.mpr
    by_cases he : i=j
    · subst i
      exact Or.inl rfl
    · exact Or.inr (ih (by omega))

theorem next_injective (fresh : ∀ L : List α, ∃ a, a∉L) (i j : Nat) (hij : i<j) :
    nextElement fresh i ≠ nextElement fresh j := by
  intro he
  have hh := next_old fresh i j hij
  rw [he] at hh
  exact (Classical.choose_spec (fresh (pastElements fresh j))) hh

theorem nonempty_chain (mul : α→α→α) (z : α) (hi : ¬PairFinite mul z) :
    ∃ A : Nat→α→Prop, Descending A ∧ AsymStrict A := by
  classical
  let fresh := fresh_element_of_infinite_pairs mul z hi
  let A (n : Nat) (a : α) : Prop := ∃ j, n≤j ∧ a=nextElement fresh j
  refine ⟨A,?_,?_⟩
  · rintro m n hmn x ⟨j,hj,hx⟩
    exact ⟨j,by omega,hx⟩
  · intro n
    refine ⟨n+1,by omega,nextElement fresh n,⟨n,by omega,rfl⟩,?_⟩
    rintro ⟨j,hj,hx⟩
    exact next_injective fresh n j (by omega) hx

def ExactProblem10 (mul : α→α→α) : Prop :=
  Problem8 mul ∧ ∃ A : Nat→α→Prop, Descending A ∧ AsymStrict A

theorem exact_problem10_windows (mul : α→α→α) :
    ExactProblem10 mul ↔ (∃ z, ¬PairFinite mul z) ∧
      ∀ h, 0<h → ∀ z, HasFiniteWindow mul h z := by
  constructor
  · exact fun hp => (problem8_windows mul).mp hp.1
  · intro hp
    obtain ⟨z,hz⟩ := hp.1
    exact ⟨(problem8_windows mul).mpr hp,nonempty_chain mul z hz⟩

theorem exact_problem10_no_cancellation (mul : α→α→α)
    (hl : LeftCancel mul) (hr : RightCancel mul) : ¬ExactProblem10 mul :=
  fun hp => no_cancellative_problem8 mul hl hr hp.1
theorem exact_example_min : ExactProblem10 (fun (a b : Nat) => min a b) :=
  (exact_problem10_windows _).mpr ((problem8_windows _).mp example_min)

theorem exact_example_left_zero : ExactProblem10 (fun (a _ : Nat) => a) :=
  (exact_problem10_windows _).mpr ((problem8_windows _).mp example_left_zero)

theorem exact_example_right_zero : ExactProblem10 (fun (_ b : Nat) => b) :=
  (exact_problem10_windows _).mpr ((problem8_windows _).mp example_right_zero)

end ProductIntersection
