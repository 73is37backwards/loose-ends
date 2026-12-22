module


public import problems.nathanson_product_intersections.lean.Window

@[expose] public section
namespace ProductIntersection
variable {α : Type}

def Conservative (mul : α→α→α) : Prop := ∀ a b, mul a b=a ∨ mul a b=b

theorem prod_mem_of_conservative (mul : α→α→α) (hc : Conservative mul)
    (l : List α) (x : α) (hp : prod mul l=some x) : x∈l := by
  induction l generalizing x with
  | nil => simp [prod] at hp
  | cons a t ih =>
    cases t with
    | nil =>
      simp [prod] at hp
      simp [hp]
    | cons b tl =>
      cases he : prod mul (b::tl) with
      | none => simp [prod,he] at hp
      | some v =>
        have hh : mul a v=x := by simpa [prod,he] using hp
        rcases hc a v with ha|hv
        · rw [ha] at hh
          simp [←hh]
        · rw [hv] at hh
          exact List.mem_cons.mpr (Or.inr (hh ▸ ih v he))

theorem prod_replicate_of_idem (mul : α→α→α) (x : α) (hi : mul x x=x) (h : Nat)
    (hh : 0<h) : prod mul (List.replicate h x)=some x := by
  induction h with
  | zero => omega
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      have he := ih (by omega)
      change prod mul (x::x::List.replicate h x)=some x
      simp only [prod, ← List.replicate_succ] at *
      rw [he]
      simp [hi]

theorem conservative_comm (mul : α→α→α) (hc : Conservative mul)
    (h : Nat) (hh : 0<h) : CommAt mul h := by
  intro A _ _ z hz
  have he (n : Nat) : A n z := by
    obtain ⟨l,hl,hlp,hlA⟩ := hz n
    exact hlA z (prod_mem_of_conservative mul hc l z hlp)
  have hi : mul z z=z := (hc z z).elim id id
  refine ⟨List.replicate h z,by simp,prod_replicate_of_idem mul z hi h hh,?_⟩
  intro x hx n
  have hxz : x=z := (List.mem_replicate.mp hx).2
  exact hxz ▸ he n

theorem list_bound (L : List (Nat×Nat)) :
    ∃ B, ∀ p∈L, p.1<B ∧ p.2<B := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons p L ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max B (max p.1 p.2+1),?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have h1 := Nat.le_max_left q.1 q.2
      have h2 := Nat.le_max_right q.1 q.2
      have h3 := Nat.le_max_right B (max q.1 q.2+1)
      omega
    · have hh := hB q hq
      have h1 := Nat.le_max_left B (max p.1 p.2+1)
      omega

theorem example_min : Problem8 (fun (a b : Nat) => min a b) := by
  have hf : ¬PairFinite (fun (a b : Nat) => min a b) 0 := by
    rintro ⟨L,hL⟩
    obtain ⟨B,hB⟩ := list_bound L
    have hh := hB (0,B) (hL 0 B (by simp))
    exact Nat.lt_irrefl _ hh.2
  refine ⟨(eventual_infinite_iff_pair _).mpr ⟨0,hf⟩,?_⟩
  intro h hh
  apply conservative_comm _ (fun a b => ?_) h hh
  by_cases hab : a≤b
  · exact Or.inl (Nat.min_eq_left hab)
  · exact Or.inr (Nat.min_eq_right (by omega))

theorem example_left_zero : Problem8 (fun (a _ : Nat) => a) := by
  have hf : ¬PairFinite (fun (a _ : Nat) => a) 0 := by
    rintro ⟨L,hL⟩
    obtain ⟨B,hB⟩ := list_bound L
    have hh := hB (0,B) (hL 0 B rfl)
    exact Nat.lt_irrefl _ hh.2
  exact ⟨(eventual_infinite_iff_pair _).mpr ⟨0,hf⟩,
    fun h hh => conservative_comm _ (fun a b => Or.inl rfl) h hh⟩

theorem example_right_zero : Problem8 (fun (_ b : Nat) => b) := by
  have hf : ¬PairFinite (fun (_ b : Nat) => b) 0 := by
    rintro ⟨L,hL⟩
    obtain ⟨B,hB⟩ := list_bound L
    have hh := hB (B,0) (hL B 0 rfl)
    exact Nat.lt_irrefl _ hh.1
  exact ⟨(eventual_infinite_iff_pair _).mpr ⟨0,hf⟩,
    fun h hh => conservative_comm _ (fun a b => Or.inr rfl) h hh⟩

end ProductIntersection
