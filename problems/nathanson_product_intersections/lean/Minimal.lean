module


public import problems.nathanson_product_intersections.lean.ProdIntersection

@[expose] public section
namespace ProductIntersection
variable {α : Type}

def InSub (l t : List α) : Prop := ∀ x∈l, x∈t
def SameSupport (l t : List α) : Prop := InSub l t ∧ InSub t l
def MinSupp (F : List α→Prop) (l : List α) : Prop :=
  F l ∧ ∀ t, F t → InSub t l → InSub l t
def FinSupp (F : List α→Prop) : Prop :=
  ∃ L : List (List α), ∀ l, F l → ∃ t∈L, SameSupport l t
def FinBasis (F : List α→Prop) : Prop :=
  ∃ L : List (List α), (∀ t∈L, F t) ∧ ∀ l, F l → ∃ t∈L, InSub t l

theorem minimal_exists (F : List α→Prop) (l : List α)
    (h : ∃ t, F t ∧ InSub t l) :
    ∃ t, MinSupp F t ∧ InSub t l := by
  classical
  have H (n : Nat) : ∀ l : List α, l.length=n → (∃ t, F t ∧ InSub t l) →
      ∃ t, MinSupp F t ∧ InSub t l := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl h
      obtain ⟨t,ht,htl⟩ := h
      by_cases hm : MinSupp F t
      · exact ⟨t,hm,htl⟩
      · have hb : ∃ u, F u ∧ InSub u t ∧ ¬InSub t u := by
          apply Classical.byContradiction
          intro hnot
          apply hm
          refine ⟨ht,?_⟩
          intro u hu hut
          apply Classical.byContradiction
          intro hn
          exact hnot ⟨u,hu,hut,hn⟩
        obtain ⟨u,hu,hut,hntu⟩ := hb
        have hx : ∃ x, x∈t ∧ x∉u := by
          apply Classical.byContradiction
          intro hnone
          apply hntu
          intro x hxt
          apply Classical.byContradiction
          intro hxu
          exact hnone ⟨x,hxt,hxu⟩
        obtain ⟨x,hxt,hxu⟩ := hx
        let l' := l.filter (fun y => decide (y ≠ x))
        have hxL := htl x hxt
        have hl' : l'.length < n := by
          have hle : l'.length ≤ l.length := List.length_filter_le _ _
          have hne : l'.length ≠ l.length := by
            intro he
            have hh := List.length_filter_eq_length_iff.mp he x hxL
            simp at hh
          omega
        have hul' : InSub u l' := by
          intro y hy
          apply List.mem_filter.mpr
          refine ⟨htl y (hut y hy),?_⟩
          have hyx : y ≠ x := fun he => hxu (he ▸ hy)
          simp [hyx]
        obtain ⟨v,hv,hvl'⟩ := ih l'.length hl' l' rfl ⟨u,hu,hul'⟩
        exact ⟨v,hv,fun y hy => (List.mem_filter.mp (hvl' y hy)).1⟩
  exact H l.length l rfl h

theorem finite_basis_iff_minimal (F : List α→Prop) :
    FinBasis F ↔ FinSupp (MinSupp F) := by
  classical
  constructor
  · rintro ⟨L,hL,hcover⟩
    refine ⟨L,?_⟩
    intro l hl
    obtain ⟨t,ht,htl⟩ := hcover l hl.1
    exact ⟨t,ht,hl.2 t (hL t ht) htl,htl⟩
  · rintro ⟨L,hL⟩
    -- Replace any nonminimal cover list entry by a genuine minimal
    -- representative when one exists; the others can be discarded.
    let L' := L.flatMap (fun t =>
      if ht : ∃ l, MinSupp F l ∧ SameSupport l t then [Classical.choose ht] else [])
    refine ⟨L',?_,?_⟩
    · intro t ht
      obtain ⟨u,hu,hte⟩ := List.mem_flatMap.mp ht
      split at hte
      · rename_i h
        have hh := Classical.choose_spec h
        simp at hte
        subst t
        exact hh.1.1
      · simp at hte
    · intro l hl
      obtain ⟨t,ht,htl⟩ := minimal_exists F l ⟨l,hl,fun _ h => h⟩
      obtain ⟨u,hu,hte⟩ := hL t ht
      have hh : ∃ v, MinSupp F v ∧ SameSupport v u := ⟨t,ht,hte⟩
      let v := Classical.choose hh
      have hv := Classical.choose_spec hh
      refine ⟨v,?_,?_⟩
      · apply List.mem_flatMap.mpr
        exact ⟨u,hu,by simp [hh,v]⟩
      · exact fun x hx => htl x (hte.2 x (hv.2.1 x hx))

def Valid (mul : α→α→α) (h : Nat) (z : α) (l : List α) : Prop :=
  l.length=h ∧ prod mul l=some z

theorem finite_support_comm (mul : α→α→α) (h : Nat)
    (hf : ∀ z, FinSupp (MinSupp (Valid mul h z))) : CommAt mul h := by
  classical
  intro A hm hs z hz
  obtain ⟨L,hvalid,hcover⟩ := (finite_basis_iff_minimal (Valid mul h z)).mpr (hf z)
  apply Classical.byContradiction
  intro hn
  have he (l : List α) : ∃ n, ¬Good mul h z (A n) l := by
    apply Classical.byContradiction
    intro he
    have hg (n : Nat) : Good mul h z (A n) l := by
      apply Classical.byContradiction
      intro hx
      exact he ⟨n,hx⟩
    exact hn ⟨l,(hg 0).1,(hg 0).2.1,fun x hx n => (hg n).2.2 x hx⟩
  obtain ⟨n,hex⟩ := finite_exclude mul h z A hm L (fun l _ => he l)
  obtain ⟨l,hl⟩ := hz n
  obtain ⟨t,ht,htl⟩ := hcover l ⟨hl.1,hl.2.1⟩
  have hv := hvalid t ht
  exact hex t ht ⟨hv.1,hv.2,fun x hx => hl.2.2 x (htl x hx)⟩
end ProductIntersection
