module
public import problems.erdos_0983.lean.growth.SurplusAggregate
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- The capped surplus bound is independent of the indexing type: encode the
finite family into natural numbers and pull the sampled fibers back exactly. -/
theorem capped_surplus_generic {α:Type*} [DecidableEq α]
    (P Q:Finset ℕ) (C:Finset α) (w:ℕ→ℝ) (g:α→ℕ) (F:α→Finset ℕ)
    {cap T:ℕ} {v:ℝ}
    (hv:0≤v) (hv1:v≤1) (hm:Q.card<C.card) (hcap:0<cap)
    (hw:∀ p∈P,0≤w p ∧ w p≤1)
    (hg:∀ i∈C,g i∈Q)
    (hF:∀ i∈C,F i⊆P ∧ 4*(F i).card≤cap ∧ v≤∏ p∈F i,w p)
    (hsmall:∑ p∈P,w p≤(cap:ℝ)/4)
    (hlarge:(T:ℝ)<(((C.card-Q.card:ℕ):ℝ)*v)^2/(8*((Q.card:ℝ)+(C.card:ℝ)*v))) :
    ∃ U⊆P,U.card≤cap ∧ T<(C.filter (fun i=>F i⊆U)).card-
      ((C.filter (fun i=>F i⊆U)).image g).card := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hm)
  let : Nonempty α := ⟨i⟩
  let e : α→ℕ := fun x=>if hx : x∈C then ((Fintype.equivFin (↥C)) ⟨x,hx⟩:ℕ) else 0
  have he : Set.InjOn e (↑C:Set α) := by
    intro x hx z hz H
    change x∈C at hx
    change z∈C at hz
    dsimp [e] at H
    rw [dite_eq_left hx,dite_eq_left hz] at H
    exact congrArg Subtype.val ((Fintype.equivFin (↥C)).injective (Fin.val_injective H))
  let C0 := C.image e
  let decode := Function.invFunOn e (↑C:Set α)
  have hI : ∀ a∈C,decode (e a)=a := fun a ha=>he.leftInvOn_invFunOn ha
  have hC0 : C0.card=C.card := card_image_of_injOn he
  have hG0 : ∀ a∈C0,g (decode a)∈Q := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [hI b hb]
    exact hg b hb
  have hF0 : ∀ a∈C0,F (decode a)⊆P ∧ 4*(F (decode a)).card≤cap ∧
      v≤∏ p∈F (decode a),w p := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [hI b hb]
    exact hF b hb
  have hmargin : (T:ℝ)<(((C0.card-Q.card:ℕ):ℝ)*v)^2/(8*((Q.card:ℝ)+(C0.card:ℝ)*v)) := by
    simpa only [hC0] using hlarge
  obtain ⟨U,hU,hUc,hE⟩ := capped_surplus_aggregate P C0 Q w (g∘decode) (F∘decode)
    hv hv1 (by rwa [hC0]) hcap hw hG0 hF0 hsmall hmargin
  let S := C.filter (fun a=>F a⊆U)
  let S0 := successSet C0 (F∘decode) U
  have hs : S0=S.image e := by
    ext a
    constructor
    · intro ha
      obtain ⟨haC,haF⟩ := mem_filter.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp haC
      have hbf : F b⊆U := by simpa only [Function.comp_apply,hI b hb] using haF
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hbf⟩,rfl⟩
    · intro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hbC,hbf⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ hbC,by simpa only [Function.comp_apply,hI b hbC] using hbf⟩
  have hS0c : S0.card=S.card := by
    rw [hs,card_image_of_injOn (he.mono (show (↑S:Set α)⊆↑C from filter_subset _ _))]
  have hlabels : S0.image (g∘decode)=S.image g := by
    rw [hs,image_image]
    apply image_congr
    intro a ha
    simp only [Function.comp_apply,hI a (mem_filter.mp ha).1]
  change T<S0.card-(S0.image (g∘decode)).card at hE
  rw [hS0c,hlabels] at hE
  exact ⟨U,hU,hUc,hE⟩

#print axioms capped_surplus_generic
end Erdos983Intermediate.Growth
