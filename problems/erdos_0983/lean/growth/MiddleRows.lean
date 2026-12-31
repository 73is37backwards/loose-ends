module
public import problems.erdos_0983.lean.growth.GenericSurplus
public import problems.erdos_0983.lean.growth.PairGraph
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

theorem middle_direct_rows {ι:Type*} [DecidableEq ι] (C:Finset ι) (V W:Finset ℕ)
    (g h:ι→ℕ) {D l y R:ℕ}
    (hlabels:∀ e∈C,g e∈V ∧ h e∈V)
    (hpaths:V.card<(D/2)^l)
    (hE:D*V.card+R+(4*l+2)<C.card)
    (hpay:8*(4*l+2)*y≤R) (hy:4*l+2≤y) (hW:W.card≤y) :
    ∃ C'⊆C,C'.card=R+1 ∧ (W∪C'.image g∪C'.image h).card≤R := by
  have hV : edgeVertices C g h⊆V := by
    intro p hp
    rcases mem_union.mp hp with H|H <;> obtain ⟨e,he,rfl⟩:=mem_image.mp H
    · exact (hlabels e he).1
    · exact (hlabels e he).2
  obtain ⟨C0,hC0,hC0c,hC0s⟩ := graph_collect_gadgets C g h V hV hpaths hE hpay hy
  obtain ⟨C',hC'C0,hC'c⟩ := exists_subset_card_eq (show R+1≤C0.card by omega)
  refine ⟨C',hC'C0.trans hC0,hC'c,?_⟩
  have hsub : edgeVertices C' g h⊆edgeVertices C0 g h :=
    union_subset_union (image_mono g hC'C0) (image_mono h hC'C0)
  have hc := (card_le_card hsub).trans hC0s
  have hW' := card_union_le W (edgeVertices C' g h)
  rw [union_assoc]
  have hR : 2*y≤R := by nlinarith
  exact hW'.trans (by omega)

theorem middle_weighted_rows {ι:Type*} [DecidableEq ι]
    (C:Finset ι) (Pool W:Finset ℕ) (g h:ι→ℕ) (F:ι→Finset ℕ) (w:ℕ→ℝ)
    {P Q m D l y R:ℕ} {v:ℝ}
    (hP:0<P) (_hQ:0<Q) (hm:4*P≤m) (hsize:m≤C.card)
    (hlabels:∀ e∈C,g e<2*P ∧ h e<2*Q)
    (hy:2≤y) (hW:W.card≤y)
    (hv:0<v)
    (hw:∀ p∈Pool,0≤w p ∧ w p≤1)
    (hF:∀ e∈C,F e⊆Pool ∧ 4*(F e).card≤y/2 ∧ v≤∏ p∈F e,w p)
    (hsmall:∑ p∈Pool,w p≤((y/2:ℕ):ℝ)/4)
    (hpaths:4*Q<(D/2)^l)
    (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y)
    (hmargin:((2*(2*D*(2*Q)+R+(4*l+2)):ℕ):ℝ)<
       (((m-2*P:ℕ):ℝ)*v)^2/(8*(2*(P:ℝ)+(m:ℝ)*v))) :
    ∃ C'⊆C, ∃ U⊆Pool,U.card≤y/2 ∧ C'.card=2*R+2 ∧
      (∀ e∈C',F e⊆U) ∧ (W∪U∪C'.image g∪C'.image h).card≤2*R := by
  classical
  obtain ⟨C0,hC0,hC0m⟩ := exists_subset_card_eq hsize
  let Ppool := range (2*P)
  let Qpool := range (2*Q)
  let T := 2*(2*D*(2*Q)+R+(4*l+2))
  have hv1 : v≤1 := by
    have hm0 : 0<m := by omega
    obtain ⟨e,he⟩ := card_pos.mp (hC0m ▸ hm0)
    refine (hF e (hC0 he)).2.2.trans ?_
    exact prod_le_one₀ (fun p hp=>(hw p ((hF e (hC0 he)).1 hp)).1)
      (fun p hp=>(hw p ((hF e (hC0 he)).1 hp)).2)
  have hmP : Ppool.card<C0.card := by simp [Ppool,hC0m]; omega
  have hglab : ∀ e∈C0,g e∈Ppool := fun e he=>mem_range.mpr (hlabels e (hC0 he)).1
  have hmarg : (T:ℝ)<(((C0.card-Ppool.card:ℕ):ℝ)*v)^2/(8*((Ppool.card:ℝ)+(C0.card:ℝ)*v)) := by
    simpa [T,Ppool,hC0m,Nat.cast_mul] using hmargin
  obtain ⟨U,hU,hUc,hlarge⟩ := capped_surplus_generic Pool Ppool C0 w g F hv.le hv1 hmP
     (show 0<y/2 by omega) hw hglab (fun e he=>hF e (hC0 he)) hsmall hmarg
  let C1 := C0.filter (fun e=>F e⊆U)
  let W1 := W∪U
  have hC1C0 : C1⊆C0 := filter_subset _ _
  have hW1 : W1.card≤2*y-1 := by
    have H := (card_union_le W U).trans (Nat.add_le_add hW hUc)
    change W1.card≤_ at H; omega
  have hqlab : ∀ e∈C1,h e∈Qpool := fun e he=>mem_range.mpr (hlabels e (hC0 (hC1C0 he))).2
  have hpaths' : 2*Qpool.card<(D/2)^l := by simpa [Qpool,←mul_assoc] using hpaths
  have hCount : 2*(2*D*Qpool.card+R+(4*l+2))+(C1.image g).card<C1.card := by
    change T<(C1.card-(C1.image g).card) at hlarge
    simp only [Qpool,card_range]
    change T+_<_ ; omega
  obtain ⟨C',hC'C1,hC'c,hcov⟩ := paired_multigraph_extract C1 g h W1 (C1.image g) Qpool
    (fun e he=>mem_image_of_mem _ he) hqlab hpaths' hCount hpay hyM hW1
  exact ⟨C',hC'C1.trans (hC1C0.trans hC0),U,hU,hUc,hC'c,
    (fun e he=>(mem_filter.mp (hC'C1 he)).2),hcov⟩

#print axioms middle_direct_rows
#print axioms middle_weighted_rows
end Erdos983Intermediate.Growth
