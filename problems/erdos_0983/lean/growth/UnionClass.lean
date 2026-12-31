module
public import problems.erdos_0983.lean.growth.UnionWeight
public import problems.erdos_0983.lean.growth.GenericSurplus
public import problems.erdos_0983.lean.growth.PairExpansion
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

theorem union_two_label_witness {A : Finset ℕ} {E : Finset (ℕ×ℕ)}
    {n B y P Q d m D l R:ℕ} {K:ℝ}
    (hA:A⊆Icc 1 n)
    (hE:∀ e∈E,e.1∈A ∧ e.2∈A ∧ e.1.maxPrimeFac=e.2.maxPrimeFac ∧ B<e.1.maxPrimeFac ∧ B<e.2.maxPrimeFac)
    (hf:Set.InjOn Prod.fst (E:Set (ℕ×ℕ)))
    (hs:Set.InjOn Prod.snd (E:Set (ℕ×ℕ)))
    (hd:Disjoint (E.image Prod.fst) (E.image Prod.snd))
    (hP:0<P) (hQ:0<Q) (hB:0<B) (hyN:y≤n) (hm:4*P≤m) (hsize:m≤E.card)
    (hband:∀ e∈E,P≤unionFirst y e ∧ unionFirst y e<2*P ∧
      Q≤unionSecond y e ∧ unionSecond y e<2*Q ∧ (unionRest y e).card=d)
    (hy:6≤y) (hK:1≤K) (hKy:K≤y) (hcap:4*d≤y/2)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hpaths:4*Q<(D/2)^l) (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y)
    (hrn:4*R≤n.primeCounting)
    (hmargin:((2*(2*D*(2*Q)+R+(4*l+2)):ℕ):ℝ)<
      (((m-2*P:ℕ):ℝ)*unionPairWeight n B P Q d K)^2/(8*((2*P:ℕ):ℝ)+8*(m:ℝ)*unionPairWeight n B P Q d K)) :
    Witness A (4*R) := by
  classical
  obtain ⟨E0,hE0E,hE0m⟩ := exists_subset_card_eq hsize
  let Ppool := range (2*P)
  let Qpool := range (2*Q)
  let v := unionPairWeight n B P Q d K
  let T := 2*(2*D*(2*Q)+R+(4*l+2))
  have hw : ∀ p∈roughPool n y,0≤K/(p:ℝ) ∧ K/(p:ℝ)≤1 := by
    intro p hp
    have H := (mem_filter.mp hp).2
    have hp0 : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    exact ⟨div_nonneg (by linarith) hp0.le,(div_le_one hp0).mpr (hKy.trans (by exact_mod_cast H.le))⟩
  have hF : ∀ e∈E0,unionRest y e⊆roughPool n y ∧ 4*(unionRest y e).card≤y/2 ∧
      v≤∏ p∈unionRest y e,K/(p:ℝ) := by
    intro e he
    obtain ⟨ha,hb,heq,hpa,hpb⟩ := hE e (hE0E he)
    obtain ⟨hPlo,hPhi,hQlo,hQhi,hcd⟩ := hband e (hE0E he)
    exact ⟨unionRest_subset.trans (unionRough_subset (hA ha) (hA hb)),by omega,
      union_pair_weight_lower (hA ha) (hA hb) hB hpa hpb hK hcd hP hQ hPlo hQlo hQhi⟩
  have hv : 0≤v := by unfold v unionPairWeight; positivity
  have hv1 : v≤1 := by
    have hm0 : 0<m := by omega
    obtain ⟨e,he⟩ := card_pos.mp (hE0m ▸ hm0)
    refine (hF e he).2.2.trans ?_
    exact prod_le_one₀ (fun p hp=>(hw p ((hF e he).1 hp)).1) (fun p hp=>(hw p ((hF e he).1 hp)).2)
  have hmP : Ppool.card<E0.card := by simp [Ppool,hE0m]; omega
  have hlab : ∀ e∈E0,unionFirst y e∈Ppool := fun e he=>mem_range.mpr (hband e (hE0E he)).2.1
  have hmargin' : (T:ℝ)<(((E0.card-Ppool.card:ℕ):ℝ)*v)^2/(8*((Ppool.card:ℝ)+(E0.card:ℝ)*v)) := by
    have eq : 8*((Ppool.card:ℝ)+(E0.card:ℝ)*v)=8*((2*P:ℕ):ℝ)+8*(m:ℝ)*unionPairWeight n B P Q d K := by simp only [Ppool,card_range,hE0m,v]; ring
    rw [eq]
    simpa only [Ppool,card_range,hE0m,v,T] using hmargin
  obtain ⟨U,hU,hUc,hlarge⟩ := capped_surplus_generic (roughPool n y) Ppool E0
    (fun p=>K/(p:ℝ)) (unionFirst y) (unionRest y) hv hv1 hmP (show 0<y/2 by omega) hw hlab hF hsmall hmargin'
  let E1 := E0.filter (fun e=>unionRest y e⊆U)
  let W := y.primesLE∪U
  have hE1E0 : E1⊆E0 := filter_subset _ _
  have hE1E : E1⊆E := hE1E0.trans hE0E
  have hW : W.card+2≤2*y-1 := by
    have H := (card_union_le y.primesLE U).trans (Nat.add_le_add (primesLE_card_le y) hUc)
    change W.card≤_ at H; omega
  have hWn : ∀ a∈W,a≤n := by
    intro a ha
    rcases mem_union.mp ha with H|H
    · exact (Nat.mem_primesLE.mp H).1.trans hyN
    · exact (Nat.mem_primesLE.mp (mem_filter.mp (hU H)).1).1
  have hgn : ∀ e∈E1,unionFirst y e≤n := by
    intro e he
    obtain ⟨ha,hb,heq,hpa,hpb⟩ := hE e (hE1E he)
    exact (unionFirst_le_bound (hA ha) (hA hb) hB hpa hpb).trans (Nat.div_le_self _ _)
  have hhn : ∀ e∈E1,unionSecond y e≤n := fun e he=>(unionSecond_le_first y e).trans (hgn e he)
  have hQlab : ∀ e∈E1,unionSecond y e∈Qpool := fun e he=>mem_range.mpr (hband e (hE1E he)).2.2.2.1
  have hpaths' : 2*Qpool.card<(D/2)^l := by simpa [Qpool,←mul_assoc] using hpaths
  have hCount : 2*(2*D*Qpool.card+R+(4*l+2))+(E1.image (unionFirst y)).card<E1.card := by
    change T<(E1.card-(E1.image (unionFirst y)).card) at hlarge
    simp only [Qpool,card_range]
    change T+_<_
    omega
  apply nested_pair_graph_witness (C:=E1) (W:=W) (p:=fun e=>e.1.maxPrimeFac)
    (g:=unionFirst y) (h:=unionSecond y) hA
    (fun e he=>⟨(hE e (hE1E he)).1,(hE e (hE1E he)).2.1⟩)
    (hf.mono hE1E) (hs.mono hE1E) (hd.mono (image_mono Prod.fst hE1E) (image_mono Prod.snd hE1E))
    ?_ hQlab hpaths' hCount hpay hyM hW hWn hgn hhn hrn
  intro e he a ha p hp
  have ha' : a=e.1∨a=e.2 := by simpa using ha
  have H := union_support_cover ((mem_filter.mp he).2) ha' hp
  have heq : a.maxPrimeFac=e.1.maxPrimeFac := by
    rcases ha' with rfl|rfl
    · rfl
    · exact (hE e (hE1E he)).2.2.1.symm
  rw [heq] at H
  simp only [mem_insert,mem_union,mem_singleton,W] at H ⊢
  tauto

#print axioms union_two_label_witness
end Erdos983Intermediate.Growth
