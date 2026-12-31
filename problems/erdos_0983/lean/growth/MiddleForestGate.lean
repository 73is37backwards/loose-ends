module
public import problems.erdos_0983.lean.growth.ForestWitness
public import problems.erdos_0983.lean.growth.ForestBad
public import problems.erdos_0983.lean.growth.MiddleFactors
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Conversion of a strict small-support witness to the literal variable
radius, before the independent exact-radius padding step. -/
theorem bounded_of_strict_cover {A B W:Finset ℕ} {n M:ℕ}
    (hA:A⊆Icc 1 n) (hBA:B⊆A) (hsize:B.card≤M) (hpay:W.card<B.card)
    (hsupp:∀ a∈B,a.primeFactors⊆W) (hrn:M≤n.primeCounting) :
    BoundedWitness A M := by
  let r:=B.card-1
  have hr:r≤M := by dsimp [r]; omega
  refine ⟨r,hr,witness_of_small_cover hA hBA ?_ ?_ (hr.trans hrn) hsupp⟩ <;> dsimp [r] <;> omega

/-- Exact arithmetic/forest partition. The three selection engines are
abstract inputs here and are discharged by finite weighted selection. -/
theorem middle_forest_gate {n k t B Y0 Y1 L R0 R1 Mbound:ℕ}
    (hB:0<B) (hpow:n<B^3) (hY:n/B^2≤Y1) (hYB:Y1≤B)
    (hsize:n.primeCounting+t≤k)
    (hloBudget:2*R0+2≤Mbound)
    (hhiBudget:(2*(L+1)+1)*(2*(2*R1+2))≤Mbound)
    (hrn:Mbound≤n.primeCounting)
    (hlo:∀ C:Finset ℕ,C⊆Icc 1 n→t/2≤C.card→
      (∀ a∈C,a.maxPrimeFac≤B)→
      ∃ U⊆C,U.card≤2*R0+2∧(Y0.primesLE∪U.biUnion Nat.primeFactors).card<U.card)
    (hinter:∀ C V:Finset ℕ,∀ g h:ℕ→ℕ,
      t/4≤C.card→V.card*(L/4)≤n.sqrt.primesLE.card→
      (∀ a∈C,g a∈V∧h a∈V)→
      (∀ v∈V,Y1<v)→
      ∃ U⊆C,U.card≤2*R1+2∧(Y1.primesLE∪edgeVertices U g h).card<U.card)
    (hinner:∀ E:Finset (ℕ×ℕ),t/8≤E.card→
      (∀ e∈E,e.1∈Icc 1 n∧e.2∈Icc 1 n∧B<e.1.maxPrimeFac∧B<e.2.maxPrimeFac)→
      ∃ U⊆E,U.card≤2*R1+2∧
        (Y1.primesLE∪U.biUnion (fun e=>middleSmall B e.1∪middleSmall B e.2)).card<U.card) :
    ∀ A:Finset ℕ,A⊆Icc 1 n→A.card=k→BoundedWitness A Mbound := by
  classical
  intro A hA hAc
  let Hi := A.filter (fun a=>B<a.maxPrimeFac)
  let Lo := A.filter (fun a=>¬B<a.maxPrimeFac)
  have hHiA : Hi⊆A := filter_subset _ _
  have hLoA : Lo⊆A := filter_subset _ _
  have hHi : ∀a∈Hi,B<a.maxPrimeFac := fun a ha=>(mem_filter.mp ha).2
  have hsplit : Hi.card+Lo.card=k := by rw [←hAc]; exact card_filter_add_card_filter_not (s:=A) _
  by_cases hlosize:t/2≤Lo.card
  · obtain ⟨U,hUL,hUc,hpay⟩ := hlo Lo (hLoA.trans hA) hlosize (fun a ha=>le_of_not_gt (mem_filter.mp ha).2)
    apply bounded_of_strict_cover hA (hUL.trans hLoA) (hUc.trans hloBudget) hpay ?_ hrn
    intro a ha p hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,hp⟩)
  let V:=middleVertices n B
  let C:=Hi.filter (fun a=>B<secondPrime a)
  let g:=Nat.maxPrimeFac
  let h:=middleEnd B
  have hV : ∀ a∈Hi,g a∈V ∧ h a∈V := fun a ha=>
    ⟨middle_max_mem (hA (hHiA ha)) hB (hHi a ha),middle_end_mem (hA (hHiA ha)) hB (hHi a ha)⟩
  have hCH: C⊆Hi := filter_subset _ _
  have hCA:C⊆A := hCH.trans hHiA
  have hVc : V.card≤n.primeCounting := by
    exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.primesLE_card_eq_primeCounting])
  obtain ⟨F,hsep⟩ := rootForest_exists C V g h L (fun a ha=>hV a (hCH ha)) (fun x z H=>ball_symm H)
  let T:=Hi\F.forestEdges
  let iG:=F.root∘g
  let iH:=F.root∘h
  let Cross:=T.filter (fun a=>iG a≠iH a)
  let Inner:=T.filter (fun a=>¬iG a≠iH a)
  have hFHi := F.forestEdges_subset.trans hCH
  have hTA : T⊆A := sdiff_subset.trans hHiA
  have hTH : T⊆Hi := sdiff_subset
  have hsplitT : Cross.card+Inner.card=T.card := card_filter_add_card_filter_not (s:=T) _
  have hTcard : T.card≥F.roots.card+t/2 := by
    dsimp [T]
    rw [card_sdiff_of_subset hFHi,F.forestEdges_card]
    have H := card_le_card F.roots_sub
    omega
  have hsuppF : ∀ a∈F.forestEdges,a.primeFactors⊆Y1.primesLE∪{g a,h a} := by
    intro a ha
    have haC:=F.forestEdges_subset ha
    have haI:=hA (hCA haC)
    have hQ: B<secondPrime a := (mem_filter.mp haC).2
    exact (middle_support haI hB (hHi a (hCH haC)) hpow).trans (union_subset_union_left (by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(middle_ordinary_small haI hB hQ hp).trans hY,(middle_small_mem hp).1⟩))
  by_cases hCross:t/4≤Cross.card
  · have hCrossT:Cross⊆T := filter_subset _ _
    have hbad : ∀ a∈Cross,iG a∈F.multiRoots∧iH a∈F.multiRoots := by
      intro a ha
      have haT:=hCrossT ha
      have haH:=hTH haT
      have hne:iG a≠iH a := (mem_filter.mp ha).2
      have haC:a∈C := by
        apply mem_filter.mpr
        refine ⟨haH,?_⟩
        by_contra! h
        have hEq : middleEnd B a=a.maxPrimeFac := by simp [middleEnd,not_lt_of_ge h]
        apply hne
        change F.root (a.maxPrimeFac)=F.root (middleEnd B a)
        rw [hEq]
      exact F.interroot_mem haC (hV a haH).1 (hV a haH).2 hne
    have hpSmall : ∀ e∈C,g e∈n.sqrt.primesLE∨h e∈n.sqrt.primesLE := by
      intro e he
      right
      have hQ:B<secondPrime e := (mem_filter.mp he).2
      change middleEnd B e∈_
      rw [show middleEnd B e=secondPrime e by simp [middleEnd,hQ]]
      exact Nat.mem_primesLE.mpr ⟨middle_ordinary_has_small_endpoint (hA (hCA he)) hB hQ,
        Nat.prime_of_mem_primeFactors (mem_erase.mp (secondPrime_mem (show 0<secondPrime e by omega))).2⟩
    have hpack := F.multiRoots_packing hpSmall hsep
    have hbadY : ∀ v∈F.multiRoots,Y1<v := by
      intro v hv
      have H : v∈V := F.roots_sub (mem_filter.mp hv).1
      have HB := (mem_filter.mp H).2
      omega
    obtain ⟨U,hUC,hUc,hpay⟩ := hinter Cross F.multiRoots iG iH hCross hpack hbad hbadY
    have hUT := hUC.trans hCrossT
    have hdis : Disjoint U F.forestEdges := disjoint_left.mpr
      (fun a ha H=>(mem_sdiff.mp (hUT ha)).2 H)
    have hVU : edgeVertices U g h⊆V := by
      intro v hv
      rcases mem_union.mp hv with H|H <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp H
      · exact (hV a (hTH (hUT ha))).1
      · exact (hV a (hTH (hUT ha))).2
    have hsuppU : ∀ a∈U,a.primeFactors⊆Y1.primesLE∪{g a,h a} := by
      intro a ha
      have H:=hbad a (hUC ha)
      have haC : a∈C := by
        apply mem_filter.mpr
        refine ⟨hTH (hUT ha),?_⟩
        by_contra! h
        have hEq : middleEnd B a=a.maxPrimeFac := by simp [middleEnd,not_lt_of_ge h]
        exact ((mem_filter.mp (hUC ha)).2) (by change F.root (a.maxPrimeFac)=F.root (middleEnd B a);rw [hEq])
      have hQ:B<secondPrime a := (mem_filter.mp haC).2
      have haI:=hA (hCA haC)
      exact (middle_support haI hB (hHi a (hCH haC)) hpow).trans (union_subset_union_left (by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨(middle_ordinary_small haI hB hQ hp).trans hY,(middle_small_mem hp).1⟩))
    have hd : Disjoint Y1.primesLE (edgeVertices U iG iH) := disjoint_left.mpr (by
      intro v hv hV'
      rcases mem_union.mp hV' with H|H <;> obtain ⟨a,ha,rfl⟩ := mem_image.mp H
      · exact (not_le_of_gt (hbadY _ (hbad a (hUC ha)).1)) (Nat.mem_primesLE.mp hv).1
      · exact (not_le_of_gt (hbadY _ (hbad a (hUC ha)).2)) (Nat.mem_primesLE.mp hv).1)
    rw [card_union_of_disjoint hd] at hpay
    apply forest_lift_witness F hA hCA (hUT.trans hTA) hdis hVU hsuppU hsuppF hpay
      ((Nat.mul_le_mul_left _ (hUc.trans (by omega))).trans hhiBudget) hrn
  · have hInnerT:Inner⊆T := filter_subset _ _
    have hin : Inner.card≥F.roots.card+t/4 := by omega
    obtain ⟨E,hEp,hfst,hsnd,hd,hcard⟩ := exists_fiber_pairs Inner iG
    have him : Inner.image iG⊆F.roots := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact F.root_mem _ (hV a (hTH (hInnerT ha))).1
    have himc := card_le_card him
    have hEc:t/8≤E.card := by omega
    have hEall : ∀ e∈E,e.1∈Icc 1 n∧e.2∈Icc 1 n∧B<e.1.maxPrimeFac∧B<e.2.maxPrimeFac := by
      intro e he
      have H:=hEp e he
      exact ⟨hA (hTA (hInnerT H.1)),hA (hTA (hInnerT H.2.1)),hHi _ (hTH (hInnerT H.1)),hHi _ (hTH (hInnerT H.2.1))⟩
    obtain ⟨U,hUE,hUc,hpay⟩ := hinner E hEc hEall
    let W := Y1.primesLE∪U.biUnion (fun e=>middleSmall B e.1∪middleSmall B e.2)
    have hUEall := fun e (he:e∈U)=>hEall e (hUE he)
    have hUEp := fun e (he:e∈U)=>hEp e (hUE he)
    have hUfst := hfst.mono hUE
    have hUsnd := hsnd.mono hUE
    have hUd := hd.mono (image_subset_image hUE) (image_subset_image hUE)
    apply forest_pair_witness F U hA hCA ?_ hUfst hUsnd hUd ?_ ?_ ?_ ?_ ?_ hpay ?_ hrn
    · intro e he
      exact ⟨hTA (hInnerT (hUEp e he).1),hTA (hInnerT (hUEp e he).2.1)⟩
    · intro e he
      exact ⟨(mem_sdiff.mp (hInnerT (hUEp e he).1)).2,(mem_sdiff.mp (hInnerT (hUEp e he).2.1)).2⟩
    · intro e he
      exact ⟨(hV e.1 (hTH (hInnerT (hUEp e he).1))).1,(hV e.1 (hTH (hInnerT (hUEp e he).1))).2,
        (hV e.2 (hTH (hInnerT (hUEp e he).2.1))).1,(hV e.2 (hTH (hInnerT (hUEp e he).2.1))).2⟩
    · intro e he
      have H := hUEp e he
      have he1 : iG e.1=iH e.1 := not_ne_iff.mp (mem_filter.mp H.1).2
      have he2 : iG e.2=iH e.2 := not_ne_iff.mp (mem_filter.mp H.2.1).2
      exact ⟨he1,H.2.2.1,H.2.2.1.trans he2⟩
    · intro e he
      have H := hUEall e he
      refine ⟨(middle_support H.1 hB H.2.2.1 hpow).trans (union_subset_union_left ?_),
        (middle_support H.2.1 hB H.2.2.2 hpow).trans (union_subset_union_left ?_)⟩
      · intro p hp
        exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_union_left _ hp⟩)
      · intro p hp
        exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_union_right _ hp⟩)
    · intro a ha
      exact (hsuppF a ha).trans (union_subset_union_left subset_union_left)
    · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hUc)).trans hhiBudget

#print axioms middle_forest_gate
end Erdos983Intermediate.Growth
