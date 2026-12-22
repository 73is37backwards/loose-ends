module

public import problems.nathanson_rminimal_bases.lean.Complements
public import problems.nathanson_rminimal_bases.lean.WitnessGroups
public import Mathlib.Data.Finset.Sum

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

structure WitnessExtension (k r M L : ℕ) (D F C0 B0 : Finset ℕ) where
  N : ℕ
  Lnew : Finset ℕ
  Fnew : Finset ℕ
  Gnew : Finset (Finset ℕ)
  terms : Sum (↑C0) (↑B0) → Multiset ℕ
  comp : Sum (↑C0) (↑B0) → ℕ
  hN : L<N
  hLbound : ∀ x∈Lnew,L<x ∧ x≤N
  hFbound : ∀ x∈Fnew,L<x ∧ x≤N
  hLnonempty : Lnew.Nonempty
  hLsize : Lnew.card≤2*r*k
  hFsize : Fnew.card≤(D∪Lnew).card^k
  hGsize : Gnew.card≤r
  hGvalid : ∀ g∈Gnew,g.card=k ∧ g⊆Lnew
  hdel : ∀ d∈Fnew,∃ t:Multiset ℕ,t.card=k ∧ (∀x∈t,x∈D∪Lnew) ∧ t.sum+d=N
  hrep : ∀ i,(terms i).card=k ∧ (∀ x∈terms i,x∈D∪Lnew) ∧
    (terms i).sum+comp i=N ∧ comp i∉F∪Fnew
  hexact : ∀ t:Multiset ℕ,∀ d:ℕ,t.card=k → (∀x∈t,x∈D∪Lnew) →
    t.sum+d=N → d∉F∪Fnew → ∃i,t=terms i ∧ d=comp i
  hdisjoint : ∀ i j,i≠j → Disjoint (terms i).toFinset (terms j).toFinset ∧ comp i≠comp j
  hselectedC : ∀ a:↑C0,comp (Sum.inl a)=a.val
  hselectedB : ∀ b:↑B0,b.val∈terms (Sum.inr b)
  hlocal : ∀ s t:Multiset ℕ,s.card≤2*k → t.card≤2*k →
    (∀x∈s,x∈D∪Lnew) → (∀x∈t,x∈D∪Lnew) → s.sum=t.sum →
      (s.filter (·∈Lnew)).card=(t.filter (·∈Lnew)).card ∧
      (∀ x∈Lnew,t.count x<s.count x → ∃g∈Gnew,x∈g ∧
          ∀y∈g,t.count y<s.count y)

theorem witness_extension (k r M L : ℕ) (D F C0 B0 : Finset ℕ)
    (hk:2≤k) (hr:2≤r) (hML:M≤L)
    (hD:∀x∈D,x≤M) (hF:∀x∈F,x≤M)
    (hC:∀d∈C0,d≤M∧d∉F) (hOldB:B0⊆D)
    (hcard:C0.card+B0.card=r) :
    Nonempty (WitnessExtension k r M L D F C0 B0) := by
  classical
  let α := ↑C0
  let β := ↑B0
  let ι := WitnessFree α β k
  let m := Fintype.card (TagLabel α ι)
  let B := (4*k+4)*(m+1)+4*Fintype.card ι+4*k+2
  let G := 2*k*(M+L+1)*(Fintype.card α+1)+4*(M+L+1)+2*M+1
  let owner : ι→Option α := witnessOwner k
  let d : α→ℕ := Subtype.val
  have hd : ∀ a:α,d a≤M := fun a=>(hC a.val a.property).1
  have hB : 2*k*(Fintype.card (TagLabel α ι)+1)≤B := by
    change 2*k*(m+1)≤B
    exact (Nat.mul_le_mul_right _ (by omega : 2*k≤4*k+4)).trans (by dsimp [B]; omega)
  have hB2 : 4*k≤B := by dsimp [B]; omega
  have hB3 : 4*Fintype.card ι≤B+1 := by dsimp [B]; omega
  have hG : 2*k*(M+L+1)*(Fintype.card α+1)≤G := by dsimp [G]; omega
  have hG2 : 4*(M+L+1)≤G+1 := by dsimp [G]; omega
  have hG3 : 2*M≤G := by dsimp [G]; omega
  have hB4 : 2≤B := by dsimp [B]; omega
  have hk1 : 1≤k := by omega
  let v : TagLabel α ι→ℕ := labelValue B G owner d
  have hv : Function.Injective v :=
    labelValue_injective B G M L owner d hB4 hG3 hB3 hG2 hd
      (witnessOwner_surj k hk)
  have hvcast : ∀ x:TagLabel α ι,(v x:ℤ)=labelZ B G owner d x :=
    labelValue_pos_cast B G M L owner d hB3 hG2 hd
  let T : ℤ := levelCenter ι B G
  let Tn := T.toNat
  let N := k*Tn
  have hTpos : 0<T := center_pos B G
  have hTc : (Tn:ℤ)=T := Int.toNat_of_nonneg hTpos.le
  have hNcast : (N:ℤ)=(k:ℤ)*T := by simp [N,hTc]
  have hTbig : (4:ℤ)*(M+L+1)≤T :=
    (show (4:ℤ)*(M+L+1)≤((G+1:ℕ):ℤ) by exact_mod_cast hG2).trans (tag_ge _ _ _)
  have hNgt : L<N := by
    have H : (L:ℤ)<(k:ℤ)*T := by
      have H' := mul_le_mul_of_nonneg_right (show (1:ℤ)≤k by exact_mod_cast hk1) hTpos.le
      linarith
    rw [← hNcast] at H
    exact_mod_cast H
  let V := levelSet B G owner d
  have hVbound : ∀ x∈V,L<x∧x≤N := by
    intro x hx
    change x∈univ.image v at hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hLow,hHigh⟩ := labelZ_range B G M L owner d hB3 hG2 hd l
    rw [←hvcast] at hLow hHigh
    constructor
    · exact_mod_cast hLow
    · have H := mul_le_mul_of_nonneg_right (show (2:ℤ)≤k by exact_mod_cast hk) hTpos.le
      have H' : (v l:ℤ)≤(N:ℤ) := by rw [hNcast]; linarith
      exact_mod_cast H'
  have hdis : Disjoint D V := by
    rw [disjoint_left]
    intro x hx hy
    have H := hD x hx
    have H' := (hVbound x hy).1
    omega
  let Cg : α→Finset ℕ := typeCSet B G owner d
  let J : β→Finset ι := witnessIndependent k
  let Bg : β→Finset ℕ := fun b=>(J b).image (fun f=>v (Sum.inr f))
  let Gnew : Finset (Finset ℕ) := univ.image Cg
  have hCgMap : ∀ a:α,Cg a=(groupLabels owner a).image v := by
    intro a
    simp [Cg,typeCSet,groupLabels,Finset.image_insert,Finset.image_image,v,Function.comp_def]
  have hBgMap : ∀ b:β,Bg b=(witnessBLabels (α:=α) k b).image v := by
    intro b
    simp [Bg,J,witnessBLabels,Finset.image_image,Function.comp_def]; rfl
  have hCgCard : ∀ a:α,(Cg a).card=k := by
    intro a
    rw [hCgMap,card_image_of_injective _ hv]
    exact witness_group_card k hk1 a
  have hBgCard : ∀ b:β,(Bg b).card=k-1 := by
    intro b
    rw [hBgMap,card_image_of_injective _ hv]
    exact witnessBLabels_card k b
  have hCgSub : ∀ a:α,Cg a⊆V := by
    intro a
    rw [hCgMap]
    exact image_subset_image (subset_univ _)
  have hBgSub : ∀ b:β,Bg b⊆V := by
    intro b
    rw [hBgMap]
    exact image_subset_image (subset_univ _)
  have hCgSum : ∀ a:α,((Cg a).val.sum:ℤ)=(k:ℤ)*T-(d a:ℤ) := by
    intro a
    rw [hCgMap,Finset.sum_val]
    push_cast
    rw [sum_image (fun _ _ _ _ h=>hv h)]
    simp only [id_eq,hvcast]
    rw [groupLabels_sum,witness_group_card k hk1]
  have hBgSum : ∀ b:β,((Bg b).val.sum:ℤ)=((k-1:ℕ):ℤ)*T+
      ∑ f∈J b,weightTag B G f := by
    intro b
    rw [hBgMap,Finset.sum_val]
    push_cast
    rw [sum_image (fun _ _ _ _ h=>hv h)]
    simp only [id_eq,hvcast]
    change (∑ x∈(J b).image Sum.inr,labelZ B G owner d x)=_
    rw [independentLabels_sum,witnessIndependent_card]
  let zcomp : β→ℤ := fun b=>T-(b.val:ℤ)-∑ f∈J b,weightTag B G f
  let ncomp : β→ℕ := fun b=>(zcomp b).toNat
  have hcompLowZ : ∀ b:β,(L:ℤ)<zcomp b := by
    intro b
    have Hs := four_sum_tags_le_center (ι:=ι) B G hB3
    have HJ : ∑ f∈J b,weightTag B G f≤∑ f:ι,weightTag B G f :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _=>(weightTag_pos _ _ f).le)
    have Hb : (b.val:ℤ)≤M := by exact_mod_cast hD b.val (hOldB b.property)
    dsimp [zcomp]
    linarith
  have hcompCast : ∀ b:β,(ncomp b:ℤ)=zcomp b := by
    intro b
    exact Int.toNat_of_nonneg (by have := hcompLowZ b; linarith)
  have hcompLow : ∀ b:β,L<ncomp b := by
    intro b
    have H := hcompLowZ b
    rw [←hcompCast] at H
    exact_mod_cast H
  have hcompHigh : ∀ b:β,ncomp b≤N := by
    intro b
    have HJ : 0≤∑ f∈J b,weightTag B G f :=
      sum_nonneg (fun f _=>(weightTag_pos _ _ f).le)
    have Hb0 : (0:ℤ)≤(b.val:ℤ) := by positivity
    have H : zcomp b≤T := by dsimp [zcomp]; linarith
    have H' := mul_le_mul_of_nonneg_right (show (1:ℤ)≤k by exact_mod_cast hk1) hTpos.le
    have HH : (ncomp b:ℤ)≤(N:ℤ) := by rw [hcompCast,hNcast]; linarith
    exact_mod_cast HH
  have hinjComp : Function.Injective ncomp := by
    intro b b' heq
    by_contra hb
    have heq' : zcomp b=zcomp b' := by rw [←hcompCast,←hcompCast,heq]
    let c : ι→ℤ := fun f=>(if f∈J b then 1 else 0)-(if f∈J b' then 1 else 0)
    have hc : ∀f,(c f).natAbs≤B := by
      intro f
      dsimp [c]; split <;> split <;> simp <;> omega
    have hconst : ((b.val:ℤ)-(b'.val:ℤ)).natAbs≤G := by
      have Hb := hD b.val (hOldB b.property)
      have Hb' := hD b'.val (hOldB b'.property)
      omega
    have Hsum : (∑ f,c f*weightTag B G f)=
        (∑ f∈J b,weightTag B G f)-(∑ f∈J b',weightTag B G f) := by
      simp only [c,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,←sum_filter]
      simp
    have H : (0:ℤ)*levelCenter ι B G+(∑ f,c f*weightTag B G f)+((b.val:ℤ)-(b'.val:ℤ))=0 := by
      rw [Hsum]
      dsimp [zcomp] at heq'
      linarith
    obtain ⟨_,Hc,_⟩ := weighted_center_separation B G 0 c _ (by simp) hc hconst H
    let f : ι := Sum.inr (b,⟨0,by omega⟩)
    have hf : f∈J b := mem_image_of_mem _ (mem_univ _)
    have hdj := witnessIndependent_disjoint (α:=α) k hb
    have hf' : f∉J b' := fun hh=>disjoint_left.mp hdj hf hh
    have Hf := Hc f
    simp [c,hf,hf'] at Hf
  let terms : Sum α β→Multiset ℕ := fun i=>match i with
    | Sum.inl a => (Cg a).val
    | Sum.inr b => (Bg b).val+{b.val}
  let comp : Sum α β→ℕ := fun i=>match i with
    | Sum.inl a=>d a
    | Sum.inr b=>ncomp b
  let E : Finset ℕ := C0∪univ.image ncomp
  let Fnew := witnessDelete (D∪V) k N E
  have htermCard : ∀ i,(terms i).card=k := by
    intro i
    cases i with
    | inl a => exact hCgCard a
    | inr b => change ((Bg b).val+{b.val}).card=k; simp [hBgCard]; omega
  have htermD : ∀ i, ∀ x∈terms i,x∈D∪V := by
    intro i x hx
    cases i with
    | inl a => exact mem_union.mpr (Or.inr (hCgSub a hx))
    | inr b =>
      change x∈(Bg b).val+{b.val} at hx
      rcases Multiset.mem_add.mp hx with hx|hx
      · exact mem_union.mpr (Or.inr (hBgSub b hx))
      · have ht := Multiset.mem_singleton.mp hx
        exact mem_union.mpr (Or.inl (ht.symm ▸ hOldB b.property))
  have htermSum : ∀ i,(terms i).sum+comp i=N := by
    intro i
    cases i with
    | inl a =>
      change (Cg a).val.sum+d a=N
      have H := hCgSum a
      exact_mod_cast (show ((Cg a).val.sum:ℤ)+(d a:ℤ)=(N:ℤ) by rw [hNcast]; linarith)
    | inr b =>
      change ((Bg b).val+{b.val}).sum+ncomp b=N
      have H := hBgSum b
      have Hk : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by rw [Nat.cast_sub hk1]; simp
      have H' : (((Bg b).val+{b.val}).sum:ℤ)+(ncomp b:ℤ)=(N:ℤ) := by
        simp only [Multiset.sum_add,Multiset.sum_singleton,Nat.cast_add,hcompCast,hNcast]
        dsimp [zcomp]
        rw [Hk] at H
        linarith
      exact_mod_cast H'
  have hcompE : ∀ i,comp i∈E := by
    intro i; cases i with
    | inl a => exact mem_union.mpr (Or.inl a.property)
    | inr b => exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ b)))
  have hcompInj : Function.Injective comp := by
    intro i j heq
    cases i with
    | inl a =>
      cases j with
      | inl a' => exact congrArg Sum.inl (Subtype.ext heq)
      | inr b =>
        have Ha := hd a
        have Hb := hcompLow b
        change d a=ncomp b at heq
        omega
    | inr b =>
      cases j with
      | inl a =>
        have Ha := hd a
        have Hb := hcompLow b
        change ncomp b=d a at heq
        omega
      | inr b' => exact congrArg Sum.inr (hinjComp heq)
  have hcompF : ∀ i,comp i∉F∪Fnew := by
    intro i hmem
    rcases mem_union.mp hmem with hmem|hmem
    · cases i with
      | inl a => exact (hC a.val a.property).2 hmem
      | inr b => exact (not_lt_of_ge ((hF _ hmem).trans hML)) (hcompLow b)
    · exact ((witnessDelete_mem _ _ _ _ _).mp hmem).2 (hcompE i)
  have hprotect : ∀ t:Multiset ℕ,t.card=k → (∀x∈t,x∈D∪V) →
      ∀ a0≤L,t.sum+a0=N → a0∈E := by
    intro t ht htD a0 ha0 heq
    have He : (t.sum:ℤ)+(a0:ℤ)=(k:ℤ)*levelCenter ι B G := by
      rw [←hNcast]; exact_mod_cast heq
    obtain ⟨a,ht',he⟩ := complete_group_of_target owner d hB hB2 hB3 hG hG2 hd hk1 hv
      hCgCard hCgSum D hD hdis t ht htD a0 ha0 He
    exact he ▸ hcompE (Sum.inl a)
  have hFbound := witnessDelete_bounds (D∪V) k N L E hprotect
  have hexact : ∀ t:Multiset ℕ,∀ a0,t.card=k → (∀x∈t,x∈D∪V) →
      t.sum+a0=N → a0∉F∪Fnew → ∃i,t=terms i ∧ a0=comp i := by
    intro t a0 ht htD heq hnot
    have haE : a0∈E := by
      by_contra hn
      have H := (witnessDelete_mem (D∪V) k N a0 E).mpr ⟨⟨t,ht,htD,heq⟩,hn⟩
      exact hnot (mem_union.mpr (Or.inr H))
    rcases mem_union.mp haE with hCa|hBa
    · let a : α := ⟨a0,hCa⟩
      have Ha : a0≤L := ((hC a0 hCa).1).trans hML
      have He : (t.sum:ℤ)+(a0:ℤ)=(k:ℤ)*levelCenter ι B G := by rw [←hNcast]; exact_mod_cast heq
      obtain ⟨a',ht',he⟩ := complete_group_of_target owner d hB hB2 hB3 hG hG2 hd hk1 hv
        hCgCard hCgSum D hD hdis t ht htD a0 Ha He
      exact ⟨Sum.inl a',ht',he.symm⟩
    · obtain ⟨b,_,hbc⟩ := mem_image.mp hBa
      have Hs := htermSum (Sum.inr b)
      have H : t.sum=((Bg b).val+{b.val}).sum := by
        change ((Bg b).val+{b.val}).sum+ncomp b=N at Hs
        omega
      have ht' := independent_group_unique owner d hB hB2 hB3 hG hG2 hd hk1 hv D hD hdis
        (J b) (witnessIndependent_none k b) b.val (hOldB b.property)
        (witnessIndependent_card k b) t ht htD H
      exact ⟨Sum.inr b,ht',hbc.symm⟩
  have htermsDisj : ∀ i j,i≠j→Disjoint (terms i).toFinset (terms j).toFinset := by
    intro i j hij
    cases i with
    | inl a =>
      cases j with
      | inl a' =>
        simp only [terms,Finset.val_toFinset]
        rw [hCgMap,hCgMap,Finset.disjoint_image hv]
        exact witnessCLabels_disjoint k (fun h=>hij (congrArg Sum.inl h))
      | inr b =>
        simp only [terms,Finset.val_toFinset]
        rw [disjoint_left]
        intro x hx hy
        have H : x∈(Bg b).val+{b.val} := Multiset.mem_toFinset.mp hy
        rcases Multiset.mem_add.mp H with H|H
        · have hdj : Disjoint (Cg a) (Bg b) := by
            rw [hCgMap,hBgMap,Finset.disjoint_image hv]
            exact witnessCBLabels_disjoint k a b
          exact disjoint_left.mp hdj hx H
        · have Hx := Multiset.mem_singleton.mp H
          exact disjoint_left.mp hdis (Hx.symm ▸ hOldB b.property) (hCgSub a hx)
    | inr b =>
      cases j with
      | inl a =>
        simp only [terms,Finset.val_toFinset]
        symm
        rw [disjoint_left]
        intro x hx hy
        have H : x∈(Bg b).val+{b.val} := Multiset.mem_toFinset.mp hy
        rcases Multiset.mem_add.mp H with H|H
        · have hdj : Disjoint (Cg a) (Bg b) := by
            rw [hCgMap,hBgMap,Finset.disjoint_image hv]
            exact witnessCBLabels_disjoint k a b
          exact disjoint_left.mp hdj hx H
        · have Hx := Multiset.mem_singleton.mp H
          exact disjoint_left.mp hdis (Hx.symm ▸ hOldB b.property) (hCgSub a hx)
      | inr b' =>
        change Disjoint ((Bg b).val+{b.val}).toFinset ((Bg b').val+{b'.val}).toFinset
        have hbb : b≠b' := fun h=>hij (congrArg Sum.inr h)
        have hdj : Disjoint (Bg b) (Bg b') := by
          rw [hBgMap,hBgMap,Finset.disjoint_image hv]
          exact witnessBLabels_disjoint k hbb
        rw [disjoint_left]
        intro x hx hy
        have Hx := Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx)
        have Hy := Multiset.mem_add.mp (Multiset.mem_toFinset.mp hy)
        rcases Hx with Hx|Hx <;> rcases Hy with Hy|Hy
        · exact disjoint_left.mp hdj Hx Hy
        · exact disjoint_left.mp hdis ((Multiset.mem_singleton.mp Hy).symm ▸ hOldB b'.property) (hBgSub b Hx)
        · exact disjoint_left.mp hdis ((Multiset.mem_singleton.mp Hx).symm ▸ hOldB b.property) (hBgSub b' Hy)
        · exact hbb (Subtype.ext ((Multiset.mem_singleton.mp Hx).symm.trans (Multiset.mem_singleton.mp Hy)))
  have hVcard : V.card=C0.card+(C0.card+B0.card)*(k-1) := by
    change (univ.image v).card=_
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ]
    simp [TagLabel,ι,WitnessFree,α,β,Nat.add_mul]
  have hVnonempty : V.Nonempty := by
    apply Finset.card_pos.mp
    rw [hVcard,hcard]
    have H : 0<r*(k-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hVsize : V.card≤2*r*k := by
    rw [hVcard,hcard]
    have HC : C0.card≤r := by omega
    have H : r*(k-1)≤r*k := Nat.mul_le_mul_left _ (by omega)
    have H' : r≤r*k := by simpa using Nat.mul_le_mul_left r hk1
    calc
      _ ≤ r*k+r*k := Nat.add_le_add (HC.trans H') H
      _ = 2*r*k := by ring
  refine ⟨⟨N,V,Fnew,Gnew,terms,comp,hNgt,hVbound,hFbound,hVnonempty,hVsize,
    witnessDelete_card _ _ _ _,?_,?_,?_,?_,hexact,?_,?_,?_ ,?_⟩⟩
  · have H : Gnew.card≤Fintype.card α := (card_image_le.trans (by simp))
    exact H.trans (by simp [α]; omega)
  · intro g hg
    obtain ⟨a,_,rfl⟩ := mem_image.mp hg
    exact ⟨hCgCard a,hCgSub a⟩
  · intro x hx
    exact ((witnessDelete_mem _ _ _ _ _).mp hx).1
  · intro i
    exact ⟨htermCard i,htermD i,htermSum i,hcompF i⟩
  · intro i j hij
    exact ⟨htermsDisj i j hij,fun H=>hij (hcompInj H)⟩
  · intro a; rfl
  · intro b
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  · intro s t hs ht hsD htD heq
    obtain ⟨hc,hh⟩ := local_separation owner d hB hB2 hB3 hG hG2 hd hv D hD hdis s t hs ht hsD htD heq
    exact ⟨hc,fun x hx hgt=>by
      obtain ⟨a,ha,H⟩ := hh x hx hgt
      exact ⟨Cg a,mem_image_of_mem _ (mem_univ _),ha,H⟩⟩

#print axioms witness_extension
end
end NathansonRMinimal


