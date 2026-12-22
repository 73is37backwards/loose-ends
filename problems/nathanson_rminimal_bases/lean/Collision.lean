module

public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Sum
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.Int.Basic

@[expose] public section
namespace NathansonRMinimal
open Finset
noncomputable section

def Rep (k : ℕ) (D : Set ℕ) (t : Multiset ℕ) : Prop :=
  t.card=k ∧ ∀ x∈t, x∈D

def LevelSep (k : ℕ) (D : Set ℕ) (lev : ℕ→ℕ)
    (groups : ℕ→Finset (Finset ℕ)) : Prop :=
  ∀ U V : Multiset ℕ, U.card≤2*k → V.card≤2*k →
  (∀ x∈U,x∈D) → (∀ x∈V,x∈D) → U.sum=V.sum →
  ∀ ℓ, (∀ x, ℓ<lev x → U.count x=V.count x) →
  (U.filter (fun x=>lev x=ℓ)).card=(V.filter (fun x=>lev x=ℓ)).card ∧
  (∀ x, lev x=ℓ → V.count x<U.count x → ∃ G∈groups ℓ, x∈G ∧ ∀ y∈G,V.count y<U.count y)

theorem finset_val_eq_of_count_pos {G : Finset ℕ} {t : Multiset ℕ}
    (hcard : G.card=t.card) (h : ∀ y∈G,0<t.count y) : G.val=t := by
  apply Multiset.eq_of_le_of_card_le _ (by simpa using hcard.ge)
  apply Multiset.le_iff_count.mpr
  intro y
  by_cases hy:y∈G
  · have H := Multiset.nodup_iff_count_le_one.mp G.nodup y
    have H' := h y hy
    omega
  · rw [Multiset.count_eq_zero_of_notMem (show y∉G.val from hy)]
    omega

theorem maximal_diff_level (lev : ℕ→ℕ) (U V : Multiset ℕ) (a : ℕ)
    (hex : ∃ x,a<lev x ∧ U.count x≠V.count x) :
    ∃ ℓ, a<ℓ ∧ (∀ x, ℓ<lev x→U.count x=V.count x) ∧
      ∃ x,lev x=ℓ ∧ U.count x≠V.count x := by
  classical
  let S := ((U.toFinset∪V.toFinset).filter (fun x=>U.count x≠V.count x)).image lev
  have H (x : ℕ) (hx:U.count x≠V.count x) : lev x∈S := by
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨?_,hx⟩,rfl⟩
    by_contra hn
    simp only [mem_union,Multiset.mem_toFinset,not_or] at hn
    rw [Multiset.count_eq_zero_of_notMem hn.1,Multiset.count_eq_zero_of_notMem hn.2] at hx
    contradiction
  obtain ⟨x,hax,hx⟩ := hex
  have hS : S.Nonempty := ⟨lev x,H x hx⟩
  let ℓ:=S.max' hS
  have hmax := max'_mem S hS
  refine ⟨ℓ,hax.trans_le (le_max' S _ (H x hx)),?_,?_⟩
  · intro y hy
    by_contra hne
    exact (not_lt_of_ge (le_max' S _ (H y hne))) hy
  · obtain ⟨y,hy,hy'⟩:=mem_image.mp hmax
    exact ⟨y,hy',(mem_filter.mp hy).2⟩

theorem rep_add {k : ℕ} {D : Set ℕ} {u v : Multiset ℕ}
    (hu : Rep k D u) (hv : Rep k D v) :
    (u+v).card≤2*k ∧ ∀ x∈u+v,x∈D := by
  constructor
  · rw [Multiset.card_add,hu.1,hv.1];omega
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx|hx
    · exact hu.2 x hx
    · exact hv.2 x hx

theorem compare_sums {k a : ℕ} {D : Set ℕ} {lev : ℕ→ℕ} {groups : ℕ→Finset (Finset ℕ)}
    (hsep : LevelSep k D lev groups)
    (hg : ∀ ℓ G, G∈groups ℓ → G.card=k ∧ ∀ x∈G,lev x=ℓ)
    {s s' : Finset ℕ} {t t' : Multiset ℕ}
    (hsa : ∀ x∈s,lev x=a) (hs'a : ∀ x∈s',lev x=a)
    (hS : Rep k D s.val) (hS' : Rep k D s'.val)
    (hT : Rep k D t) (hT' : Rep k D t')
    (heq : t.sum+s'.val.sum=t'.sum+s.val.sum)
    (hdiff : ∃ x,a<lev x ∧ t.count x≠t'.count x) :
    ∃ ℓ>a, ∃ G∈groups ℓ, ∃ G'∈groups ℓ, t=G.val ∧ t'=G'.val := by
  classical
  let U:=t+s'.val
  let V:=t'+s.val
  have hU := rep_add hT hS'
  have hV := rep_add hT' hS
  have hUV : U.sum=V.sum := by simpa [U,V,Multiset.sum_add] using heq
  have hcnt (x : ℕ) (hx : a<lev x) : U.count x=t.count x ∧ V.count x=t'.count x := by
    have h1 : x∉s.val := fun h=>by have H:=hsa x h;omega
    have h2 : x∉s'.val := fun h=>by have H:=hs'a x h;omega
    simp [U,V,Multiset.count_add,Multiset.count_eq_zero_of_notMem h1,Multiset.count_eq_zero_of_notMem h2]
  obtain ⟨ℓ,ha,higher,x,hxl,hne⟩:=maximal_diff_level lev U V a (by
    obtain ⟨x,hx,hn⟩:=hdiff
    exact ⟨x,hx,by rwa [(hcnt x hx).1,(hcnt x hx).2]⟩)
  have H := hsep U V hU.1 hV.1 hU.2 hV.2 hUV ℓ higher
  have H' := hsep V U hV.1 hU.1 hV.2 hU.2 hUV.symm ℓ (fun x hx=>(higher x hx).symm)
  have aux1 {G : Finset ℕ} (hG:G∈groups ℓ) (hdom : ∀ y∈G,V.count y<U.count y) : t=G.val := by
    apply Eq.symm
    apply finset_val_eq_of_count_pos ((hg ℓ G hG).1.trans hT.1.symm)
    intro y hy
    have hya : a<lev y := by rw [(hg ℓ G hG).2 y hy];exact ha
    have hh := hdom y hy
    rw [(hcnt y hya).1,(hcnt y hya).2] at hh
    omega
  have aux2 {G : Finset ℕ} (hG:G∈groups ℓ) (hdom : ∀ y∈G,U.count y<V.count y) : t'=G.val := by
    apply Eq.symm
    apply finset_val_eq_of_count_pos ((hg ℓ G hG).1.trans hT'.1.symm)
    intro y hy
    have hya : a<lev y := by rw [(hg ℓ G hG).2 y hy];exact ha
    have hh := hdom y hy
    rw [(hcnt y hya).1,(hcnt y hya).2] at hh
    omega
  have hfilter : (t.filter (fun y=>lev y=ℓ)).card=(t'.filter (fun y=>lev y=ℓ)).card := by
    have hzero (S : Finset ℕ) (hh : ∀ y∈S,lev y=a) : S.val.filter (fun y=>lev y=ℓ)=0 := by
      apply Multiset.filter_eq_nil.mpr
      intro y hy hy'
      have H:=hh y hy
      omega
    simpa [U,V,Multiset.filter_add,hzero s hsa,hzero s' hs'a] using H.1
  have ensure_other {X Y : Multiset ℕ} (hX:X.card=k) (hY:Y.card=k)
      (hXlevel:∀ y∈X,lev y=ℓ)
      (hfc:(X.filter (fun y=>lev y=ℓ)).card=(Y.filter (fun y=>lev y=ℓ)).card)
      (hne:X≠Y) : ∃ y, lev y=ℓ ∧ X.count y<Y.count y := by
    have Hf : X.filter (fun y=>lev y=ℓ)=X := Multiset.filter_eq_self.mpr hXlevel
    have HfY : Y.filter (fun y=>lev y=ℓ)=Y := by
      apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
      rw [←hfc,Hf,hX,hY]
    by_contra! h
    apply hne
    apply Eq.symm
    apply Multiset.eq_of_le_of_card_le _ (by rw [hX,hY])
    apply Multiset.le_iff_count.mpr
    intro y
    by_cases hy:lev y=ℓ
    · exact h y hy
    · rw [←HfY,Multiset.count_filter]
      simp [hy]
  have htne:t≠t' := by
    intro ht
    rw [ht] at hdiff
    obtain ⟨y,_,hy⟩:=hdiff
    exact hy rfl
  rcases lt_or_gt_of_ne hne with hx|hx
  · obtain ⟨G,hG,_,hd⟩:=H'.2 x hxl hx
    have ht' := aux2 hG hd
    have hlevel : ∀ y∈t',lev y=ℓ := by rw [ht'];exact (hg ℓ G hG).2
    obtain ⟨y,hy,hdom⟩:=ensure_other hT'.1 hT.1 hlevel hfilter.symm htne.symm
    have hya:a<lev y := by rw [hy];exact ha
    obtain ⟨G',hG',_,hd'⟩:=H.2 y hy (by rwa [(hcnt y hya).1,(hcnt y hya).2])
    exact ⟨ℓ,ha,G',hG',G,hG,aux1 hG' hd',ht'⟩
  · obtain ⟨G,hG,_,hd⟩:=H.2 x hxl hx
    have ht := aux1 hG hd
    have hlevel : ∀ y∈t,lev y=ℓ := by rw [ht];exact (hg ℓ G hG).2
    obtain ⟨y,hy,hdom⟩:=ensure_other hT.1 hT'.1 hlevel hfilter htne
    have hya:a<lev y := by rw [hy];exact ha
    obtain ⟨G',hG',_,hd'⟩:=H'.2 y hy (by rwa [(hcnt y hya).1,(hcnt y hya).2])
    exact ⟨ℓ,ha,G,hG,G',hG',ht,aux2 hG' hd'⟩

theorem compare_low {k a : ℕ} {D : Set ℕ} {lev : ℕ→ℕ} {groups : ℕ→Finset (Finset ℕ)}
    (hsep : LevelSep k D lev groups) (hEmpty : groups a=∅)
    {s s' : Finset ℕ} {t t' : Multiset ℕ}
    (hsa : ∀ x∈s,lev x=a) (hs'a : ∀ x∈s',lev x=a)
    (hS : Rep k D s.val) (hS' : Rep k D s'.val)
    (hT : Rep k D t) (hT' : Rep k D t')
    (hdisj : Disjoint s s')
    (heq : t.sum+s'.val.sum=t'.sum+s.val.sum)
    (hhigher : ∀ x,a<lev x → t.count x=t'.count x) :
    t=s.val := by
  let U:=t+s'.val
  let V:=t'+s.val
  have hU:=rep_add hT hS'
  have hV:=rep_add hT' hS
  have Hhigher (x : ℕ) (hx:a<lev x) : U.count x=V.count x := by
    have H1 : x∉s.val := fun h=>by have H:=hsa x h;omega
    have H2 : x∉s'.val := fun h=>by have H:=hs'a x h;omega
    simp [U,V,Multiset.count_add,Multiset.count_eq_zero_of_notMem H1,
      Multiset.count_eq_zero_of_notMem H2,hhigher x hx]
  have hUV : U.sum=V.sum := by simpa [U,V,Multiset.sum_add] using heq
  have H := hsep U V hU.1 hV.1 hU.2 hV.2 hUV a Hhigher
  have H' := hsep V U hV.1 hU.1 hV.2 hU.2 hUV.symm a (fun x hx=>(Hhigher x hx).symm)
  have he (x : ℕ) (hx:lev x=a) : U.count x=V.count x := by
    rcases lt_trichotomy (U.count x) (V.count x) with h|h|h
    · obtain ⟨G,hG,_⟩:=H'.2 x hx h
      rw [hEmpty] at hG
      simp at hG
    · exact h
    · obtain ⟨G,hG,_⟩:=H.2 x hx h
      rw [hEmpty] at hG
      simp at hG
  symm
  apply Multiset.eq_of_le_of_card_le _ (by rw [hS.1,hT.1])
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : x∈s
  · have hx' : x∉s' := fun hh=>(Finset.disjoint_left.mp hdisj hx hh)
    have Hx := he x (hsa x hx)
    simp only [U,V,Multiset.count_add,Multiset.count_eq_zero_of_notMem (show x∉s'.val from hx'),add_zero] at Hx
    omega
  · rw [Multiset.count_eq_zero_of_notMem (show x∉s.val from hx)]
    omega

theorem anchor_sum_ne {k a : ℕ} {D : Set ℕ} {lev : ℕ→ℕ} {groups : ℕ→Finset (Finset ℕ)}
    (hk:0<k) (hsep : LevelSep k D lev groups) (hEmpty : groups a=∅)
    {s s' : Finset ℕ} (hsa : ∀ x∈s,lev x=a) (hs'a : ∀ x∈s',lev x=a)
    (hS : Rep k D s.val) (hS' : Rep k D s'.val) (hdisj:Disjoint s s') :
    s.val.sum≠s'.val.sum := by
  intro heq
  have H := hsep s.val s'.val (by rw [hS.1];omega) (by rw [hS'.1];omega)
    hS.2 hS'.2 heq a (by
      intro x hx
      have h1:x∉s.val:=fun h=>by have H:=hsa x h;omega
      have h2:x∉s'.val:=fun h=>by have H:=hs'a x h;omega
      rw [Multiset.count_eq_zero_of_notMem h1,Multiset.count_eq_zero_of_notMem h2])
  have hs : s.Nonempty := card_pos.mp (by change 0<s.val.card; rw [hS.1]; exact hk)
  obtain ⟨x,hx⟩:=hs
  have hx' : x∉s' := fun hh=>Finset.disjoint_left.mp hdisj hx hh
  have hp := Multiset.count_pos.mpr (show x∈s.val from hx)
  obtain ⟨G,hG,_⟩:=H.2 x (hsa x hx) (by
    rw [Multiset.count_eq_zero_of_notMem (show x∉s'.val from hx')]
    exact hp)
  rw [hEmpty] at hG
  simp at hG

theorem collisions_le {ι : Type*} [DecidableEq ι] {k a r : ℕ}
    {D : Set ℕ} {lev : ℕ→ℕ} {groups : ℕ→Finset (Finset ℕ)}
    (hk : 0<k) (hr : 0<r) (hsep : LevelSep k D lev groups) (hEmpty : groups a=∅)
    (hg : ∀ ℓ G,G∈groups ℓ → G.card=k ∧ ∀ x∈G,lev x=ℓ)
    (hgr : ∀ ℓ,(groups ℓ).card≤r)
    (I : Finset ι) (s : ι→Finset ℕ) (t : ι→Multiset ℕ) (Δ : ℤ)
    (hΔ:Δ≠0) (hS : ∀ i∈I,Rep k D (s i).val) (hT : ∀ i∈I,Rep k D (t i))
    (hsa : ∀ i∈I,∀ x∈s i,lev x=a)
    (hdisj : ∀ i∈I,∀ j∈I,i≠j → Disjoint (s i) (s j))
    (hsum : ∀ i∈I,((t i).sum:ℤ)=((s i).val.sum:ℤ)+Δ) :
    I.card≤r := by
  classical
  by_contra! hbig
  obtain ⟨i,hi,j,hj,hij⟩:=Finset.one_lt_card.mp (by omega : 1<I.card)
  have heq (i j : ι) (hi:i∈I) (hj:j∈I) :
      (t i).sum+(s j).val.sum=(t j).sum+(s i).val.sum := by
    have H:=hsum i hi
    have H':=hsum j hj
    omega
  have htne (i j : ι) (hi:i∈I) (hj:j∈I) (hij:i≠j) : t i≠t j := by
    intro ht
    have H := heq i j hi hj
    rw [ht] at H
    exact anchor_sum_ne hk hsep hEmpty (hsa i hi) (hsa j hj) (hS i hi) (hS j hj)
      (hdisj i hi j hj hij) (by omega)
  by_cases hhigh : ∃ i∈I,∃ j∈I,∃ x,a<lev x ∧ (t i).count x≠(t j).count x
  · obtain ⟨i,hi,j,hj,Hdiff⟩:=hhigh
    obtain ⟨ℓ,hℓ,G,hG,G',hG',ht,ht'⟩:=
      compare_sums hsep hg (hsa i hi) (hsa j hj) (hS i hi) (hS j hj)
        (hT i hi) (hT j hj) (heq i j hi hj) Hdiff
    have Hall (p : ι) (hp:p∈I) : ∃ H∈groups ℓ,t p=H.val := by
      by_cases hp':p=i
      · subst p;exact ⟨G,hG,ht⟩
      · have hd : ∃ x,a<lev x ∧ (t i).count x≠(t p).count x := by
          by_contra! hn
          have Hle : G.val≤t p := Multiset.le_iff_count.mpr (fun x=>by
            by_cases hx:x∈G
            · have hxa:=hℓ.trans_eq ((hg ℓ G hG).2 x hx).symm
              rw [←ht,hn x hxa]
            · rw [Multiset.count_eq_zero_of_notMem (show x∉G.val from hx)]
              omega)
          have he := Multiset.eq_of_le_of_card_le Hle (by rw [(hT p hp).1];exact (hg ℓ G hG).1.ge)
          exact htne i p hi hp (fun h=>hp' h.symm) (ht.trans he)
        obtain ⟨v,hv,K,hK,H,hH,hti,htp⟩ :=
          compare_sums hsep hg (hsa i hi) (hsa p hp) (hS i hi) (hS p hp)
            (hT i hi) (hT p hp) (heq i p hi hp) hd
        have hGn : G.Nonempty := card_pos.mp (by rw [(hg ℓ G hG).1];exact hk)
        obtain ⟨x,hx⟩:=hGn
        have hKx : x∈K := by
          change x∈K.val
          rw [←hti,ht]
          exact hx
        have hval := (hg ℓ G hG).2 x hx
        have hv' := (hg v K hK).2 x hKx
        have hvℓ:v=ℓ := by omega
        exact ⟨H,hvℓ ▸ hH,htp⟩
    have hcard : I.card≤(groups ℓ).card := by
      apply Finset.card_le_card_of_injOn (fun p=>(t p).toFinset)
      · intro p hp
        obtain ⟨H,hH,hp'⟩:=Hall p hp
        simpa [hp'] using hH
      · intro p hp q hq he
        by_contra hn
        obtain ⟨Hp,hHp,hep⟩:=Hall p hp
        obtain ⟨Hq,hHq,heq'⟩:=Hall q hq
        have H : Hp=Hq := by simpa [hep,heq'] using he
        exact htne p q hp hq hn (by rw [hep,heq',H])
    exact (not_le_of_gt hbig) (hcard.trans (hgr ℓ))
  · push Not at hhigh
    have he := compare_low hsep hEmpty (hsa i hi) (hsa j hj) (hS i hi) (hS j hj)
      (hT i hi) (hT j hj) (hdisj i hi j hj hij) (heq i j hi hj)
      (fun x hx=>hhigh i hi j hj x hx)
    have H:=hsum i hi
    rw [he] at H
    omega


theorem levelSep_of_local (k : ℕ) (D : Set ℕ) (lev : ℕ→ℕ)
    (groups : ℕ→Finset (Finset ℕ))
    (hLocal : ∀ ℓ (U V : Multiset ℕ), U.card≤2*k → V.card≤2*k →
      (∀ x∈U,x∈D ∧ lev x≤ℓ) → (∀ x∈V,x∈D ∧ lev x≤ℓ) →
      U.sum=V.sum →
      (U.filter (fun x=>lev x=ℓ)).card=(V.filter (fun x=>lev x=ℓ)).card ∧
      (∀ x,lev x=ℓ → V.count x<U.count x →
        ∃ G∈groups ℓ,x∈G ∧ ∀ y∈G,V.count y<U.count y))
    (hgrp : ∀ ℓ G,G∈groups ℓ → ∀ y∈G,lev y=ℓ) :
    LevelSep k D lev groups := by
  intro U V hU hV hDU hDV hS ℓ hhigher
  let Ulo:=U.filter (fun x=>lev x≤ℓ)
  let Vlo:=V.filter (fun x=>lev x≤ℓ)
  let Uhi:=U.filter (fun x=>¬lev x≤ℓ)
  let Vhi:=V.filter (fun x=>¬lev x≤ℓ)
  have hehi:Uhi=Vhi := Multiset.ext.mpr (fun x=>by
    simp only [Uhi,Vhi,Multiset.count_filter]
    by_cases h:lev x≤ℓ
    · simp [h]
    · simp [h,hhigher x (by omega)])
  have heU : Ulo+Uhi=U := Multiset.filter_add_not _ _
  have heV : Vlo+Vhi=V := Multiset.filter_add_not _ _
  have hsum:Ulo.sum=Vlo.sum := by
    rw [←heU,←heV,Multiset.sum_add,Multiset.sum_add,hehi] at hS
    omega
  have H := hLocal ℓ Ulo Vlo
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hU)
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hV)
    (fun x hx=>⟨hDU x (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩)
    (fun x hx=>⟨hDV x (Multiset.mem_filter.mp hx).1,(Multiset.mem_filter.mp hx).2⟩) hsum
  constructor
  · have Hu : Ulo.filter (fun x=>lev x=ℓ)=U.filter (fun x=>lev x=ℓ) := by
      apply Multiset.ext.mpr
      intro x
      simp only [Ulo,Multiset.count_filter]
      by_cases hx:lev x=ℓ <;> simp [hx]
    have Hv : Vlo.filter (fun x=>lev x=ℓ)=V.filter (fun x=>lev x=ℓ) := by
      apply Multiset.ext.mpr
      intro x
      simp only [Vlo,Multiset.count_filter]
      by_cases hx:lev x=ℓ <;> simp [hx]
    rw [Hu,Hv] at H
    exact H.1
  · intro x hx hlt
    obtain ⟨G,hG,hxG,hh⟩:=H.2 x hx (by
      simp only [Ulo,Vlo,Multiset.count_filter,hx,le_refl,ite_true]
      exact hlt)
    refine ⟨G,hG,hxG,?_⟩
    intro y hy
    specialize hh y hy
    have H := hgrp ℓ G hG y hy
    simpa [Ulo,Vlo,Multiset.count_filter,H] using hh


end
end NathansonRMinimal

