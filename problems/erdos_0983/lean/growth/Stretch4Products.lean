module
public import problems.erdos_0983.lean.Core
@[expose] public section
namespace Erdos983Intermediate.Stretch4
open Finset
open scoped BigOperators
variable {ι:Type*} {L:ℕ}

def pathLow (a b c d:ι→ℕ)(e:ι)(j:Fin (L+1)) : Finset ℕ :=
  if j.val=0 then {a e,b e} else if j.val=L then {c e,d e} else ∅

def pathHighIndices (j:Fin (L+1)) : Finset (Fin L) :=
  Finset.univ.filter (fun i=>i.val=j.val∨i.val+1=j.val)

def pathHigh (h:ι×Fin L→ℕ)(e:ι)(j:Fin (L+1)) : Finset ℕ :=
  (pathHighIndices j).image (fun i=>h (e,i))

def pathSupport (a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)(j:Fin (L+1)) : Finset ℕ :=
  pathLow a b c d e j ∪ pathHigh h e j

def pathProduct (a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)(j:Fin (L+1)) : ℕ :=
  ∏ p∈pathSupport a b c d h e j,p

theorem pathLow_subset {P:Finset ℕ} {a b c d:ι→ℕ}
    (ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (e:ι)(j:Fin (L+1)) : pathLow a b c d e j⊆P := by
  unfold pathLow
  split
  · exact insert_subset (ha e) (singleton_subset_iff.mpr (hb e))
  · split
    · exact insert_subset (hc e) (singleton_subset_iff.mpr (hd e))
    · exact empty_subset _

theorem pathHigh_disjoint {P:Finset ℕ} {h:ι×Fin L→ℕ}
    (hdis:∀x,h x∉P)(e:ι)(j:Fin (L+1)) : Disjoint (pathHigh h e j) P := by
  apply disjoint_left.mpr
  intro p hp hP
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
  exact hdis (e,i) hP

theorem pathSupport_sdiff_low {P:Finset ℕ} {a b c d:ι→ℕ} {h:ι×Fin L→ℕ}
    (ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)(hdis:∀x,h x∉P)
    (e:ι)(j:Fin (L+1)) : pathSupport a b c d h e j\P=pathHigh h e j := by
  ext p
  simp only [pathSupport,mem_sdiff,mem_union]
  have hL:=pathLow_subset ha hb hc hd e j
  have hH:=disjoint_left.mp (pathHigh_disjoint hdis e j)
  constructor
  · rintro ⟨h|h,hn⟩
    · exact (hn (hL h)).elim
    · exact h
  · intro h
    exact ⟨Or.inr h,fun hp=>hH h hp⟩

theorem mem_pathHighIndices (j:Fin (L+1))(i:Fin L) :
    i∈pathHighIndices j ↔ i.val=j.val∨i.val+1=j.val := by simp [pathHighIndices]

theorem pathHighIndices_nonempty (hL:0<L)(j:Fin (L+1)) : (pathHighIndices j).Nonempty := by
  by_cases hj:j.val<L
  · exact ⟨⟨j.val,hj⟩,(mem_pathHighIndices _ _).mpr (Or.inl rfl)⟩
  · exact ⟨⟨L-1,by omega⟩,(mem_pathHighIndices _ _).mpr (Or.inr (by change L-1+1=j.val; omega))⟩

theorem pathHighIndices_injective (hL:2≤L) : Function.Injective (@pathHighIndices L) := by
  intro j k h
  apply Fin.ext
  by_contra hn
  wlog hjk:j.val<k.val generalizing j k
  · exact this h.symm (Ne.symm hn) (by omega)
  have hjL:j.val<L:=by omega
  have H : (⟨j.val,hjL⟩:Fin L)∈pathHighIndices j :=
    (mem_pathHighIndices _ _).mpr (Or.inl rfl)
  rw [h] at H
  have H':j.val=k.val∨j.val+1=k.val:=(mem_pathHighIndices _ _).mp H
  by_cases hkL:k.val<L
  · have J:(⟨k.val,hkL⟩:Fin L)∈pathHighIndices k:=(mem_pathHighIndices _ _).mpr (Or.inl rfl)
    rw [←h] at J
    have J':k.val=j.val∨k.val+1=j.val:=(mem_pathHighIndices _ _).mp J
    omega
  · have hJ:0<j.val:=by omega
    have J:(⟨j.val-1,by omega⟩:Fin L)∈pathHighIndices j:=
      (mem_pathHighIndices _ _).mpr (Or.inr (by change j.val-1+1=j.val; omega))
    rw [h] at J
    have J':j.val-1=k.val∨j.val-1+1=k.val:=(mem_pathHighIndices _ _).mp J
    omega

theorem pathSupport_injective {P:Finset ℕ} (hL:2≤L) {a b c d:ι→ℕ} {h:ι×Fin L→ℕ}
    (ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hh:Function.Injective h)(hdis:∀x,h x∉P) :
    Function.Injective (fun x:ι×Fin (L+1)=>pathSupport a b c d h x.1 x.2) := by
  intro ⟨e,j⟩ ⟨f,k⟩ heq
  change pathSupport a b c d h e j=pathSupport a b c d h f k at heq
  have hHigh : pathHigh h e j=pathHigh h f k := by
    rw [←pathSupport_sdiff_low ha hb hc hd hdis e j,←pathSupport_sdiff_low ha hb hc hd hdis f k,heq]
  obtain ⟨i,hi⟩:=pathHighIndices_nonempty (by omega) j
  have H : h (e,i)∈pathHigh h e j:=mem_image_of_mem _ hi
  rw [hHigh] at H
  obtain ⟨i',hi',hii'⟩:=mem_image.mp H
  have hef:e=f:=congrArg Prod.fst (hh hii').symm
  subst f
  have hinj : Function.Injective (fun i:Fin L=>h (e,i)) := fun i i' H=>congrArg Prod.snd (hh H)
  have hIdx : pathHighIndices j=pathHighIndices k := Finset.image_injective hinj hHigh
  exact Prod.ext rfl (pathHighIndices_injective hL hIdx)

theorem pathHighIndices_first (hL:0<L) :
    pathHighIndices (⟨0,by omega⟩:Fin (L+1))={⟨0,hL⟩} := by
  ext i
  rw [mem_pathHighIndices,mem_singleton,Fin.ext_iff]
  change i.val=0∨i.val+1=0 ↔ i.val=0
  omega

theorem pathHighIndices_last (hL:0<L) :
    pathHighIndices (⟨L,by omega⟩:Fin (L+1))={⟨L-1,by omega⟩} := by
  ext i
  rw [mem_pathHighIndices,mem_singleton,Fin.ext_iff]
  change i.val=L∨i.val+1=L ↔ i.val=L-1
  omega

theorem pathHighIndices_middle {j:Fin (L+1)} (_hj0:j.val≠0)(hjL:j.val≠L) :
    pathHighIndices j={⟨j.val-1,by omega⟩,⟨j.val,by omega⟩} := by
  ext i
  rw [mem_pathHighIndices]
  simp only [mem_insert,mem_singleton,Fin.ext_iff]
  omega

theorem pathSupport_first (hL:0<L)(a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι) :
    pathSupport a b c d h e ⟨0,by omega⟩={a e,b e,h (e,⟨0,hL⟩)} := by
  unfold pathSupport pathHigh
  rw [pathHighIndices_first hL]
  ext p
  simp [pathLow]

theorem pathSupport_last (hL:0<L)(a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι) :
    pathSupport a b c d h e ⟨L,by omega⟩={c e,d e,h (e,⟨L-1,by omega⟩)} := by
  unfold pathSupport pathHigh
  rw [pathHighIndices_last hL]
  ext p
  simp [pathLow,hL.ne']

theorem pathSupport_middle (a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)
    (j:Fin (L+1))(hj0:j.val≠0)(hjL:j.val≠L) :
    pathSupport a b c d h e j={h (e,⟨j.val-1,by omega⟩),h (e,⟨j.val,by omega⟩)} := by
  unfold pathSupport pathHigh
  rw [pathHighIndices_middle hj0 hjL]
  simp [pathLow,hj0,hjL]

theorem pathSupport_internal_left (a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)(i:Fin L) :
    h (e,i)∈pathSupport a b c d h e ⟨i.val,by omega⟩ :=
  mem_union_right _ (mem_image_of_mem _ ((mem_pathHighIndices _ _).mpr (Or.inl rfl)))

theorem pathSupport_internal_right (a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)(i:Fin L) :
    h (e,i)∈pathSupport a b c d h e ⟨i.val+1,by omega⟩ :=
  mem_union_right _ (mem_image_of_mem _ ((mem_pathHighIndices _ _).mpr (Or.inr rfl)))

theorem pathSupport_full_low (hL:0<L)(a b c d:ι→ℕ)(h:ι×Fin L→ℕ)(e:ι)
    {S:Finset ℕ}(hS:∀ j:Fin (L+1),pathSupport a b c d h e j⊆S) :
    {a e,b e,c e,d e}⊆S := by
  have H:=hS ⟨0,by omega⟩
  have J:=hS ⟨L,by omega⟩
  rw [pathSupport_first hL] at H
  rw [pathSupport_last hL] at J
  exact insert_subset (H (mem_insert_self _ _))
    (insert_subset (H (mem_insert.mpr (Or.inr (mem_insert_self _ _))))
      (insert_subset (J (mem_insert_self _ _))
        (singleton_subset_iff.mpr (J (mem_insert.mpr (Or.inr (mem_insert_self _ _)))))))

theorem pathSupport_primes {P:Finset ℕ} {a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    (hP:∀p∈P,p.Prime)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hp:∀x,(h x).Prime)(e:ι)(j:Fin (L+1)) : ∀p∈pathSupport a b c d h e j,p.Prime := by
  intro p hmem
  rcases mem_union.mp hmem with H|H
  · exact hP p (pathLow_subset ha hb hc hd e j H)
  · obtain ⟨i,hi,rfl⟩:=mem_image.mp H
    exact hp (e,i)

theorem primeFactors_finset_prod {S:Finset ℕ}(hS:∀p∈S,p.Prime) :
    (∏ p∈S,p).primeFactors=S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
      have hp:=hS p (mem_insert_self _ _)
      have hs:∀q∈S,q.Prime:=fun q hq=>hS q (mem_insert.mpr (Or.inr hq))
      have hpos:0<∏q∈S,q:=prod_pos (fun q hq=>(hs q hq).pos)
      rw [prod_insert h,Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,ih hs]
      simp

theorem pathProduct_primeFactors {P:Finset ℕ} {a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    (hP:∀p∈P,p.Prime)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hp:∀x,(h x).Prime)(e:ι)(j:Fin (L+1)) :
    (pathProduct a b c d h e j).primeFactors=pathSupport a b c d h e j :=
  primeFactors_finset_prod (pathSupport_primes hP ha hb hc hd hp e j)

theorem pathProduct_injective {P:Finset ℕ}(hL:2≤L){a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    (hP:∀p∈P,p.Prime)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hh:Function.Injective h)(hdis:∀x,h x∉P)(hp:∀x,(h x).Prime) :
    Function.Injective (fun x:ι×Fin (L+1)=>pathProduct a b c d h x.1 x.2) := by
  intro x z hx
  apply pathSupport_injective hL ha hb hc hd hh hdis
  change pathSupport a b c d h x.1 x.2=pathSupport a b c d h z.1 z.2
  rw [←pathProduct_primeFactors hP ha hb hc hd hp x.1 x.2,
    ←pathProduct_primeFactors hP ha hb hc hd hp z.1 z.2]
  exact congrArg Nat.primeFactors hx

theorem pathSupport_card_ge_two {P:Finset ℕ}(hL:2≤L){a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    (ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hab:∀e,a e≠b e)(hcd:∀e,c e≠d e)(hh:Function.Injective h)(hdis:∀x,h x∉P)
    (e:ι)(j:Fin (L+1)) : 2≤(pathSupport a b c d h e j).card := by
  have H:Disjoint (pathLow a b c d e j) (pathHigh h e j):=
    ((pathHigh_disjoint hdis e j).mono_right (pathLow_subset ha hb hc hd e j)).symm
  rw [pathSupport,card_union_of_disjoint H]
  by_cases hj0:j.val=0
  · have J:(pathLow a b c d e j).card=2:=by simp [pathLow,hj0,hab e]
    omega
  by_cases hjL:j.val=L
  · have J:(pathLow a b c d e j).card=2:=by simp [pathLow,hjL,show L≠0 by omega,hcd e]
    omega
  have hinj:Function.Injective (fun i:Fin L=>h (e,i)):=fun i i' H=>congrArg Prod.snd (hh H)
  rw [pathHigh,card_image_of_injective _ hinj,pathHighIndices_middle hj0 hjL]
  have hn:(⟨j.val-1,by omega⟩:Fin L)≠⟨j.val,by omega⟩:=by
    intro h; have H:=congrArg Fin.val h; simp at H; omega
  simp [hn]

#print axioms pathSupport_injective
#print axioms pathProduct_injective
end Erdos983Intermediate.Stretch4
