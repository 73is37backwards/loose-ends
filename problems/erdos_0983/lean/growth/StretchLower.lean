module
public import problems.erdos_0983.lean.growth.PathCount
public import problems.erdos_0983.lean.Core
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Cardinality of a fibered finite predicate over a product. -/
theorem card_filter_prod_fibers {α β : Type*} [Fintype α] [Fintype β]
    (P : α×β→Prop) [DecidablePred P] :
    ((univ : Finset (α×β)).filter P).card =
      ∑ a : α, ((univ : Finset β).filter (fun b=>P (a,b))).card := by
  classical
  have H := card_eq_sum_card_fiberwise (s:=(univ : Finset (α×β)).filter P)
    (t:=(univ : Finset α)) (f:=Prod.fst) (by simp)
  rw [H]
  apply sum_congr rfl
  intro a _
  have heq : (((univ : Finset (α×β)).filter P).filter (fun z=>z.1=a)) =
      ((univ : Finset β).filter (fun b=>P (a,b))).image (fun b=>(a,b)) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨hz,ha⟩
      have H : (a,z.2)=z := Prod.ext ha.symm rfl
      exact ⟨z.2,H.symm ▸ hz,H⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨hb,rfl⟩
  rw [heq,card_image_of_injective]
  exact fun a b h=>congrArg Prod.snd h

/-- Sum of covered stretched path edges is at most the number of selected
private vertices plus the number of fully covered paths. -/
theorem stretch_path_count {L : ℕ} (W : Finset ℕ)
    (v : ι×Fin L→ℕ) (s : ι×Fin (L+1)→Finset ℕ)
    (hv : Function.Injective v)
    (hleft : ∀ (e:ι) (j:Fin (L+1)) (hj:0<j.val),
      v (e,⟨j.val-1,by omega⟩)∈s (e,j))
    (hright : ∀ (e:ι) (j:Fin (L+1)) (hj:j.val<L),
      v (e,⟨j.val,hj⟩)∈s (e,j)) :
    ((univ : Finset (ι×Fin (L+1))).filter (fun z=>s z⊆W)).card ≤
      (W∩(univ.image v)).card+
      ((univ : Finset ι).filter (fun e=>∀ j,s (e,j)⊆W)).card := by
  classical
  let I : ι→Finset (Fin L) := fun e=>univ.filter (fun j=>v (e,j)∈W)
  let J : ι→Finset (Fin (L+1)) := fun e=>univ.filter (fun j=>s (e,j)⊆W)
  have hpriv : W∩(univ.image v) = ((univ : Finset (ι×Fin L)).filter (fun z=>v z∈W)).image v := by
    ext a
    simp only [mem_inter,mem_image,mem_univ,mem_filter,true_and]
    constructor
    · rintro ⟨ha,z,rfl⟩
      exact ⟨z,ha,rfl⟩
    · rintro ⟨z,ha,rfl⟩
      exact ⟨ha,z,rfl⟩
  rw [hpriv,card_image_of_injective _ hv,card_filter_prod_fibers,card_filter_prod_fibers]
  change ∑ e, (J e).card ≤ (∑ e,(I e).card)+_
  -- rewrite the count of full paths as a sum of indicator values
  have hf : ((univ : Finset ι).filter (fun e=>∀ j,s (e,j)⊆W)).card =
      ∑ e : ι, if ∀ j,s (e,j)⊆W then (1:ℕ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp
  rw [hf,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hIR : (I e).image Fin.val ⊆ range L := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr a.isLt
  have hJR : (J e).image Fin.val ⊆ range (L+1) := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr a.isLt
  have hL : ∀ j∈(J e).image Fin.val,0<j→j-1∈(I e).image Fin.val := by
    intro j hj hj0
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨⟨a.val-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2 (hleft e a hj0)⟩,rfl⟩
  have hR : ∀ j∈(J e).image Fin.val,j<L→j∈(I e).image Fin.val := by
    intro j hj hjL
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨⟨a.val,hjL⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2 (hright e a hjL)⟩,rfl⟩
  have H := path_count ((I e).image Fin.val) ((J e).image Fin.val) hIR hJR hL hR
  rw [card_image_of_injective _ Fin.val_injective,card_image_of_injective _ Fin.val_injective] at H
  have heq : (J e).image Fin.val=range (L+1) ↔ ∀ j,s (e,j)⊆W := by
    constructor
    · intro heq j
      obtain ⟨k,hk,hkj⟩ := mem_image.mp (heq.symm ▸ mem_range.mpr j.isLt)
      have Hkj : k=j := Fin.ext hkj
      subst k
      exact (mem_filter.mp hk).2
    · intro h
      apply Subset.antisymm hJR
      intro j hj
      exact mem_image.mpr ⟨⟨j,mem_range.mp hj⟩,mem_filter.mpr ⟨mem_univ _,h _⟩,rfl⟩
  simpa only [heq] using H

/-- The arithmetic lower bound after replacing each sparse low-prime hyperedge
by a path with L private internal prime factors and L+1 products. -/
theorem stretched_product_lower {n t L r : ℕ} (ht : 0<t) (hL : 0<L)
    (P : Finset ℕ) (low : ι→Finset ℕ) (v : ι×Fin L→ℕ)
    (s : ι×Fin (L+1)→Finset ℕ)
    (hP : P⊆n.primesLE) (hlow : ∀ e,low e⊆P)
    (hv : Function.Injective v) (hvP : ∀ z,v z∉P)
    (hvn : ∀ z,v z∈n.primesLE)
    (hs : ∀ z,s z⊆n.primesLE ∧ 2≤(s z).card ∧ (∏ p∈s z,p)≤n)
    (hsinj : Function.Injective s)
    (hleft : ∀ (e:ι) (j:Fin (L+1)) (hj:0<j.val),
      v (e,⟨j.val-1,by omega⟩)∈s (e,j))
    (hright : ∀ (e:ι) (j:Fin (L+1)) (hj:j.val<L),
      v (e,⟨j.val,hj⟩)∈s (e,j))
    (hfull : ∀ e W, (∀ j,s (e,j)⊆W)→low e⊆W)
    (hc : Fintype.card ι=P.card+t)
    (hSparse : ∀ U⊆P,U.card≤r→((univ : Finset ι).filter (fun e=>low e⊆U)).card≤U.card) :
    L*r<f (n.primeCounting+t) n := by
  classical
  let Q : Finset ℕ := univ.image v
  let D := P∪Q
  let prod : ι×Fin (L+1)→ℕ := fun z=>∏ p∈s z,p
  let Y : Finset ℕ := univ.image prod
  let A := (n.primesLE\D)∪Y
  have hQn : Q⊆n.primesLE := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact hvn z
  have hPQ : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨z,_,rfl⟩ := mem_image.mp hb
    exact hvP z ha
  have hD : D⊆n.primesLE := union_subset hP hQn
  have hQcard : Q.card=Fintype.card ι*L := by
    rw [show Q=univ.image v from rfl,card_image_of_injective _ hv,card_univ,Fintype.card_prod,Fintype.card_fin]
  have hDcard : D.card=P.card+Fintype.card ι*L := by
    rw [show D=P∪Q from rfl,card_union_of_disjoint hPQ,hQcard]
  have hprod (z : ι×Fin (L+1)) : (prod z).primeFactors=s z :=
    Nat.primeFactors_prod (fun p hp=>(Nat.mem_primesLE.mp ((hs z).1 hp)).2)
  have hpInj : Function.Injective prod := by
    intro z z' H
    exact hsinj (by rw [←hprod z,←hprod z',H])
  have hYcard : Y.card=Fintype.card ι*(L+1) := by
    rw [show Y=univ.image prod from rfl,card_image_of_injective _ hpInj,card_univ,Fintype.card_prod,Fintype.card_fin]
  have hdis : Disjoint (n.primesLE\D) Y := by
    refine disjoint_left.mpr ?_
    intro a ha hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    have H := Nat.Prime.primeFactors (Nat.mem_primesLE.mp (mem_sdiff.mp ha).1).2
    rw [hprod] at H
    have hc' := congrArg card H
    rw [card_singleton] at hc'
    have := (hs z).2.1
    omega
  have hA : A⊆Icc 1 n := by
    intro a ha
    rcases mem_union.mp ha with H|H
    · have hp := Nat.mem_primesLE.mp (mem_sdiff.mp H).1
      exact mem_Icc.mpr ⟨hp.2.pos,hp.1⟩
    · obtain ⟨z,_,rfl⟩ := mem_image.mp H
      exact mem_Icc.mpr ⟨Finset.prod_pos (fun p hp=>(Nat.mem_primesLE.mp ((hs z).1 hp)).2.pos),(hs z).2.2⟩
  have hAc : A.card=n.primeCounting+t := by
    rw [show A=(n.primesLE\D)∪Y from rfl,card_union_of_disjoint hdis,
      card_sdiff_of_subset hD,Nat.primesLE_card_eq_primeCounting,hDcard,hYcard,Nat.mul_add,Nat.mul_one]
    have H := card_le_card hD
    rw [hDcard,Nat.primesLE_card_eq_primeCounting] at H
    omega
  by_contra! hle
  obtain ⟨W,hWc,_hWp,hW⟩ := f_attains (show n.primeCounting<n.primeCounting+t by omega) A hA hAc
  let U := W∩P
  let V := W∩Q
  let G : Finset ι := univ.filter (fun e=>∀ j,s (e,j)⊆W)
  let J : Finset (ι×Fin (L+1)) := univ.filter (fun z=>s z⊆W)
  have hcount : J.card≤V.card+G.card := stretch_path_count W v s hv hleft hright
  have hGsub : G⊆univ.filter (fun e=>low e⊆U) := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,fun p hp=>mem_inter.mpr ⟨hfull e W (mem_filter.mp he).2 hp,hlow e hp⟩⟩
  have hGv : (G×ˢ(univ : Finset (Fin L))).image v⊆W := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have he := (mem_product.mp hz).1
    let j : Fin (L+1) := ⟨z.2.val,by omega⟩
    exact (mem_filter.mp he).2 j (hright z.1 j z.2.isLt)
  have hGcap := card_le_card hGv
  rw [card_image_of_injective _ hv,card_product,card_univ,Fintype.card_fin,hWc] at hGcap
  have hGc : G.card≤r := by
    apply Nat.le_of_mul_le_mul_right (c:=L) _ hL
    simpa [Nat.mul_comm] using hGcap.trans hle
  have hGU : G.card≤U.card := by
    by_cases hUr : U.card≤r
    · exact (card_le_card hGsub).trans (hSparse U inter_subset_right hUr)
    · omega
  have hcover : A.filter (fun a=>a.primeFactors⊆W)⊆(W\D)∪J.image prod := by
    intro a ha
    obtain ⟨haA,haW⟩ := mem_filter.mp ha
    rcases mem_union.mp haA with H|H
    · have hp := mem_sdiff.mp H
      rw [Nat.Prime.primeFactors (Nat.mem_primesLE.mp hp.1).2] at haW
      exact mem_union_left _ (mem_sdiff.mpr ⟨haW (mem_singleton_self _),hp.2⟩)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp H
      rw [hprod] at haW
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,haW⟩))
  have hUVeq : U∪V=W∩D := by
    ext p
    simp only [U,V,D,mem_union,mem_inter]
    tauto
  have hUVdis : Disjoint U V := hPQ.mono inter_subset_right inter_subset_right
  have hsum : (W\D).card+U.card+V.card=W.card := by
    have H := card_sdiff_add_card_inter W D
    rw [←hUVeq,card_union_of_disjoint hUVdis] at H
    omega
  have hbound := card_le_card hcover
  have hbound' := card_union_le (W\D) (J.image prod)
  have hJcard := card_image_le (s:=J) (f:=prod)
  omega

#print axioms stretch_path_count
#print axioms stretched_product_lower

end Erdos983Intermediate.Growth
