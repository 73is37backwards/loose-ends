module
public import problems.erdos_0983.lean.growth.Stretch4Caps
public import problems.erdos_0983.lean.growth.StretchLower
public import problems.erdos_0983.lean.growth.HypergraphBound
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators
open Erdos983Intermediate.Stretch4

private theorem exists_pool_injection {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (hc : Fintype.card ι≤S.card) : ∃ f : ι→ℕ,Function.Injective f ∧ ∀ x,f x∈S := by
  classical
  let f : ι→S := fun x=>S.equivFin.symm (Fin.castLE hc (Fintype.equivFin ι x))
  refine ⟨fun x=>(f x).val,?_,fun x=>(f x).property⟩
  intro x y heq
  have H : f x=f y := Subtype.ext heq
  have J := S.equivFin.symm.injective H
  have K := congrArg (fun z : Fin S.card=>z.val) J
  exact (Fintype.equivFin ι).injective (Fin.ext K)

/-- Allocate the two terminal labels from the medium pool and all other labels
from the high pool, using disjoint injections. -/
theorem allocate_stretch4_labels {ι : Type*} [Fintype ι] {L : ℕ} (hL : 2≤L)
    (M H : Finset ℕ) (hMH : Disjoint M H)
    (hM : Fintype.card ι*2≤M.card) (hH : Fintype.card ι*(L-2)≤H.card) :
    ∃ v : ι×Fin L→ℕ, Function.Injective v ∧
      (∀ e,v (e,⟨0,by omega⟩)∈M) ∧ (∀ e,v (e,⟨L-1,by omega⟩)∈M) ∧
      (∀ z,z.2.val≠0→z.2.val≠L-1→v z∈H) := by
  classical
  have hM' : Fintype.card (ι×Fin 2)≤M.card := by rwa [Fintype.card_prod,Fintype.card_fin]
  obtain ⟨m,hm,hmM⟩ := exists_pool_injection (ι:=ι×Fin 2) M hM'
  have hH' : Fintype.card (ι×Fin (L-2))≤H.card := by rwa [Fintype.card_prod,Fintype.card_fin]
  obtain ⟨h,hh,hhH⟩ := exists_pool_injection (ι:=ι×Fin (L-2)) H hH'
  have hL0 : L-1≠0 := by omega
  let v : ι×Fin L→ℕ := fun z=>if hz:z.2.val=0 then m (z.1,0) else
    if hz':z.2.val=L-1 then m (z.1,1) else h (z.1,⟨z.2.val-1,by have := z.2.isLt; omega⟩)
  refine ⟨v,?_,?_,?_,?_⟩
  · intro x y heq
    by_cases hx0:x.2.val=0
    · by_cases hy0:y.2.val=0
      · have H : m (x.1,0)=m (y.1,0) := by simpa [v,hx0,hy0] using heq
        exact Prod.ext (congrArg (fun z : ι×Fin 2=>z.1) (hm H)) (Fin.ext (hx0.trans hy0.symm))
      · by_cases hyL:y.2.val=L-1
        · have H : m (x.1,0)=m (y.1,1) := by simpa [v,hx0,hy0,hyL,hL0] using heq
          have J := congrArg (fun z : ι×Fin 2=>z.2.val) (hm H)
          simp at J
        · let i : Fin (L-2) := ⟨y.2.val-1,by omega⟩
          have H : m (x.1,0)=h (y.1,i) := by simpa [v,hx0,hy0,hyL,i] using heq
          exact (disjoint_left.mp hMH (hmM (x.1,0)) (H.symm ▸ hhH (y.1,i))).elim
    · by_cases hxL:x.2.val=L-1
      · by_cases hy0:y.2.val=0
        · have H : m (x.1,1)=m (y.1,0) := by simpa [v,hx0,hxL,hy0,hL0] using heq
          have J := congrArg (fun z : ι×Fin 2=>z.2.val) (hm H)
          simp at J
        · by_cases hyL:y.2.val=L-1
          · have H : m (x.1,1)=m (y.1,1) := by simpa [v,hx0,hxL,hy0,hyL,hL0] using heq
            exact Prod.ext (congrArg (fun z : ι×Fin 2=>z.1) (hm H)) (Fin.ext (hxL.trans hyL.symm))
          · let i : Fin (L-2) := ⟨y.2.val-1,by omega⟩
            have H : m (x.1,1)=h (y.1,i) := by simpa [v,hx0,hxL,hy0,hyL,hL0,i] using heq
            exact (disjoint_left.mp hMH (hmM (x.1,1)) (H.symm ▸ hhH (y.1,i))).elim
      · let i : Fin (L-2) := ⟨x.2.val-1,by omega⟩
        by_cases hy0:y.2.val=0
        · have H : h (x.1,i)=m (y.1,0) := by simpa [v,hx0,hxL,hy0,i] using heq
          exact (disjoint_left.mp hMH (hmM (y.1,0)) (H ▸ hhH (x.1,i))).elim
        · by_cases hyL:y.2.val=L-1
          · have H : h (x.1,i)=m (y.1,1) := by simpa [v,hx0,hxL,hy0,hyL,hL0,i] using heq
            exact (disjoint_left.mp hMH (hmM (y.1,1)) (H ▸ hhH (x.1,i))).elim
          · let j : Fin (L-2) := ⟨y.2.val-1,by omega⟩
            have H : h (x.1,i)=h (y.1,j) := by simpa [v,hx0,hxL,hy0,hyL,i,j] using heq
            have J := congrArg (fun z : ι×Fin (L-2)=>z.2.val) (hh H)
            change x.2.val-1=y.2.val-1 at J
            exact Prod.ext (congrArg (fun z : ι×Fin (L-2)=>z.1) (hh H)) (Fin.ext (by omega))
  · intro e
    simpa [v] using hmM (e,0)
  · intro e
    have H : L-1≠0 := by omega
    simpa [v,H] using hmM (e,1)
  · intro z hz hz'
    simpa [v,hz,hz'] using hhH (z.1,⟨z.2.val-1,by have := z.2.isLt; omega⟩)
theorem stretch4_lower_of_sparse {n t L r p m u : ℕ} (ht:0<t) (hL:2≤L)
    (P M H : Finset ℕ) (F : Finset (Finset ℕ))
    (hP : P⊆n.primesLE) (hM : M⊆n.primesLE) (hH : H⊆n.primesLE)
    (hPM : Disjoint P M) (hPH : Disjoint P H) (hMH : Disjoint M H)
    (hPc : ∀ a∈P,a≤p) (hMc : ∀ a∈M,a≤m) (hHc : ∀ a∈H,a≤u)
    (_hpu : p≤u) (hmu : m≤u) (hprod0 : p*p*m≤n) (hprod1 : u*u≤n)
    (hF : ∀ e∈F,e⊆P ∧ e.card=4) (hFc : F.card=P.card+t)
    (hMsize : F.card*2≤M.card) (hHsize : F.card*(L-2)≤H.card)
    (hSparse : ∀ U⊆P,U.card≤r→(F.filter (fun e=>e⊆U)).card≤U.card) :
    L*r<f (n.primeCounting+t) n := by
  classical
  let ι : Type := ↥F
  have hc : Fintype.card ι=F.card := Fintype.card_coe _
  have htriple (e:ι) : ∃ a b c d : ℕ,a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧ e.val={a,b,c,d} :=
    Finset.card_eq_four.mp (hF e.val e.property).2
  choose a b c d hab hac had hbc hbd hcd heq using htriple
  have ha (e:ι) : a e∈P := (hF e.val e.property).1 (by rw [heq];simp)
  have hb (e:ι) : b e∈P := (hF e.val e.property).1 (by rw [heq];simp)
  have hc' (e:ι) : c e∈P := (hF e.val e.property).1 (by rw [heq];simp)
  have hd' (e:ι) : d e∈P := (hF e.val e.property).1 (by rw [heq];simp)
  obtain ⟨v,hv,hvM,hvM',hvH⟩ := allocate_stretch4_labels (ι:=ι) hL M H hMH (hc.symm ▸ hMsize) (hc.symm ▸ hHsize)
  have hvPool (z:ι×Fin L) : v z∈M∨v z∈H := by
    by_cases hz:z.2.val=0
    · left
      have H : z.2=⟨0,by omega⟩ := Fin.ext hz
      have Hv : (z.1,⟨0,by omega⟩) = z := Prod.ext rfl H.symm
      exact Hv ▸ hvM z.1
    · by_cases hz':z.2.val=L-1
      · left
        have Hv : (z.1,⟨L-1,by omega⟩) = z := Prod.ext rfl (Fin.ext hz'.symm)
        exact Hv ▸ hvM' z.1
      · exact Or.inr (hvH z hz hz')
  have hvn (z:ι×Fin L) : v z∈n.primesLE := by
    rcases hvPool z with H|H
    · exact hM H
    · exact hH H
  have hvP (z:ι×Fin L) : v z∉P := by
    intro H
    rcases hvPool z with J|J
    · exact disjoint_left.mp hPM H J
    · exact disjoint_left.mp hPH H J
  have hvu (z:ι×Fin L) : v z≤u := by
    rcases hvPool z with H|H
    · exact (hMc _ H).trans hmu
    · exact hHc _ H
  let s : ι×Fin (L+1)→Finset ℕ := fun z=>pathSupport a b c d v z.1 z.2
  have hs (z:ι×Fin (L+1)) : s z⊆n.primesLE ∧ 2≤(s z).card ∧ (∏ x∈s z,x)≤n := by
    refine ⟨?_,pathSupport_card_ge_two hL ha hb hc' hd' hab hcd hv hvP _ _,?_⟩
    · intro x hx
      rcases mem_union.mp hx with J|J
      · exact hP (pathLow_subset ha hb hc' hd' z.1 z.2 J)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp J
        exact hvn _
    · exact pathProduct_le hL ha hb hc' hd' hab hcd hv hvP
        (fun e=>hPc _ (ha e)) (fun e=>hPc _ (hb e)) (fun e=>hPc _ (hc' e)) (fun e=>hPc _ (hd' e))
        (fun e=>hMc _ (hvM e)) (fun e=>hMc _ (hvM' e)) hvu (by simpa [pow_two] using hprod0)
        (by simpa [pow_two] using hprod1) z.1 z.2
  apply stretched_product_lower ht (by omega : 0<L) P (fun e:ι=>e.val) v s hP
    (fun e=> (hF e.val e.property).1) hv hvP hvn hs
    (pathSupport_injective hL ha hb hc' hd' hv hvP)
  · intro e j hj
    have H := pathSupport_internal_right a b c d v e ⟨j.val-1,by omega⟩
    have heq : (⟨j.val-1+1,by omega⟩:Fin (L+1))=j := Fin.ext (by change j.val-1+1=j.val; omega)
    simpa only [s,heq] using H
  · intro e j hj
    exact pathSupport_internal_left a b c d v e ⟨j.val,hj⟩
  · intro e W he
    rw [heq]
    exact pathSupport_full_low (by omega : 0<L) a b c d v e he
  · exact hc.trans hFc
  · intro U hU hUr
    have H : ((univ : Finset ι).filter (fun e=>e.val⊆U)).image Subtype.val=F.filter (fun e=>e⊆U) := by
      ext e
      simp only [mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a.property,ha⟩
      · intro he
        exact ⟨⟨e,he.1⟩,he.2,rfl⟩
    have Hc := hSparse U hU hUr
    rw [←H,card_image_of_injective _ Subtype.val_injective] at Hc
    exact Hc

theorem stretch4_lower {n t L r p m u : ℕ} (ht:0<t) (hL:2≤L)
    (P M H : Finset ℕ)
    (hP : P⊆n.primesLE) (hM : M⊆n.primesLE) (hH : H⊆n.primesLE)
    (hPM : Disjoint P M) (hPH : Disjoint P H) (hMH : Disjoint M H)
    (hPc : ∀ a∈P,a≤p) (hMc : ∀ a∈M,a≤m) (hHc : ∀ a∈H,a≤u)
    (hpu : p≤u) (hmu : m≤u) (hprod0 : p*p*m≤n) (hprod1 : u*u≤n)
    (hN : 0<(P.powersetCard 4).card) (hT : t+P.card≤(P.powersetCard 4).card)
    (hMsize : (t+P.card)*2≤M.card) (hHsize : (t+P.card)*(L-2)≤H.card)
    (hB : (Real.exp 1)^2*(t+P.card:ℕ)*P.card*(r:ℝ)^2/
      ((Nat.factorial 4:ℝ)*(P.powersetCard 4).card)≤1/2) :
    L*r<f (n.primeCounting+t) n := by
  obtain ⟨F,hF,hFc,hSparse⟩ := hypergraph_sparse_subset P (P.powersetCard 4) 4 (t+P.card) r
    (fun e he=>mem_powersetCard.mp he) hN hT (hypergraph_bound_of_small (d:=4) hN (by norm_num) (by simpa using hB))
  exact stretch4_lower_of_sparse ht hL P M H F hP hM hH hPM hPH hMH hPc hMc hHc
    hpu hmu hprod0 hprod1 (fun e he=>mem_powersetCard.mp (hF he))
    (by omega) (by omega) (by rw [hFc]; exact hHsize) hSparse

#print axioms allocate_stretch4_labels
#print axioms stretch4_lower_of_sparse
#print axioms stretch4_lower

end Erdos983Intermediate.Growth
