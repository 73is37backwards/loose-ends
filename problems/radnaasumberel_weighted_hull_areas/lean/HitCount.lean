module

public import problems.radnaasumberel_weighted_hull_areas.lean.HitBalance
public import Mathlib.Data.Finset.Powerset

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]
local instance hitCountLabelDecEq : DecidableEq ι := Classical.decEq ι

/-- Number of k-element subsets meeting each of the three colors. -/
def hitCount (r:ι→Fin 3) (k:ℕ) : ℕ :=
    ((Finset.univ:Finset ι).powersetCard k |>.filter (fun S=>(S.image r).card=3)).card

def fiberCount (r:ι→Fin 3) (j:Fin 3) : ℕ := ((Finset.univ:Finset ι).filter (fun i=>r i=j)).card

private lemma indicator_identity (T:Finset (Fin 3)) (hT:T.Nonempty) :
    (if T.card=3 then (1:ℤ) else 0)+(∑ j:Fin 3,if j∉T then (1:ℤ) else 0)=
      1+∑ j:Fin 3,if T⊆{j} then (1:ℤ) else 0 := by
  by_cases h0:(0:Fin 3)∈T <;> by_cases h1:(1:Fin 3)∈T <;> by_cases h2:(2:Fin 3)∈T
  · have H:T={0,1,2}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={0,1}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={0,2}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={0}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={1,2}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={1}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T={2}:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    rw [H]; decide
  · have H:T=∅:=by ext j; fin_cases j <;> simp [h0,h1,h2]
    exact False.elim (Finset.not_nonempty_empty (H ▸ hT))

private lemma count_subsets_in (U:Finset ι) (k:ℕ) :
    (∑ S ∈ (Finset.univ:Finset ι).powersetCard k, if S⊆U then (1:ℤ) else 0) = Nat.choose U.card k := by
  classical
  rw [← Finset.sum_filter]
  have he:((Finset.univ:Finset ι).powersetCard k).filter (fun S=>S⊆U)=U.powersetCard k := by
    ext S; simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
    tauto
  rw [he]; simp

private lemma missing_iff (r:ι→Fin 3) (S:Finset ι) (j:Fin 3) :
    j∉S.image r ↔ S⊆(Finset.univ:Finset ι).filter (fun i=>r i≠j) := by
  classical
  constructor
  · intro hn i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro H; exact hn (Finset.mem_image.mpr ⟨i,hi,H⟩)
  · intro h hn
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp (h hi)).2 he

private lemma only_iff (r:ι→Fin 3) (S:Finset ι) (j:Fin 3) :
    S.image r⊆{j} ↔ S⊆(Finset.univ:Finset ι).filter (fun i=>r i=j) := by
  classical
  constructor
  · intro hs i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton.mp (hs (Finset.mem_image.mpr ⟨i,hi,rfl⟩))⟩
  · intro hs t ht
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp ht
    exact Finset.mem_singleton.mpr (he.symm.trans ((Finset.mem_filter.mp (hs hi)).2))

lemma count_complement (r:ι→Fin 3) (j:Fin 3) :
    ((Finset.univ:Finset ι).filter (fun i=>r i≠j)).card=Fintype.card ι-fiberCount r j := by
  classical
  have H := (Finset.univ:Finset ι).card_filter_add_card_filter_not (fun i=>r i=j)
  change fiberCount r j+((Finset.univ:Finset ι).filter (fun i=>r i≠j)).card=(Finset.univ:Finset ι).card at H
  rw [Finset.card_univ] at H; omega

private lemma sum_missing (r:ι→Fin 3) (k:ℕ) (j:Fin 3) :
    (∑ S ∈ (Finset.univ:Finset ι).powersetCard k, if j∉S.image r then (1:ℤ) else 0)=
        Nat.choose (Fintype.card ι-fiberCount r j) k := by
  classical
  simp only [missing_iff]
  rw [count_subsets_in,count_complement]

private lemma sum_only (r:ι→Fin 3) (k:ℕ) (j:Fin 3) :
    (∑ S ∈ (Finset.univ:Finset ι).powersetCard k, if S.image r⊆{j} then (1:ℤ) else 0)=
        Nat.choose (fiberCount r j) k := by
  classical
  simp only [only_iff]
  exact count_subsets_in _ _

lemma fiberCount_sum (r:ι→Fin 3) : fiberCount r 0+fiberCount r 1+fiberCount r 2=Fintype.card ι := by
  classical
  have H:=Finset.sum_fiberwise_of_maps_to (s:=(Finset.univ:Finset ι)) (t:=(Finset.univ:Finset (Fin 3)))
      (g:=r) (fun i _=>Finset.mem_univ (r i)) (fun _=>1:ι→ℕ)
  simpa [fiberCount,Fin.sum_univ_three] using H

/-- Inclusion-exclusion, derived from the exact per-subset indicator identity. -/
theorem hitCount_formula (r:ι→Fin 3) (k:ℕ) (hk:0<k) :
    (hitCount r k:ℤ)=hitPoly (fiberCount r 0) (fiberCount r 1) (fiberCount r 2) k := by
  classical
  let U:= (Finset.univ:Finset ι).powersetCard k
  have H : (∑ S∈U, ((if (S.image r).card=3 then (1:ℤ) else 0)+(∑ j:Fin 3,if j∉S.image r then (1:ℤ) else 0))) =
      ∑ S∈U,(1+∑ j:Fin 3,if S.image r⊆{j} then (1:ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro S hS
    have hs : S.card=k := (Finset.mem_powersetCard.mp hS).2
    have hne:S.Nonempty:=Finset.card_pos.mp (by omega)
    exact indicator_identity _ (hne.image r)
  simp only [Finset.sum_add_distrib] at H
  have hh : (∑ S∈U,if (S.image r).card=3 then (1:ℤ) else 0)=(hitCount r k:ℤ) := by
    rw [← Finset.sum_filter]; simp [hitCount,U]
  have hm : (∑ S∈U,∑ j:Fin 3,if j∉S.image r then (1:ℤ) else 0)=
      ∑ j:Fin 3,(Nat.choose (Fintype.card ι-fiberCount r j) k:ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>sum_missing r k j)
  have ho : (∑ S∈U,∑ j:Fin 3,if S.image r⊆{j} then (1:ℤ) else 0)=
      ∑ j:Fin 3,(Nat.choose (fiberCount r j) k:ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _=>sum_only r k j)
  rw [hh,hm,ho] at H
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,Fin.sum_univ_three,U,Finset.card_powersetCard,Finset.card_univ] at H
  have hs:=fiberCount_sum r
  rw [show Fintype.card ι-fiberCount r 0=fiberCount r 1+fiberCount r 2 by omega,
    show Fintype.card ι-fiberCount r 1=fiberCount r 0+fiberCount r 2 by omega,
    show Fintype.card ι-fiberCount r 2=fiberCount r 0+fiberCount r 1 by omega] at H
  unfold hitPoly
  rw [hs]
  linarith

/-- All positive k-subsets, simultaneously, are maximally rainbow-covered by balanced groups. -/
theorem hitCount_le_balanced (n k:ℕ) (hk:0<k) (r:Fin n→Fin 3) :
    hitCount r k≤hitCount (balancedCluster n) k := by
  have H:=hitPoly_le_balanced (fiberCount r 0) (fiberCount r 1) (fiberCount r 2) k n hk (by simpa using fiberCount_sum r)
  have h0:fiberCount (balancedCluster n) 0=n/3:=cluster_card_zero n
  have h1:fiberCount (balancedCluster n) 1=(n+1)/3:=cluster_card_one n
  have h2:fiberCount (balancedCluster n) 2=(n+2)/3:=cluster_card_two n
  have HH:=hitCount_formula (balancedCluster n) k hk
  rw [h0,h1,h2] at HH
  rw [← hitCount_formula r k hk,← HH] at H
  exact_mod_cast H

/-- Fewer than three labels can never meet all three colors. -/
theorem hitCount_zero_lt_three (r:ι→Fin 3) (k:ℕ) (hk:k<3) : hitCount r k=0 := by
  classical
  unfold hitCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hh := (Finset.mem_filter.mp hS).2
  have H := Finset.card_image_le (s:=S) (f:=r)
  omega

/-- There are no k-subsets larger than the label set. -/
theorem hitCount_zero_gt_card (r:ι→Fin 3) (k:ℕ) (hk:Fintype.card ι<k) : hitCount r k=0 := by
  classical
  unfold hitCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have H := Finset.card_le_univ S
  omega

/-- Balanced groups maximize the number of hitting subsets even at size zero. -/
theorem hitCount_le_balanced_all (n k:ℕ) (r:Fin n→Fin 3) :
    hitCount r k≤hitCount (balancedCluster n) k := by
  by_cases hk:0<k
  · exact hitCount_le_balanced n k hk r
  · rw [hitCount_zero_lt_three r k (by omega)]
    exact Nat.zero_le _

/-- With all labels selected, exactly one subset hits the three balanced nonempty groups. -/
theorem hitCount_balanced_full (n:ℕ) (hn:3≤n) : hitCount (balancedCluster n) n=1 := by
  classical
  let r:=balancedCluster n
  have himg:(Finset.univ:Finset (Fin n)).image r=Finset.univ := by
    ext j; constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      obtain ⟨i,hi⟩:=balancedCluster_surjective n hn j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have he:((Finset.univ:Finset (Fin n)).powersetCard n).filter (fun S=>(S.image r).card=3) =
      {(Finset.univ:Finset (Fin n))} := by
    ext S; constructor
    · intro hs
      have H: S.card=n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
      exact Finset.mem_singleton.mpr (Finset.eq_univ_of_card S (by simpa using H))
    · intro hs; have H:=Finset.mem_singleton.mp hs; subst S
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp⟩,by simp [himg]⟩
  change (((Finset.univ:Finset (Fin n)).powersetCard n).filter (fun S=>(S.image r).card=3)).card=1
  rw [he,Finset.card_singleton]

#print axioms hitCount_le_balanced_all
#print axioms hitCount_balanced_full

#print axioms hitCount_formula
#print axioms hitCount_le_balanced
end Radnaasumberel
