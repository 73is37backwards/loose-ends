module

public import problems.nathanson_rminimal_bases.lean.LevelBounds
public import problems.nathanson_rminimal_bases.lean.LabelDecompose

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def levelSet (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) : Finset ℕ :=
  univ.image (labelValue B G owner d)

def typeCSet (B G : ℕ) (owner : ι→Option α) (d : α→ℕ) (a : α) : Finset ℕ :=
  insert (labelValue B G owner d (Sum.inl a))
    ((dependentTags owner a).image (fun f => labelValue B G owner d (Sum.inr f)))

theorem count_diff_bound {s t : Multiset ℕ} (hS : s.card≤2*k) (hT : t.card≤2*k)
    (x : ℕ) : ((s.count x:ℤ)-(t.count x:ℤ)).natAbs≤2*k := by
  have Hs := (Multiset.count_le_card x s).trans hS
  have Ht := (Multiset.count_le_card x t).trans hT
  omega

omit [DecidableEq ι] in
theorem local_separation_of_decomp {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB:2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2:4*k≤B) (hB3:4*Fintype.card ι≤B+1)
    (hG:2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hG2:4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (s t : Multiset ℕ) (hs : s.card≤2*k) (ht : t.card≤2*k)
    (olds oldt : ℕ) (hos : olds≤2*k*M) (hot : oldt≤2*k*M)
    (hdecs : s.sum=olds+∑ x:TagLabel α ι,s.count (labelValue B G owner d x)*labelValue B G owner d x)
    (hdect : t.sum=oldt+∑ x:TagLabel α ι,t.count (labelValue B G owner d x)*labelValue B G owner d x)
    (heq : s.sum=t.sum) :
    (∑ x:TagLabel α ι,s.count (labelValue B G owner d x)) =
      (∑ x:TagLabel α ι,t.count (labelValue B G owner d x)) ∧
    (∀ f:ι,
      (s.count (labelValue B G owner d (Sum.inr f)):ℤ) -
      (t.count (labelValue B G owner d (Sum.inr f)):ℤ) =
      match owner f with
      | none => 0
      | some a =>
        (s.count (labelValue B G owner d (Sum.inl a)):ℤ) -
        (t.count (labelValue B G owner d (Sum.inl a)):ℤ)) := by
  classical
  let v := labelValue B G owner d
  let c : TagLabel α ι→ℤ := fun x => (s.count (v x):ℤ)-(t.count (v x):ℤ)
  have hc : ∀ x,(c x).natAbs≤2*k := fun x=>count_diff_bound hs ht (v x)
  have hOld : ((olds:ℤ)-(oldt:ℤ)).natAbs≤2*k*(M+L+1) := by
    have Hs' : olds≤2*k*(M+L+1) := hos.trans (Nat.mul_le_mul_left _ (by omega))
    have Ht' : oldt≤2*k*(M+L+1) := hot.trans (Nat.mul_le_mul_left _ (by omega))
    omega
  have hcZ : ∀ x, (v x:ℤ)=labelZ B G owner d x :=
    labelValue_pos_cast B G M L owner d hB3 hG2 hd
  have hEq : (∑ x,c x*labelZ B G owner d x) + ((olds:ℤ)-(oldt:ℤ)) =
      (0:ℤ)*levelCenter ι B G := by
    have Hs : (s.sum:ℤ)=(olds:ℤ)+∑ x:TagLabel α ι,(s.count (v x):ℤ)*(v x:ℤ) := by exact_mod_cast hdecs
    have Ht : (t.sum:ℤ)=(oldt:ℤ)+∑ x:TagLabel α ι,(t.count (v x):ℤ)*(v x:ℤ) := by exact_mod_cast hdect
    have He : (s.sum:ℤ)=t.sum := by exact_mod_cast heq
    simp only [c,←hcZ,sub_mul,sum_sub_distrib]
    linarith
  obtain ⟨Hc,Hf,_⟩ := bounded_label_relation owner d hB hB2 hG hd c
    ((olds:ℤ)-(oldt:ℤ)) 0 hc (by simp) hOld hEq
  constructor
  · have H : (∑ x:TagLabel α ι,(s.count (v x):ℤ)) =
      ∑ x:TagLabel α ι,(t.count (v x):ℤ) := by
      simp only [c,sum_sub_distrib] at Hc
      linarith
    exact_mod_cast H
  · intro f
    have H := Hf f
    unfold levelCoeff c at H
    exact sub_eq_zero.mp H

omit [DecidableEq ι] in
theorem target_of_decomp {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB:2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2:4*k≤B) (hB3:4*Fintype.card ι≤B+1)
    (hG:2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hG2:4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (hk : 1≤k) (s : Multiset ℕ) (hs : s.card=k)
    (olds a0 : ℕ) (hos : olds≤k*M) (ha0 : a0≤L)
    (hdec : s.sum=olds+∑ x:TagLabel α ι,s.count (labelValue B G owner d x)*labelValue B G owner d x)
    (heq : (s.sum:ℤ)+(a0:ℤ)=(k:ℤ)*levelCenter ι B G) :
    (∑ x:TagLabel α ι,s.count (labelValue B G owner d x))=k ∧
    (∀ f:ι,
      (s.count (labelValue B G owner d (Sum.inr f)):ℤ) =
      match owner f with
      | none=>0
      | some a=> (s.count (labelValue B G owner d (Sum.inl a)):ℤ)) ∧
    (olds:ℤ)+(a0:ℤ)=∑ a:α,
      (s.count (labelValue B G owner d (Sum.inl a)):ℤ)*(d a:ℤ) := by
  classical
  let v := labelValue B G owner d
  let c : TagLabel α ι→ℤ := fun x => (s.count (v x):ℤ)
  have hcount : ∀ x,s.count (v x)≤k := fun x => (Multiset.count_le_card _ _).trans hs.le
  have hc : ∀ x,(c x).natAbs≤2*k := by intro x; simp [c]; have := hcount x; omega
  have ho : ((olds:ℤ)+(a0:ℤ)).natAbs≤2*k*(M+L+1) := by
    have H : olds+a0≤k*(M+L+1) := by
      calc
        _ ≤ k*M+L := Nat.add_le_add hos ha0
        _ ≤ k*(M+L+1) := by
          have H1 := Nat.mul_le_mul_right L hk
          nlinarith
    rw [←Nat.cast_add,Int.natAbs_natCast]
    exact H.trans (Nat.mul_le_mul_right _ (by omega))
  have hcZ : ∀ x, (v x:ℤ)=labelZ B G owner d x :=
    labelValue_pos_cast B G M L owner d hB3 hG2 hd
  have hEq : (∑ x,c x*labelZ B G owner d x) + ((olds:ℤ)+(a0:ℤ)) =
      (k:ℤ)*levelCenter ι B G := by
    have Hs : (s.sum:ℤ)=(olds:ℤ)+∑ x:TagLabel α ι,(s.count (v x):ℤ)*(v x:ℤ) := by exact_mod_cast hdec
    simp only [c,←hcZ]
    linarith
  obtain ⟨Hc,Hf,Ho⟩ := bounded_label_relation owner d hB hB2 hG hd c
    ((olds:ℤ)+(a0:ℤ)) k hc (by simp; omega) ho hEq
  refine ⟨?_,?_,Ho⟩
  · change (∑ x:TagLabel α ι,s.count (v x))=k
    dsimp [c] at Hc
    exact_mod_cast Hc
  · intro f
    exact sub_eq_zero.mp (Hf f)

theorem local_separation {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB:2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2:4*k≤B) (hB3:4*Fintype.card ι≤B+1)
    (hG:2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hG2:4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (hv : Function.Injective (labelValue B G owner d))
    (D : Finset ℕ) (hD : ∀ x∈D,x≤M)
    (hdis : Disjoint D (levelSet B G owner d))
    (s t : Multiset ℕ) (hs : s.card≤2*k) (ht : t.card≤2*k)
    (hsD : ∀x∈s,x∈D∪levelSet B G owner d)
    (htD : ∀x∈t,x∈D∪levelSet B G owner d)
    (heq : s.sum=t.sum) :
    (s.filter (·∈levelSet B G owner d)).card =
      (t.filter (·∈levelSet B G owner d)).card ∧
    (∀ x∈levelSet B G owner d, t.count x<s.count x →
      ∃ a:α, x∈typeCSet B G owner d a ∧
        ∀ y∈typeCSet B G owner d a,t.count y<s.count y) := by
  classical
  let v := labelValue B G owner d
  obtain ⟨hsc,hsum⟩ := finite_label_decompose v hv D hdis s hsD
  obtain ⟨htc,htum⟩ := finite_label_decompose v hv D hdis t htD
  have holdS : (s.filter (·∈D)).sum≤2*k*M :=
    (old_sum_le_card_mul D M hD s).trans
      (Nat.mul_le_mul_right M ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hs))
  have holdT : (t.filter (·∈D)).sum≤2*k*M :=
    (old_sum_le_card_mul D M hD t).trans
      (Nat.mul_le_mul_right M ((Multiset.card_le_card (Multiset.filter_le _ _)).trans ht))
  obtain ⟨hcount,hcoeff⟩ := local_separation_of_decomp owner d hB hB2 hB3 hG hG2 hd
    s t hs ht _ _ holdS holdT hsum htum heq
  refine ⟨?_,?_⟩
  · change (s.filter (·∈univ.image v)).card=(t.filter (·∈univ.image v)).card
    rw [hsc,htc]
    exact hcount
  · intro x hx hgt
    change x∈univ.image v at hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    have Hgroup : ∀ a:α, t.count (v (Sum.inl a))<s.count (v (Sum.inl a)) →
        ∀ y∈typeCSet B G owner d a,t.count y<s.count y := by
      intro a ha y hy
      rcases mem_insert.mp hy with Hy|Hy
      · rwa [Hy]
      · obtain ⟨f,hf,rfl⟩ := mem_image.mp Hy
        have howner := (mem_filter.mp hf).2
        have He := hcoeff f
        rw [howner] at He
        change t.count (v (Sum.inr f))<s.count (v (Sum.inr f))
        change (s.count (v (Sum.inr f)):ℤ)-(t.count (v (Sum.inr f)):ℤ) =
          (s.count (v (Sum.inl a)):ℤ)-(t.count (v (Sum.inl a)):ℤ) at He
        omega
    cases l with
    | inl a =>
      exact ⟨a,mem_insert_self _ _,Hgroup a hgt⟩
    | inr f =>
      have He := hcoeff f
      cases howner : owner f with
      | none =>
        rw [howner] at He
        change (s.count (v (Sum.inr f)):ℤ)-(t.count (v (Sum.inr f)):ℤ)=0 at He
        omega
      | some a =>
        rw [howner] at He
        have ha : t.count (v (Sum.inl a))<s.count (v (Sum.inl a)) := by
          change (s.count (v (Sum.inr f)):ℤ)-(t.count (v (Sum.inr f)):ℤ) =
            (s.count (v (Sum.inl a)):ℤ)-(t.count (v (Sum.inl a)):ℤ) at He
          omega
        exact ⟨a,mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ f,howner⟩)),Hgroup a ha⟩

#print axioms local_separation
end
end NathansonRMinimal


