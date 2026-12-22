module

public import problems.nathanson_rminimal_bases.lean.LocalSep

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

theorem complete_group_of_target {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB:2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2:4*k≤B) (hB3:4*Fintype.card ι≤B+1)
    (hG:2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hG2:4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (hk : 1≤k) (hv : Function.Injective (labelValue B G owner d))
    (hgroup : ∀ a,(typeCSet B G owner d a).card=k)
    (hsumG : ∀ a, ((typeCSet B G owner d a).val.sum:ℤ) =
      (k:ℤ)*levelCenter ι B G - (d a:ℤ))
    (D : Finset ℕ) (hD : ∀ x∈D,x≤M)
    (hdis : Disjoint D (levelSet B G owner d))
    (s : Multiset ℕ) (hs : s.card=k)
    (hsD : ∀x∈s,x∈D∪levelSet B G owner d)
    (a0 : ℕ) (ha0:a0≤L)
    (heq : (s.sum:ℤ)+(a0:ℤ)=(k:ℤ)*levelCenter ι B G) :
    ∃ a:α, s=(typeCSet B G owner d a).val ∧ d a=a0 := by
  classical
  let v := labelValue B G owner d
  obtain ⟨hsc,hsum⟩ := finite_label_decompose v hv D hdis s hsD
  have hold : (s.filter (·∈D)).sum≤k*M :=
    (old_sum_le_card_mul D M hD s).trans
      (Nat.mul_le_mul_right M ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hs.le))
  obtain ⟨hcount,hcoeff,_⟩ := target_of_decomp owner d hB hB2 hB3 hG hG2 hd
    hk s hs _ a0 hold ha0 hsum heq
  have ha : ∃ a:α,0<s.count (v (Sum.inl a)) := by
    by_contra hn
    push Not at hn
    have hz : ∀ x:TagLabel α ι,s.count (v x)=0 := by
      intro x
      cases x with
      | inl a => exact Nat.eq_zero_of_le_zero (hn a)
      | inr f =>
        have H := hcoeff f
        cases hh : owner f with
        | none =>
          rw [hh] at H
          change (s.count (v (Sum.inr f)):ℤ)=0 at H
          exact_mod_cast H
        | some a =>
          rw [hh] at H
          have ha : s.count (v (Sum.inl a))=0 := Nat.eq_zero_of_le_zero (hn a)
          exact_mod_cast (show (s.count (v (Sum.inr f)):ℤ)=0 by simpa [v,ha] using H)
    have Hzero : (∑ x:TagLabel α ι,s.count (v x))=0 := sum_eq_zero (fun x _=>hz x)
    change (∑ x:TagLabel α ι,s.count (v x))=k at hcount
    omega
  obtain ⟨a,ha⟩ := ha
  have hsub : (typeCSet B G owner d a).val ⊆ s := by
    intro x hx
    change x∈typeCSet B G owner d a at hx
    rcases mem_insert.mp hx with hx|hx
    · subst x
      exact Multiset.count_pos.mp ha
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      have hh := (mem_filter.mp hf).2
      have H := hcoeff f
      rw [hh] at H
      have Hpos : 0<s.count (v (Sum.inr f)) := by
        change (s.count (v (Sum.inr f)):ℤ)=(s.count (v (Sum.inl a)):ℤ) at H
        omega
      exact Multiset.count_pos.mp Hpos
  have hle : (typeCSet B G owner d a).val ≤ s := Finset.val_le_iff_val_subset.mpr hsub
  have he : s=(typeCSet B G owner d a).val := (Multiset.eq_of_le_of_card_le hle (by simp [hs,hgroup])).symm
  refine ⟨a,he,?_⟩
  rw [he,hsumG] at heq
  exact_mod_cast (show (d a:ℤ)=a0 by linarith)

theorem independent_group_unique {B G M L k : ℕ}
    (owner : ι→Option α) (d : α→ℕ)
    (hB:2*k*(Fintype.card (TagLabel α ι)+1)≤B)
    (hB2:4*k≤B) (hB3:4*Fintype.card ι≤B+1)
    (hG:2*k*(M+L+1)*(Fintype.card α+1)≤G)
    (hG2:4*(M+L+1)≤G+1) (hd : ∀ a,d a≤M)
    (hk : 1≤k) (hv : Function.Injective (labelValue B G owner d))
    (D : Finset ℕ) (hD : ∀ x∈D,x≤M)
    (hdis : Disjoint D (levelSet B G owner d))
    (J : Finset ι) (hJowner : ∀ f∈J,owner f=none)
    (u : ℕ) (hu : u∈D)
    (hJcard : J.card=k-1)
    (s : Multiset ℕ) (hs : s.card=k)
    (hsD : ∀x∈s,x∈D∪levelSet B G owner d)
    (heq : s.sum=((J.image (fun f=>labelValue B G owner d (Sum.inr f))).val + {u}).sum) :
    s=(J.image (fun f=>labelValue B G owner d (Sum.inr f))).val + {u} := by
  classical
  let v := labelValue B G owner d
  let Q := J.image (fun f=>v (Sum.inr f))
  let t : Multiset ℕ := Q.val+{u}
  have hQcard : Q.card=k-1 := by
    rw [show Q.card=J.card from Finset.card_image_of_injective _ (fun x y h=>Sum.inr.inj (hv h))]
    exact hJcard
  have ht : t.card=k := by simp [t,hQcard]; omega
  have htD : ∀ x∈t,x∈D∪levelSet B G owner d := by
    intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hx|hx
    · apply mem_union.mpr
      right
      obtain ⟨f,_,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_univ (Sum.inr f))
    · have hxu : x=u := Multiset.mem_singleton.mp hx
      exact mem_union.mpr (Or.inl (hxu.symm ▸ hu))
  obtain ⟨hsc,hsum⟩ := finite_label_decompose v hv D hdis s hsD
  obtain ⟨htc,htum⟩ := finite_label_decompose v hv D hdis t htD
  have holdS : (s.filter (·∈D)).sum≤2*k*M :=
    (old_sum_le_card_mul D M hD s).trans
      (Nat.mul_le_mul_right M ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (by omega : s.card≤2*k)))
  have holdT : (t.filter (·∈D)).sum≤2*k*M :=
    (old_sum_le_card_mul D M hD t).trans
      (Nat.mul_le_mul_right M ((Multiset.card_le_card (Multiset.filter_le _ _)).trans (by omega : t.card≤2*k)))
  obtain ⟨_,hcoeff⟩ := local_separation_of_decomp owner d hB hB2 hB3 hG hG2 hd
    s t (by omega) (by omega) _ _ holdS holdT hsum htum heq
  have hsub : Q.val⊆s := by
    intro x hx
    change x∈Q at hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    have Hc := hcoeff f
    rw [hJowner f hf] at Hc
    have Ht : v (Sum.inr f) ∈ t := by
      exact Multiset.mem_add.mpr (Or.inl (show v (Sum.inr f)∈Q.val from
        by change v (Sum.inr f)∈Q; exact mem_image_of_mem _ hf))
    have Hpos := Multiset.count_pos.mpr Ht
    change (s.count (v (Sum.inr f)):ℤ)-(t.count (v (Sum.inr f)):ℤ)=0 at Hc
    exact Multiset.count_pos.mp (by omega)
  have hle : Q.val≤s := Finset.val_le_iff_val_subset.mpr hsub
  have hrem : (s-Q.val).card=1 := by
    rw [Multiset.card_sub hle,hs]
    change k-Q.card=1
    omega
  obtain ⟨w,hw⟩ := Multiset.card_eq_one.mp hrem
  have hs' : s=Q.val+{w} := by
    have H := Multiset.sub_add_cancel hle
    rw [hw,add_comm] at H
    exact H.symm
  change s.sum=t.sum at heq
  rw [hs'] at heq
  simp [t] at heq
  rw [hs',heq]

#print axioms complete_group_of_target
#print axioms independent_group_unique
end
end NathansonRMinimal

