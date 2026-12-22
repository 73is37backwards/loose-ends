module

public import problems.nathanson_rminimal_bases.lean.Collision
public import problems.nathanson_rminimal_bases.lean.AnchorHigh

@[expose] public section
open scoped BigOperators Classical
namespace NathansonRMinimal
noncomputable section
theorem collisions_list_count {k a r : ℕ} {D : Set ℕ} {lev : ℕ→ℕ}
    {groups : ℕ→Finset (Finset ℕ)}
    (hk:0<k) (hr:0<r) (hsep:LevelSep k D lev groups) (hEmpty:groups a=∅)
    (hg : ∀ ℓ G,G∈groups ℓ → G.card=k ∧ ∀ x∈G,lev x=ℓ)
    (hgr : ∀ ℓ,(groups ℓ).card≤r)
    (s : Fin (2*r)→Finset ℕ) (hS : ∀i,Rep k D (s i).val)
    (hsa : ∀i,∀ x∈s i,lev x=a)
    (hdisj : ∀i j,i≠j → Disjoint (s i) (s j)) :
    ∀ Δ:ℤ, Δ≠0 → ((Finset.univ.filter fun i =>
      ∃ t:List ℕ, t.length=k ∧ (∀x∈t,x∈D) ∧ (t.sum:ℤ)=Δ+((s i).val.toList.sum:ℤ)).card≤r) := by
  classical
  intro Δ hΔ
  let I : Finset (Fin (2*r)) := Finset.univ.filter fun i =>
      ∃ t:List ℕ, t.length=k ∧ (∀x∈t,x∈D) ∧ (t.sum:ℤ)=Δ+((s i).val.toList.sum:ℤ)
  have he (i:I) := (Finset.mem_filter.mp i.property).2
  let t (i:Fin (2*r)) : Multiset ℕ :=
    if hi:i∈I then ((Classical.choose (he ⟨i,hi⟩)):List ℕ) else 0
  have ht (i:Fin (2*r)) (hi:i∈I) :
      Rep k D (t i) ∧ ((t i).sum:ℤ)=((s i).val.sum:ℤ)+Δ := by
    have H := Classical.choose_spec (he ⟨i,hi⟩)
    have hlist : (s i).val.toList.sum = (s i).val.sum := by
      rw [← Multiset.sum_coe, Multiset.coe_toList]
    simp only [t, hi, dite_true, Rep, Multiset.coe_card, Multiset.mem_coe, Multiset.sum_coe]
    refine ⟨⟨H.1,H.2.1⟩,?_⟩
    refine H.2.2.trans ?_
    change Δ + ((s i).val.toList.sum:ℤ) = ((s i).val.sum:ℤ) + Δ
    rw [hlist,add_comm]
  exact collisions_le hk hr hsep hEmpty hg hgr I s t Δ hΔ (fun i _=>hS i)
    (fun i hi=>(ht i hi).1) (fun i _=>hsa i) (fun i _ j _ hne=>hdisj i j hne) (fun i hi=>(ht i hi).2)
theorem anchor_list_sum_injective {k a r : ℕ} {D : Set ℕ} {lev : ℕ→ℕ}
    {groups : ℕ→Finset (Finset ℕ)} (hk:0<k) (hsep:LevelSep k D lev groups) (hEmpty:groups a=∅)
    (s : Fin (2*r)→Finset ℕ) (hS : ∀i,Rep k D (s i).val)
    (hsa : ∀i,∀x∈s i,lev x=a) (hdisj : ∀i j,i≠j → Disjoint (s i) (s j)) :
    Function.Injective (fun i => (s i).val.toList.sum) := by
  intro i j he
  by_contra! hne
  apply anchor_sum_ne hk hsep hEmpty (hsa i) (hsa j) (hS i) (hS j) (hdisj i j hne)
  rw [← Multiset.coe_toList (s i).val, ← Multiset.coe_toList (s j).val, Multiset.sum_coe, Multiset.sum_coe]
  exact he
end
end NathansonRMinimal

