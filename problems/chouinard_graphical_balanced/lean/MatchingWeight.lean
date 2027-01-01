module
public import problems.chouinard_graphical_balanced.lean.DesignWeight
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- The selected levels of the complement of a matching. -/
noncomputable def matchingLevels {n : ℕ} (q : ℕ) (D : Finset (Graph n)) (R : Graph n) : Finset ℕ :=
  (Icc 2 (q-1)).filter (fun r => ∃ F ∈ R.powersetCard r, designWeight D F = 1)

/-- Any two same-size subsets of a fixed matching are isomorphic. -/
theorem matching_subset_iso {n q : ℕ} (e : Fin q × Fin 2 ↪ Fin n)
    {F G : Graph n} (hF : F⊆univ.map (pairEdge e)) (hG : G⊆univ.map (pairEdge e))
    (hc : F.card=G.card) : ∃ p : Equiv.Perm (Fin n), relabel p F=G := by
  let A : Finset (Fin q) := univ.filter (fun i => pairEdge e i∈F)
  let B : Finset (Fin q) := univ.filter (fun i => pairEdge e i∈G)
  have he {H : Graph n} (h : H⊆univ.map (pairEdge e)) :
      (univ.filter (fun i => pairEdge e i∈H)).map (pairEdge e)=H := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp (h hx)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hA : A.map (pairEdge e)=F := he hF
  have hB : B.map (pairEdge e)=G := he hG
  have hAc : A.card=B.card := by rwa [←hA,←hB,card_map,card_map] at hc
  obtain ⟨p,hp⟩ := perm_same_card A B hAc
  refine ⟨pairPerm e p,?_⟩
  rw [←hA,←hB,relabel_eq_map,map_map,←hp,map_map]
  congr 1
  apply Function.Embedding.ext
  intro i
  exact edgePerm_pair e p i

/-- The indicator is constant on each cardinality level of a matching. -/
theorem matching_level_weight {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (e : Fin q × Fin 2 ↪ Fin n)
    {F G : Graph n} (hF : F⊆univ.map (pairEdge e)) (hG : G⊆univ.map (pairEdge e))
    (hc:F.card=G.card) : designWeight D F=designWeight D G := by
  obtain ⟨p,hp⟩ := matching_subset_iso e hF hG hc
  rw [←hp,weight_invariant des]

/-- All complement weights on a matching sum to the binomial coefficients of
its selected levels. The expression is an exact natural-number equality. -/
theorem matching_levels_count {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hq : t+q=n.choose 2) (hn:2*q≤n) :
    ∃ S : Finset ℕ, S⊆Icc 2 (q-1) ∧ lam=∑ r∈S,q.choose r := by
  let e := pairEmb hn
  let R : Graph n := univ.map (pairEdge e)
  let S := matchingLevels q D R
  have hR : R.card=q := by simp [R]
  have hS : S⊆Icc 2 (q-1) := filter_subset ..
  have hsum := weight_incidence des hq R hR
  have hdis : (↑(range (q+1)) : Set ℕ).PairwiseDisjoint (fun i => R.powersetCard i) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro F hi hj
    exact hne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have hlev (r : ℕ) (hr:r∈range (q+1)) :
      (∑ F∈R.powersetCard r, designWeight D F) = if r∈S then (q.choose r:ℝ) else 0 := by
    by_cases hrS : r∈S
    · simp only [hrS,ite_true]
      obtain ⟨F,hF,hone⟩ := (mem_filter.mp hrS).2
      have heq : ∀ G∈R.powersetCard r,designWeight D G=1 := by
        intro G hG
        rw [matching_level_weight des e (mem_powersetCard.mp hG).1 (mem_powersetCard.mp hF).1
          ((mem_powersetCard.mp hG).2.trans (mem_powersetCard.mp hF).2.symm),hone]
      rw [sum_congr rfl heq,sum_const,card_powersetCard,hR]
      simp
    · simp only [hrS,ite_false]
      apply sum_eq_zero
      intro F hF
      have hFc := (mem_powersetCard.mp hF).2
      by_cases h0 : r=0
      · rw [card_eq_zero.mp (hFc.trans h0)]; exact weight_empty des
      by_cases h1 : r=1
      · exact weight_singleton des F (hFc.trans h1)
      by_cases hbig : q≤r
      · exact weight_large des hq F (by omega)
      rcases weight_binary D F with hz|ho
      · exact hz
      · exact False.elim (hrS (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,F,hF,ho⟩))
  have hsum' : (∑ r ∈ range (q+1), if r∈S then (q.choose r:ℝ) else 0) = lam := by
    rw [powerset_card_biUnion,hR,sum_biUnion hdis] at hsum
    rwa [sum_congr rfl hlev] at hsum
  have hsub : S⊆range (q+1) := by
    intro r hr
    have := (mem_Icc.mp (hS hr)).2
    exact mem_range.mpr (by omega)
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,←Nat.cast_sum] at hsum'
  exact ⟨S,hS,by exact_mod_cast hsum'.symm⟩

/-- The only positive indices up to eight possible in a complement matching
row are λ=q (q≥3), or (q,λ)=(4,6). -/
theorem small_binomial_levels {q lam : ℕ} (S : Finset ℕ) (hS : S⊆Icc 2 (q-1))
    (hcount : lam=∑ r∈S,q.choose r) (hq : q≤8) (hlam : 0<lam) (hlam8 : lam≤8) :
    (3≤q ∧ lam=q) ∨ (q=4 ∧ lam=6) := by
  have hnon : S.Nonempty := by
    by_contra! h
    rw [h] at hcount
    simp at hcount
    omega
  have hallowed : ∀ r∈S, (q=4∧r=2) ∨ (3≤q∧r=q-1) := by
    intro r hr
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hS hr)
    have hb : q.choose r ≤ lam := by rw [hcount]; exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) hr
    have hb8 : q.choose r≤8 := hb.trans hlam8
    interval_cases q <;> interval_cases r <;> first | decide | (exfalso; revert hb8; decide)
  by_cases h : q=4 ∧ 2∈S
  · obtain ⟨hq4,h2⟩ := h
    have hn3 : 3∉S := by
      intro h3
      have hs : ({2,3} : Finset ℕ) ⊆ S := by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact h2
        · rw [mem_singleton.mp ha]; exact h3
      have hc : ∑ r∈({2,3} : Finset ℕ), q.choose r ≤ ∑r∈S,q.choose r :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>Nat.zero_le _)
      rw [←hcount,hq4] at hc
      change 10≤lam at hc
      omega
    have he : S={2} := by
      ext r
      constructor
      · intro hr
        rcases hallowed r hr with hh|hh
        · simp [hh.2]
        · exact False.elim (hn3 (by have he := hh.2; rw [hq4] at he; simpa [he] using hr))
      · intro hr; rw [mem_singleton.mp hr]; exact h2
    rw [he,hq4] at hcount
    change lam=6 at hcount
    exact Or.inr ⟨hq4,hcount⟩
  · have hs : ∀ r∈S, 3≤q ∧ r=q-1 := by
      intro r hr
      rcases hallowed r hr with hh|hh
      · exact False.elim (h ⟨hh.1,hh.2 ▸ hr⟩)
      · exact hh
    obtain ⟨r,hr⟩ := hnon
    have hq3 := (hs r hr).1
    have he : S={q-1} := by
      ext a
      constructor
      · intro ha; simp [(hs a ha).2]
      · intro ha; have haa := mem_singleton.mp ha; rw [haa,←(hs r hr).2]; exact hr
    rw [he,sum_singleton] at hcount
    have hq' : q-1+1=q := by omega
    have hc : q.choose (q-1)=q := by nth_rw 1 [←hq']; rw [Nat.choose_succ_self_right,hq']
    rw [hc] at hcount
    exact Or.inl ⟨hq3,by omega⟩

theorem matching_row_cases {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hq : t+q=n.choose 2) (hn:2*q≤n)
    (hq8:q≤8) (hlam:0<lam) (hlam8:lam≤8) : (3≤q ∧ lam=q) ∨ (q=4∧lam=6) := by
  obtain ⟨S,hS,hcount⟩ := matching_levels_count des hq hn
  exact small_binomial_levels S hS hcount hq8 hlam hlam8

end Chouinard
