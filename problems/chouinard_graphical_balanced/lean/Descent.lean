module
public import problems.chouinard_graphical_balanced.lean.MixedDefs
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section
namespace Chouinard
open Finset

theorem choose_interior_ge {n d : ℕ} (h1 : 0<d) (h2 : d<n) : n≤n.choose d := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    by_cases h : d=1
    · simp [h]
    by_cases hn : d=n
    · simp [hn,Nat.choose_succ_self_right]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
    rw [Nat.choose_succ_succ]
    have h₁ := ih (d:=j) (by omega) (by omega)
    have h₂ := ih (d:=j.succ) (by omega) (by omega)
    omega

private def se (n : ℕ) : Edge n ↪ Edge (n+1) := edgeEmb (Fin.succEmb n)
private def star (n : ℕ) : Graph (n+1) := ((univ : Graph n).map (se n))ᶜ
private def liftGraph (n : ℕ) (B : Graph n) : Graph (n+1) := star n ∪ B.map (se n)

private theorem star_size (n : ℕ) : (star n).card=n := by
  unfold star
  rw [card_compl,card_map,card_univ,card_edge,card_edge]
  rw [show (n+1).choose 2=n.choose 2+n from by rw [Nat.choose_succ_succ]; simp; omega]
  omega

private theorem lift_disj (n : ℕ) (B : Graph n) : Disjoint (star n) (B.map (se n)) := by
  apply Finset.disjoint_left.mpr
  intro x hs hb
  exact (Finset.mem_compl.mp hs) ((map_subset_map.mpr (subset_univ B)) hb)

private theorem lift_size (n : ℕ) (B : Graph n) : (liftGraph n B).card=n+B.card := by
  rw [liftGraph,card_union_of_disjoint (lift_disj n B),star_size,card_map]

private theorem lift_sub (n : ℕ) (A B : Graph n) : liftGraph n A ⊆ liftGraph n B ↔ A⊆B := by
  constructor
  · intro h
    apply (map_subset_map (f:=se n)).mp
    intro x hx
    have hb := h (mem_union_right _ hx)
    rcases mem_union.mp hb with hs|hb
    · exact False.elim (Finset.disjoint_left.mp (lift_disj n A) hs hx)
    · exact hb
  · intro h
    exact union_subset_union (subset_refl _) (map_subset_map.mpr h)

private def liftEmb (n : ℕ) : Graph n ↪ Graph (n+1) := ⟨liftGraph n,fun a b h=>
  le_antisymm ((lift_sub n a b).mp h.le) ((lift_sub n b a).mp h.ge)⟩

private theorem lift_surj (n : ℕ) (B : Graph (n+1)) (h : star n ⊆ B) : ∃ A : Graph n, liftGraph n A=B := by
  let A := univ.filter (fun x : Edge n => se n x ∈ B)
  refine ⟨A,?_⟩
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact h hx
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ha).2
  · intro hx
    by_cases hs : x∈star n
    · exact mem_union_left _ hs
    · have hnot : x∈ (univ : Graph n).map (se n) := by simpa [star] using hs
      obtain ⟨a,_,rfl⟩ := mem_map.mp hnot
      exact mem_union_right _ (mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩)

private noncomputable def der (n : ℕ) (D : Finset (Graph (n+1))) : Finset (Graph n) :=
  univ.filter (fun A => liftGraph n A∈D)

private theorem der_count (n : ℕ) (D : Finset (Graph (n+1))) (T : Graph n) :
    (((der n D).filter (T⊆·)).map (liftEmb n)) = D.filter (liftGraph n T⊆·) := by
  ext B
  constructor
  · intro hb
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).2,(lift_sub n T A).mpr (mem_filter.mp ha).2⟩
  · intro hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    have ht : star n ⊆ B := (subset_union_left : star n ⊆ liftGraph n T).trans hs
    obtain ⟨A,rfl⟩ := lift_surj n B ht
    exact mem_map.mpr ⟨A,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,(lift_sub n T A).mp hs⟩,rfl⟩

private theorem lift_commute (n : ℕ) (p : Equiv.Perm (Fin n)) (B : Graph n) :
    liftGraph n (relabel p B) = relabel (p.viaFintypeEmbedding (Fin.succEmb n)) (liftGraph n B) := by
  let P := p.viaFintypeEmbedding (Fin.succEmb n)
  have he : (edgePerm p).toEmbedding.trans (se n) = (se n).trans (edgePerm P).toEmbedding := by
    apply Function.Embedding.ext
    intro e
    apply Subtype.ext
    change (e.val.map p.toEmbedding).map (Fin.succEmb n) =
      (e.val.map (Fin.succEmb n)).map P.toEmbedding
    rw [map_map,map_map]
    congr 1
    ext x
    exact congrArg Fin.val (Equiv.Perm.viaFintypeEmbedding_apply_image p (Fin.succEmb n) x).symm
  have hm (G : Graph n) : (G.map (edgePerm p).toEmbedding).map (se n) =
      (G.map (se n)).map (edgePerm P).toEmbedding := by
    rw [map_map,map_map,he]
  have hstar : (star n).map (edgePerm P).toEmbedding = star n := by
    unfold star
    rw [map_complement, ←hm, map_univ_equiv]
  change liftGraph n (relabel p B) = relabel P (liftGraph n B)
  rw [relabel_eq_map,relabel_eq_map,liftGraph,liftGraph,map_union,hstar,hm]

private theorem full_level_bound {α : Type*} [DecidableEq α] [Fintype α]
    (D : Finset (Finset α)) (t lam k : ℕ)
    (hstr : ∀ T : Finset α,T.card=t→(D.filter (T⊆·)).card=lam)
    (hfull : ∀ B : Finset α,B.card=k→ B∈D)
    (htk : t<k) (hkN : k<Fintype.card α) : Fintype.card α - t ≤ lam := by
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq (s:=(univ : Finset α)) (by simp; omega : t≤ (univ : Finset α).card)
  have hsub : ((univ : Finset α).powersetCard k).filter (T⊆·) ⊆ D.filter (T⊆·) := by
    intro B hB
    obtain ⟨hB,hT⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hfull B (mem_powersetCard.mp hB).2,hT⟩
  have hc := card_le_card hsub
  rw [hstr T ht, card_filter_powersetCard_subset T univ k (subset_univ _) (by omega),ht,card_univ] at hc
  exact (choose_interior_ge (n:=Fintype.card α-t) (d:=k-t) (by omega) (by omega)).trans hc

/-- A full-star derivation either exhibits a complete level (forcing q≤lambda),
    or leaves a nontrivial design on one fewer vertex at the same codimension. -/
theorem descend_once {n t lam : ℕ} {D : Finset (Graph (n+1))}
    (hD : NontrivialGraphicalDesign (n+1) t lam D) (ht : n+1<t) :
    (n+1).choose 2-t ≤ lam ∨ ∃ D' : Finset (Graph n),
      NontrivialGraphicalDesign n (t-n) lam D' := by
  classical
  let D' := der n D
  have hN : (n+1).choose 2 = n.choose 2+n := by rw [Nat.choose_succ_succ]; simp; omega
  have hs : ∀ T : Graph n, T.card=t-n → (D'.filter (T⊆·)).card=lam := by
    intro T ht'
    rw [←card_map (f:=liftEmb n), show (D'.filter (T⊆·)).map (liftEmb n) = _ from der_count n D T]
    apply hD.strength
    rw [lift_size,ht']
    omega
  have hb : ∀ B ∈ D', t-n<B.card ∧ B.card<n.choose 2 := by
    intro B hB
    have hl := hD.blockSize (liftGraph n B) (mem_filter.mp hB).2
    rw [lift_size,hN] at hl
    omega
  by_cases hfull : ∃ k, (t-n)<k ∧ k<n.choose 2 ∧ ∀ B : Graph n, B.card=k→B∈D'
  · obtain ⟨k,hk,hkN,hf⟩ := hfull
    left
    have hh := full_level_bound D' (t-n) lam k hs hf hk (by simpa [card_edge] using hkN)
    rw [card_edge] at hh
    omega
  · right
    refine ⟨D',hs,hb,?_,?_⟩
    · intro B hB
      by_contra! hcon
      exact hfull ⟨B.card,(hb B hB).1,(hb B hB).2,fun C hC => hcon C hC⟩
    · intro p B
      simp only [D',der,mem_filter,mem_univ,true_and]
      rw [lift_commute]
      exact hD.invariant _ _

/-- Either a complete level occurs or one reaches the range t≤n. -/
theorem descent {n t lam : ℕ} {D : Finset (Graph n)}
    (hD : NontrivialGraphicalDesign n t lam D) (ht : 2≤t) :
    n.choose 2-t ≤ lam ∨ ∃ m s : ℕ, ∃ E : Finset (Graph m),
      NontrivialGraphicalDesign m s lam E ∧ 2≤s ∧ s≤m ∧ n.choose 2-t=m.choose 2-s := by
  induction n generalizing t with
  | zero => left; simp
  | succ n ih =>
    by_cases h : t≤n+1
    · exact Or.inr ⟨n+1,t,D,hD,ht,h,rfl⟩
    · rcases descend_once hD (by omega) with hh|⟨E,hE⟩
      · exact Or.inl hh
      · have he : (n+1).choose 2-t = n.choose 2-(t-n) := by
          rw [show (n+1).choose 2 = n.choose 2+n from by rw [Nat.choose_succ_succ]; simp; omega]
          omega
        rw [he]
        exact ih (t:=t-n) hE (by omega)

end Chouinard
