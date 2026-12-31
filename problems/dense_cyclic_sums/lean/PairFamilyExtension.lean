module
public import problems.dense_cyclic_sums.lean.BalancedMarkedUnion
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset BigOperators

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- All distinct occurrences of ordered pairs in the catalogue have disjoint endpoints. -/
def PairFamilyDisjoint (Q : F→Finset (V×V)) : Prop :=
  ∀ i j p q, p∈Q i → q∈Q j → (i≠j ∨ p≠q) → Disjoint ({p.1,p.2}:Finset V) {q.1,q.2}

def occupiedPairs (Q : F→Finset (V×V)) : Finset V :=
  (univ : Finset F).biUnion (fun i => pairEndVertices (Q i))

omit [Fintype V] [DecidableEq F] in
theorem occupiedPairs_card (Q : F→Finset (V×V)) (t : ℕ) (hQ : ∀ i, (Q i).card≤t) :
    (occupiedPairs Q).card≤2*Fintype.card F*t := by
  have h1 (i : F) : (pairEndVertices (Q i)).card≤2*(Q i).card := by
    calc
      _ ≤ ∑ p∈Q i, ({p.1,p.2}:Finset V).card := Finset.card_biUnion_le
      _ ≤ ∑ _p∈Q i, 2 := by
        apply Finset.sum_le_sum
        intro p _
        exact Finset.card_insert_le _ _ |>.trans (by simp)
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ ∑ i : F, (pairEndVertices (Q i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : F, 2*t := Finset.sum_le_sum fun i _ => (h1 i).trans (Nat.mul_le_mul_left 2 (hQ i))
    _ = _ := by simp; ring

omit [Fintype V] [Fintype F] [DecidableEq F] in
/-- In a family with injective first and second projections, a forbidden
vertex excludes at most two ordered pairs. -/
theorem choose_pair_avoiding (P : Finset (V×V)) (B : Finset V)
    (h1 : (↑P : Set (V×V)).InjOn Prod.fst) (h2 : (↑P : Set (V×V)).InjOn Prod.snd)
    (hroom : 2*B.card<P.card) : ∃ p∈P, Disjoint ({p.1,p.2}:Finset V) B := by
  let A := P.filter (fun p => p.1∈B)
  let C := P.filter (fun p => p.2∈B)
  have hA : A.card≤B.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (Finset.mem_filter.mp (show p∈A from hp)).2
    · intro p hp q hq h
      exact h1 (Finset.mem_filter.mp (show p∈A from hp)).1 (Finset.mem_filter.mp (show q∈A from hq)).1 h
  have hC : C.card≤B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (Finset.mem_filter.mp (show p∈C from hp)).2
    · intro p hp q hq h
      exact h2 (Finset.mem_filter.mp (show p∈C from hp)).1 (Finset.mem_filter.mp (show q∈C from hq)).1 h
  have hu : (A∪C).card<P.card := by
    have H := Finset.card_union_le A C
    omega
  have hsub : ¬P⊆A∪C := fun hs => (not_le_of_gt hu) (Finset.card_le_card hs)
  obtain ⟨p,hp,hpc⟩ := Finset.not_subset.mp hsub
  refine ⟨p,hp,?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hB
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact hpc (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,hB⟩))
  · have hh := Finset.mem_singleton.mp hv
    exact hpc (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hh ▸ hB⟩))

/-- Extend all retained pair families to a common target, keeping every
previous pair and global endpoint-disjointness. This is the greedy room
calculation in source §7.3, proved by a finite maximality argument. -/
theorem extend_pair_families (P Q0 : F→Finset (V×V)) (t : ℕ)
    (h1 : ∀ i, (↑(P i) : Set (V×V)).InjOn Prod.fst)
    (h2 : ∀ i, (↑(P i) : Set (V×V)).InjOn Prod.snd)
    (hroom : ∀ i, 4*Fintype.card F*t < (P i).card)
    (h0 : ∀ i, Q0 i⊆P i) (h0card : ∀ i, (Q0 i).card≤t)
    (h0dis : PairFamilyDisjoint Q0) :
    ∃ Q : F→Finset (V×V), (∀ i, Q0 i⊆Q i ∧ Q i⊆P i ∧ (Q i).card=t) ∧ PairFamilyDisjoint Q := by
  classical
  let W := (univ : Finset (F→Finset (V×V))).filter (fun Q =>
    (∀ i, Q0 i⊆Q i ∧ Q i⊆P i ∧ (Q i).card≤t) ∧ PairFamilyDisjoint Q)
  have hW : W.Nonempty := ⟨Q0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨fun i=>⟨Subset.rfl,h0 i,h0card i⟩,h0dis⟩⟩⟩
  obtain ⟨Q,hQ,hmax⟩ := W.exists_max_image (fun Q => ∑ i : F, (Q i).card) hW
  have hgood := (Finset.mem_filter.mp hQ).2
  refine ⟨Q,fun i => ⟨(hgood.1 i).1,(hgood.1 i).2.1,?_⟩,hgood.2⟩
  by_contra hne
  have hlt : (Q i).card<t := lt_of_le_of_ne (hgood.1 i).2.2 hne
  let B := occupiedPairs Q
  have hB : B.card≤2*Fintype.card F*t := occupiedPairs_card Q t (fun j => (hgood.1 j).2.2)
  have hspace : 2*B.card<(P i).card := by
    have H := Nat.mul_le_mul_left 2 hB
    calc
      _ ≤ 4*Fintype.card F*t := by
        calc
          _ ≤ 2*(2*Fintype.card F*t) := H
          _ = _ := by ring
      _ < _ := hroom i
  obtain ⟨p,hp,hpB⟩ := choose_pair_avoiding (P i) B (h1 i) (h2 i) hspace
  have hpQ : ∀ j, p∉Q j := by
    intro j h
    have H : p.1∈B := Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨p,h,by simp⟩⟩
    exact Finset.disjoint_left.mp hpB (by simp) H
  let Q' := Function.update Q i (insert p (Q i))
  have hqi : Q' i = insert p (Q i) := by simp [Q']
  have hqj (j : F) (hj : j≠i) : Q' j=Q j := by simp [Q',hj]
  have h'good : ∀ j, Q0 j⊆Q' j ∧ Q' j⊆P j ∧ (Q' j).card≤t := by
    intro j
    by_cases hj : j=i
    · subst j
      rw [hqi]
      exact ⟨(hgood.1 i).1.trans (Finset.subset_insert _ _),Finset.insert_subset_iff.mpr ⟨hp,(hgood.1 i).2.1⟩,by rw [Finset.card_insert_of_notMem (hpQ i)]; omega⟩
    · rw [hqj j hj]
      exact hgood.1 j
  have hin (j : F) (q : V×V) (hq : q∈Q' j) : q∈Q j ∨ (j=i ∧ q=p) := by
    by_cases hj : j=i
    · subst j; rw [hqi] at hq; rcases Finset.mem_insert.mp hq with h|h; exact Or.inr ⟨rfl,h⟩; exact Or.inl h
    · rw [hqj j hj] at hq; exact Or.inl hq
  have h' : PairFamilyDisjoint Q' := by
    intro j k a b ha hb hne'
    rcases hin j a ha with ha0|⟨rfl,rfl⟩ <;> rcases hin k b hb with hb0|⟨rfl,rfl⟩
    · exact hgood.2 j k a b ha0 hb0 hne'
    · apply Finset.disjoint_of_subset_left _ hpB.symm
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨a,ha0,hv⟩⟩
    · apply Finset.disjoint_of_subset_right _ hpB
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨b,hb0,hv⟩⟩
    · exact False.elim (hne'.elim (fun h => h rfl) (fun h => h rfl))
  have hQ' : Q'∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'good,h'⟩
  have hm := hmax Q' hQ'
  have hsum : (∑ j : F, (Q' j).card)= (∑ j : F, (Q j).card)+1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hqi,Finset.card_insert_of_notMem (hpQ i)]
    have he : (∑ j∈(univ : Finset F).erase i,(Q' j).card)=∑ j∈(univ : Finset F).erase i,(Q j).card := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hqj j (Finset.ne_of_mem_erase hj)]
    rw [he]
    omega
  omega

omit [Fintype V] in
/-- Distinguish a prescribed subfamily inside a larger family by exactly u
flexible pairs. -/
theorem extend_flexible_pairs (Q0 Q : Finset (V×V)) (u : ℕ) (hsub : Q0⊆Q)
    (h0 : Q0.card≤u) (hu : u≤Q.card) : ∃ R, Q0⊆R ∧ R⊆Q ∧ R.card=u := by
  have h : u-Q0.card≤(Q\Q0).card := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq h
  refine ⟨Q0∪R,Finset.subset_union_left,Finset.union_subset hsub (hR.trans Finset.sdiff_subset),?_⟩
  rw [Finset.card_union_of_disjoint]
  · omega
  · exact (Finset.disjoint_sdiff.mono_right hR)

end DenseCyclicSums
