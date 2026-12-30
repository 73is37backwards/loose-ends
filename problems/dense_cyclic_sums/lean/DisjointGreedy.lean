module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

/-- More pairwise vertex-disjoint candidates than forbidden vertices
guarantee a candidate avoiding every forbidden vertex. -/
theorem choose_disjoint_candidate (F : Finset Q) (support : Q→Finset V) (S : Finset V)
    (hpair : ∀ a∈F, ∀ b∈F, a≠b→Disjoint (support a) (support b))
    (hcard : S.card<F.card) :
    ∃ a∈F, Disjoint (support a) S := by
  classical
  by_contra hn
  have H : ∀ a : F, ∃ v, v∈support a.1 ∧ v∈S := by
    intro a
    apply Finset.not_disjoint_iff.mp
    intro hd
    exact hn ⟨a.1,a.2,hd⟩
  choose f hf using H
  let f' : F→S := fun a => ⟨f a,(hf a).2⟩
  have hf' : Function.Injective f' := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have H' := Finset.disjoint_left.mp (hpair a.1 a.2 b.1 b.2 hne)
    have h : f a=f b := congrArg Subtype.val hab
    exact H' (hf a).1 (h ▸ (hf b).1)
  have hc := Fintype.card_le_of_injective f' hf'
  have hc' : F.card≤S.card := by simpa only [Fintype.card_coe] using hc
  exact not_le_of_gt hcard hc'

/-- The vertices already occupied by a finite history of choices. -/
def occupied (support : Q→Finset V) (l : List Q) : Finset V :=
  l.toFinset.biUnion support

theorem occupied_card_le (support : Q→Finset V) (N : ℕ)
    (hb : ∀ q, (support q).card≤N) (l : List Q) :
    (occupied support l).card≤l.length*N := by
  unfold occupied
  calc
    _ ≤ ∑ q∈l.toFinset,(support q).card := Finset.card_biUnion_le
    _ ≤ ∑ q∈l.toFinset,N := Finset.sum_le_sum (fun q _ => hb q)
    _ = l.toFinset.card*N := by simp
    _ ≤ l.length*N := Nat.mul_le_mul_right _ (List.toFinset_card_le l)

/-- A valid history chooses the required form after each earlier choice
and never reuses any physical vertex. This allows the form itself to
depend on previously selected replacement pairs, as in §6.5. -/
inductive DisjointHistory (support : Q→Finset V) (S : Finset V)
    (family : List Q→Finset Q) : List Q→Prop where
  | nil : DisjointHistory support S family []
  | snoc (l : List Q) (q : Q) :
      DisjointHistory support S family l →
      q∈family l →
      Disjoint (support q) (S∪occupied support l) →
      DisjointHistory support S family (l++[q])

theorem disjoint_history_exists (support : Q→Finset V) (S : Finset V)
    (family : List Q→Finset Q) (N m : ℕ)
    (hb : ∀ q, (support q).card≤N)
    (hf : ∀ l, l.length<m →
      ∀ a∈family l, ∀ b∈family l, a≠b→Disjoint (support a) (support b))
    (hcard : ∀ l, l.length<m → S.card+N*m<(family l).card) :
    ∃ l, l.length=m ∧ DisjointHistory support S family l := by
  have H : ∀ j≤m, ∃ l, l.length=j ∧ DisjointHistory support S family l := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨[],rfl,.nil⟩
    | succ j ih =>
        intro hj
        have hj' : j≤m := by omega
        obtain ⟨l,hl,hlD⟩ := ih hj'
        have hlt : l.length<m := by omega
        have hO := occupied_card_le support N hb l
        have hSC := Finset.card_union_le S (occupied support l)
        have hmul : l.length*N≤N*m := by
          calc
            _ ≤ m*N := Nat.mul_le_mul_right _ hlt.le
            _ = N*m := Nat.mul_comm _ _
        have hh : (S∪occupied support l).card < (family l).card :=
          lt_of_le_of_lt (by omega) (hcard l hlt)
        obtain ⟨q,hq,hqD⟩ := choose_disjoint_candidate (family l) support
          (S∪occupied support l) (hf l hlt) hh
        exact ⟨l++[q],by simp [hl],.snoc l q hlD hq hqD⟩
  exact H m le_rfl

theorem DisjointHistory.avoids {support : Q→Finset V} {S : Finset V}
    {family : List Q→Finset Q} {l : List Q}
    (h : DisjointHistory support S family l) :
    ∀ q∈l, Disjoint (support q) S := by
  induction h with
  | nil => simp
  | snoc l q _ _ hd ih =>
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact ih a ha
      · have : a=q := by simpa using ha
        subst a
        exact (Finset.disjoint_union_right.mp hd).1

theorem DisjointHistory.pairwise {support : Q→Finset V} {S : Finset V}
    {family : List Q→Finset Q} {l : List Q}
    (h : DisjointHistory support S family l) :
    List.Pairwise (fun a b => Disjoint (support a) (support b)) l := by
  induction h with
  | nil => simp
  | snoc l q _ _ hd ih =>
      rw [List.pairwise_append]
      refine ⟨ih,List.pairwise_singleton _ _,?_⟩
      intro a ha b hb
      have : b=q := by simpa using hb
      subst b
      have hD := (Finset.disjoint_union_right.mp hd).2
      rw [Finset.disjoint_left] at hD ⊢
      intro x hx hx'
      exact hD hx' (Finset.mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr ha,hx⟩)

theorem DisjointHistory.step {support : Q→Finset V} {S : Finset V}
    {family : List Q→Finset Q} {l : List Q}
    (h : DisjointHistory support S family l) (i : ℕ) (hi : i<l.length) :
    l[i] ∈ family (l.take i) := by
  induction h with
  | nil => simp at hi
  | snoc l q _ hq _ ih =>
      rw [List.getElem_append]
      by_cases hlt : i<l.length
      · simp only [hlt,dite_eq_left]
        rw [List.take_append_of_le_length hlt.le]
        exact ih hlt
      · have hle : i≤l.length := by simpa using hi
        have he : i=l.length := by omega
        subst i
        simpa using hq

variable {A : Type*} [DecidableEq A]

/-- Fixed-form disjoint selection indexed by a finite set. For §6.5,
all activated forms are fixed first; after assigning their replacement
pairs all base forms are fixed, so two uses suffice. -/
theorem disjoint_indexed_choice [Nonempty Q] (s : Finset A) (family : A→Finset Q)
    (support : Q→Finset V) (ban : Finset V) (N : ℕ)
    (hSize : ∀ a∈s, ∀ q∈family a,(support q).card≤N)
    (hPair : ∀ a∈s, ∀ q∈family a, ∀ r∈family a,q≠r→Disjoint (support q) (support r))
    (hCard : ∀ a∈s,ban.card+s.card*N<(family a).card) :
    ∃ f : A→Q, (∀ a∈s,f a∈family a) ∧
      (∀ a∈s,Disjoint (support (f a)) ban) ∧
      (∀ a∈s,∀ b∈s,a≠b→Disjoint (support (f a)) (support (f b))) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice inferInstance,by simp,by simp,by simp⟩
  | @insert a s ha ih =>
      have hs : ∀ i∈s, ban.card+s.card*N<(family i).card := by
        intro i hi
        have H := hCard i (Finset.mem_insert_of_mem hi)
        rw [Finset.card_insert_of_notMem ha] at H
        exact lt_of_le_of_lt (by gcongr; omega) H
      obtain ⟨f,hf,hfb,hfd⟩ := ih
        (fun i hi => hSize i (Finset.mem_insert_of_mem hi))
        (fun i hi => hPair i (Finset.mem_insert_of_mem hi)) hs
      let S := s.biUnion (fun i => support (f i))
      have hS : S.card ≤ s.card*N := by
        calc
          _ ≤ ∑ i∈s,(support (f i)).card := Finset.card_biUnion_le
          _ ≤ ∑ i∈s,N := Finset.sum_le_sum (fun i hi => hSize i (Finset.mem_insert_of_mem hi) _ (hf i hi))
          _ = s.card*N := by simp
      have hb : (ban∪S).card < (family a).card := by
        have h0 := Finset.card_union_le ban S
        have h1 := hCard a (Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem ha] at h1
        have hm : s.card*N ≤ (s.card+1)*N := Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact lt_of_le_of_lt (by omega) h1
      obtain ⟨q,hq,hqD⟩ := choose_disjoint_candidate (family a) support (ban∪S)
        (hPair a (Finset.mem_insert_self _ _)) hb
      let f' := Function.update f a q
      have hfa : f' a=q := Function.update_self _ _ _
      have hfs : ∀ i∈s,f' i=f i := by
        intro i hi
        have hne : i≠a := by intro he; subst i; exact ha hi
        exact Function.update_of_ne hne _ _
      have hqban := (Finset.disjoint_union_right.mp hqD).1
      have hqS := (Finset.disjoint_union_right.mp hqD).2
      have hqf : ∀ i∈s,Disjoint (support q) (support (f i)) := by
        intro i hi
        rw [Finset.disjoint_left] at hqS ⊢
        intro x hx hx'
        exact hqS hx (Finset.mem_biUnion.mpr ⟨i,hi,hx'⟩)
      refine ⟨f',?_,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rwa [hfa]
        · rw [hfs i hi]; exact hf i hi
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · rwa [hfa]
        · rw [hfs i hi]; exact hfb i hi
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hei|hi'
        · subst i
          rcases Finset.mem_insert.mp hj with hej|hj'
          · subst j; contradiction
          · rw [hfa,hfs j hj']; exact hqf j hj'
        · rcases Finset.mem_insert.mp hj with hej|hj'
          · subst j
            rw [hfa,hfs i hi']; exact (hqf i hi').symm
          · rw [hfs i hi',hfs j hj']; exact hfd i hi' j hj' hij

end DenseCyclicSums
