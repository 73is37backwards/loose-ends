module
public import problems.erdos_nathanson_minimal_representations.lean.Stage
public import Mathlib.Data.Multiset.Sort
@[expose] public section
namespace MinimalBasis

def SortedRep (A : Set ℕ) (h n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≤ ·) ∧ l.length = h ∧ l.sum = n ∧ ∀ x ∈ l, x ∈ A

def AtLeastSorted (A : Set ℕ) (h n k : ℕ) : Prop :=
  ∃ S : Finset (List ℕ), k ≤ S.card ∧ ∀ l ∈ S, SortedRep A h n l

def AsymptoticBasis (A : Set ℕ) (h : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ l, SortedRep A h n l

def IsMinimalBasis (A : Set ℕ) (h : ℕ) : Prop :=
  AsymptoticBasis A h ∧ ∀ B : Set ℕ, B ⊂ A → ¬ AsymptoticBasis B h

def sortedEmbedding : Multiset ℕ ↪ List ℕ where
  toFun := fun s => s.sort (· ≤ ·)
  inj' := by
    intro x y heq
    have hc := congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq
    simpa [Multiset.sort_eq] using hc

theorem Rep.sorted {A : Set ℕ} {h n : ℕ} {s : Multiset ℕ}
    (hs : Rep A h n s) : SortedRep A h n (sortedEmbedding s) := by
  change SortedRep A h n (s.sort (· ≤ ·))
  refine ⟨Multiset.pairwise_sort _ _, by simpa using hs.1, ?_, ?_⟩
  · have hc : ((s.sort (· ≤ ·)) : Multiset ℕ) = s := Multiset.sort_eq _ _
    have hs' := congrArg Multiset.sum hc
    exact hs'.trans hs.2.1
  · intro x hx
    exact hs.2.2 x ((Multiset.mem_sort _).mp hx)

theorem SortedRep.toMultiset {A : Set ℕ} {h n : ℕ} {l : List ℕ}
    (hl : SortedRep A h n l) : Rep A h n (l : Multiset ℕ) := by
  exact ⟨hl.2.1, hl.2.2.1, hl.2.2.2⟩

theorem AtLeastReps.sorted {A : Set ℕ} {h n k : ℕ}
    (hs : AtLeastReps A h n k) : AtLeastSorted A h n k := by
  obtain ⟨S,hS,hR⟩ := hs
  refine ⟨S.map sortedEmbedding, by simpa using hS, ?_⟩
  intro l hl
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hl
  exact (hR s hs).sorted

theorem exists_literal_from_extension (h : ℕ) (H : ExtensionProperty h) :
    ∃ A : Set ℕ, IsMinimalBasis A h ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, AtLeastSorted A h n k := by
  obtain ⟨A,hm,he⟩ := exists_from_extension h H
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · obtain ⟨N,hN⟩ := hm 1
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨S,hS,hR⟩ := (hN n hn).sorted
    obtain ⟨l,hl⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨l,hR l hl⟩
  · intro B hB hbas
    obtain ⟨a,ha,hnot⟩ := Set.ssubset_iff_exists.mp hB |>.2
    obtain ⟨N,hN⟩ := hbas
    obtain ⟨n,hn,hforced⟩ := he a ha N
    obtain ⟨l,hl⟩ := hN n hn
    have hr := hl.toMultiset.mono hB.le
    have ham := hforced (l : Multiset ℕ) hr
    exact hnot (hl.2.2.2 a ham)
  · intro k
    obtain ⟨N,hN⟩ := hm k
    exact ⟨N,fun n hn => (hN n hn).sorted⟩

end MinimalBasis
