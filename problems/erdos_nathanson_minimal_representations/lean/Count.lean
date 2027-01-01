module
public import problems.erdos_nathanson_minimal_representations.lean.Literal
public import Mathlib.Data.Fintype.Vector
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace MinimalBasis

noncomputable def reprCount (A : Set ℕ) (h n : ℕ) : ℕ :=
  Nat.card {l : List ℕ // SortedRep A h n l}

theorem finiteSorted (A : Set ℕ) (h n : ℕ) : Finite {l : List ℕ // SortedRep A h n l} := by
  let f : {l : List ℕ // SortedRep A h n l} → {l : List (Fin (n+1)) // l.length = h} :=
    fun l => ⟨l.val.pmap (fun x hx => ⟨x, Nat.lt_succ_of_le hx⟩)
       (fun x hx => rep_mem_le l.property.toMultiset hx), by simpa using l.property.2.1⟩
  let : Finite {l : List (Fin (n+1)) // l.length = h} := inferInstanceAs (Finite (List.Vector (Fin (n+1)) h))
  apply Finite.of_injective f
  intro l m he
  apply Subtype.ext
  have he' := congrArg (fun z : {l : List (Fin (n+1)) // l.length = h} => z.val.map Fin.val) he
  simpa [f,List.map_pmap,List.pmap_eq_map] using he'

theorem AtLeastSorted.count_le {A : Set ℕ} {h n k : ℕ}
    (hs : AtLeastSorted A h n k) : k ≤ reprCount A h n := by
  obtain ⟨S,hS,hR⟩ := hs
  let := finiteSorted A h n
  let f : S → {l : List ℕ // SortedRep A h n l} := fun l => ⟨l.1,hR l.1 l.2⟩
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : {l : List ℕ // SortedRep A h n l} => z.val) he)
  have hc := Nat.card_le_card_of_injective f hinj
  exact hS.trans (by simpa [reprCount] using hc)

theorem exists_count_from_extension (h : ℕ) (H : ExtensionProperty h) :
    ∃ A : Set ℕ, IsMinimalBasis A h ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k ≤ reprCount A h n := by
  obtain ⟨A,hA,hM⟩ := exists_literal_from_extension h H
  exact ⟨A,hA,fun k => by
    obtain ⟨N,hN⟩ := hM k
    exact ⟨N,fun n hn => (hN n hn).count_le⟩⟩

end MinimalBasis
