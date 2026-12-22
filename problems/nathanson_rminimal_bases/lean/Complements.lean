module

public import problems.nathanson_rminimal_bases.lean.WitnessUnique
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open scoped BigOperators
open Finset
namespace NathansonRMinimal
noncomputable section

def tupleSum {k : ℕ} {D : Finset ℕ} (f : Fin k→D) : ℕ :=
  ∑ i,(f i).val

def possibleComplements (D : Finset ℕ) (k N : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin k→D)).filter (fun f => tupleSum f≤N)).image
      (fun f=>N-tupleSum f)

def witnessDelete (D : Finset ℕ) (k N : ℕ) (E : Finset ℕ) : Finset ℕ :=
  possibleComplements D k N \ E

theorem tuple_represent_multiset (D : Finset ℕ) (k : ℕ) (t : Multiset ℕ)
    (ht : t.card=k) (hD : ∀x∈t,x∈D) :
    ∃ f : Fin k→D, tupleSum f=t.sum := by
  let l := t.toList
  have hl : (l:Multiset ℕ)=t := Multiset.coe_toList t
  have hlen : l.length=k := by
    have H := congrArg Multiset.card hl
    simpa [ht] using H
  let f : Fin k→D := fun i =>
    ⟨l[i.val]'(by omega), hD _ (by
      have H : l[i.val]'(by omega) ∈ (l:Multiset ℕ) := List.getElem_mem _
      exact Eq.mp (congrArg (fun z : Multiset ℕ => l[i.val]'(by omega)∈z) hl) H)⟩
  refine ⟨f,?_⟩
  have H : List.ofFn (fun i:Fin k => (f i).val)=l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp [f]
  unfold tupleSum
  rw [← List.sum_ofFn, H]
  exact congrArg Multiset.sum hl

theorem possibleComplements_mem (D : Finset ℕ) (k N d : ℕ) :
    d∈possibleComplements D k N ↔
      ∃ t : Multiset ℕ, t.card=k ∧ (∀x∈t,x∈D) ∧ t.sum+d=N := by
  classical
  constructor
  · intro hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
    have hsum := (mem_filter.mp hf).2
    let l := List.ofFn (fun i:Fin k=>(f i).val)
    refine ⟨(l:Multiset ℕ),by simp [l],?_ ,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (f i).property
    · change l.sum+(N-tupleSum f)=N
      have Hl : l.sum=tupleSum f := by simp [l,tupleSum,List.sum_ofFn]
      omega
  · rintro ⟨t,ht,hD,heq⟩
    obtain ⟨f,hf⟩ := tuple_represent_multiset D k t ht hD
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩

theorem witnessDelete_card (D : Finset ℕ) (k N : ℕ) (E : Finset ℕ) :
    (witnessDelete D k N E).card≤D.card^k := by
  unfold witnessDelete possibleComplements
  calc
    _ ≤ _ := card_le_card sdiff_subset
    _ ≤ _ := card_image_le
    _ ≤ ((univ : Finset (Fin k→D))).card := card_le_card (filter_subset _ _)
    _ = _ := by simp

theorem witnessDelete_mem (D : Finset ℕ) (k N d : ℕ) (E : Finset ℕ) :
    d∈witnessDelete D k N E ↔
      (∃ t:Multiset ℕ,t.card=k ∧ (∀x∈t,x∈D) ∧ t.sum+d=N) ∧ d∉E := by
  rw [witnessDelete,mem_sdiff,possibleComplements_mem]

theorem witnessDelete_bounds (D : Finset ℕ) (k N L : ℕ) (E : Finset ℕ)
    (hprotect : ∀ t:Multiset ℕ, t.card=k → (∀x∈t,x∈D) →
      ∀ d≤L,t.sum+d=N → d∈E) :
    ∀ d∈witnessDelete D k N E,L<d ∧ d≤N := by
  intro d hd
  obtain ⟨⟨t,ht,hD,heq⟩,hnE⟩ := (witnessDelete_mem D k N d E).mp hd
  refine ⟨?_,by omega⟩
  by_contra hn
  exact hnE (hprotect t ht hD d (by omega) heq)

#print axioms witnessDelete_card
#print axioms witnessDelete_bounds
end
end NathansonRMinimal

