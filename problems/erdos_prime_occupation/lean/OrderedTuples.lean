module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic
@[expose] public section
open Finset
open scoped BigOperators Classical
namespace PrimeOccupation
noncomputable section

def orderedTuples (A:Finset ℕ) (r:ℕ) : Finset (Fin r→ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => A)).filter StrictMono

theorem mem_orderedTuples {A:Finset ℕ} {r:ℕ} {k:Fin r→ℕ} :
    k∈orderedTuples A r ↔ (∀i,k i∈A) ∧ StrictMono k := by
  simp [orderedTuples,Fintype.mem_piFinset]

theorem card_orderedTuples (A:Finset ℕ) (r:ℕ) :
    (orderedTuples A r).card=A.card.choose r := by
  rw [←Finset.card_powersetCard]
  apply Finset.card_bij (fun k _ => univ.image k)
  · intro k hk
    obtain ⟨hA,hm⟩:=mem_orderedTuples.mp hk
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.image_subset_iff.mpr (fun x _=>hA x),by rw [card_image_of_injective _ hm.injective]; simp⟩
  · intro k hk l hl hkl
    have hk' := (mem_orderedTuples.mp hk).2
    have hl' := (mem_orderedTuples.mp hl).2
    have hc : (univ.image k).card=r := by rw [card_image_of_injective _ hk'.injective]; simp
    have Hk:=Finset.orderEmbOfFin_unique hc (fun i=>mem_image_of_mem k (mem_univ i)) hk'
    have Hl:=Finset.orderEmbOfFin_unique hc (fun i=>by rw [hkl]; exact mem_image_of_mem l (mem_univ i)) hl'
    exact Hk.trans Hl.symm
  · intro S hS
    obtain ⟨hA,hc⟩:=Finset.mem_powersetCard.mp hS
    let k:Fin r→ℕ:=S.orderEmbOfFin hc
    exact ⟨k,mem_orderedTuples.mpr ⟨fun i=>hA (S.orderEmbOfFin_mem hc i),(S.orderEmbOfFin hc).strictMono⟩,
      S.image_orderEmbOfFin_univ hc⟩

#print axioms card_orderedTuples
end
end PrimeOccupation

