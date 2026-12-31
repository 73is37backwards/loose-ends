module
public import problems.alesker_zonoid_moments.lean.GenericWitness
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open Finset
namespace AleskerMoment.GenericWitness
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def basisIndex (I : Finset (Fin 7)) (h : I.card=3) (k : Fin 3) : Fin 7 :=
  (I.orderIsoOfFin h k).val

/-- Integer analogue of the geometric basis contribution. This is genuinely
finite and evaluated by kernel reduction on all 35 subsets, independently
of the ordered-triple enumeration in GenericWitness.lean. -/
def intBasisTerm (I : Finset (Fin 7)) : ℤ :=
  if h : I.card=3 then
    let i := basisIndex I h 0
    let j := basisIndex I h 1
    let k := basisIndex I h 2
    (Int.natAbs (det i j k):ℤ)*
      ∏ l∈(univ : Finset (Fin 7))\I, signI (resid i j k l*det i j k)
  else 0

def explicitTriples : Finset (Finset (Fin 7)) := {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,1,6},{0,2,3},{0,2,4},{0,2,5},{0,2,6},{0,3,4},{0,3,5},{0,3,6},{0,4,5},{0,4,6},{0,5,6},{1,2,3},{1,2,4},{1,2,5},{1,2,6},{1,3,4},{1,3,5},{1,3,6},{1,4,5},{1,4,6},{1,5,6},{2,3,4},{2,3,5},{2,3,6},{2,4,5},{2,4,6},{2,5,6},{3,4,5},{3,4,6},{3,5,6},{4,5,6}}

theorem explicitTriples_eq : explicitTriples = (univ : Finset (Fin 7)).powersetCard 3 := by
  apply Finset.eq_of_subset_of_card_le
  · intro I hI
    simp only [explicitTriples,Finset.mem_insert,Finset.mem_singleton] at hI
    rcases hI with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Finset.mem_powersetCard,Finset.subset_univ,true_and] <;> decide
  · rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    decide

theorem basisIndex_triple {i j k : Fin 7} (hij : i<j) (hjk : j<k)
    (hc : ({i,j,k} : Finset (Fin 7)).card=3) (r : Fin 3) :
    basisIndex {i,j,k} hc r = (![i,j,k] : Fin 3 → Fin 7) r := by
  have hm : StrictMono (![i,j,k] : Fin 3 → Fin 7) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all; omega
  have hmem : ∀ a : Fin 3, (![i,j,k] : Fin 3 → Fin 7) a ∈ ({i,j,k} : Finset (Fin 7)) := by
    intro a
    fin_cases a <;> simp
  have he := Finset.orderEmbOfFin_unique hc hmem hm
  exact congrFun he.symm r

theorem term_012 : intBasisTerm ({0,1,2} : Finset (Fin 7)) = 30 := by
  have h : ({0,1,2} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,1,2} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=2) (by decide) (by decide) h 0
  have hj : basisIndex ({0,1,2} : Finset (Fin 7)) h 1=1 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=2) (by decide) (by decide) h 1
  have hk : basisIndex ({0,1,2} : Finset (Fin 7)) h 2=2 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=2) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,1,2} = {3,4,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_013 : intBasisTerm ({0,1,3} : Finset (Fin 7)) = -24 := by
  have h : ({0,1,3} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,1,3} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=3) (by decide) (by decide) h 0
  have hj : basisIndex ({0,1,3} : Finset (Fin 7)) h 1=1 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=3) (by decide) (by decide) h 1
  have hk : basisIndex ({0,1,3} : Finset (Fin 7)) h 2=3 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=3) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,1,3} = {2,4,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_014 : intBasisTerm ({0,1,4} : Finset (Fin 7)) = -10 := by
  have h : ({0,1,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,1,4} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({0,1,4} : Finset (Fin 7)) h 1=1 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({0,1,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,1,4} = {2,3,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_015 : intBasisTerm ({0,1,5} : Finset (Fin 7)) = -27 := by
  have h : ({0,1,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,1,5} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({0,1,5} : Finset (Fin 7)) h 1=1 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({0,1,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,1,5} = {2,3,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_016 : intBasisTerm ({0,1,6} : Finset (Fin 7)) = -31 := by
  have h : ({0,1,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,1,6} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({0,1,6} : Finset (Fin 7)) h 1=1 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({0,1,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=0) (j:=1) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,1,6} = {2,3,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_023 : intBasisTerm ({0,2,3} : Finset (Fin 7)) = -24 := by
  have h : ({0,2,3} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,2,3} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=3) (by decide) (by decide) h 0
  have hj : basisIndex ({0,2,3} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=3) (by decide) (by decide) h 1
  have hk : basisIndex ({0,2,3} : Finset (Fin 7)) h 2=3 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=3) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,2,3} = {1,4,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_024 : intBasisTerm ({0,2,4} : Finset (Fin 7)) = -10 := by
  have h : ({0,2,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,2,4} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({0,2,4} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({0,2,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,2,4} = {1,3,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_025 : intBasisTerm ({0,2,5} : Finset (Fin 7)) = -18 := by
  have h : ({0,2,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,2,5} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({0,2,5} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({0,2,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,2,5} = {1,3,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_026 : intBasisTerm ({0,2,6} : Finset (Fin 7)) = -26 := by
  have h : ({0,2,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,2,6} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({0,2,6} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({0,2,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=0) (j:=2) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,2,6} = {1,3,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_034 : intBasisTerm ({0,3,4} : Finset (Fin 7)) = 16 := by
  have h : ({0,3,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,3,4} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({0,3,4} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({0,3,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,3,4} = {1,2,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_035 : intBasisTerm ({0,3,5} : Finset (Fin 7)) = 36 := by
  have h : ({0,3,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,3,5} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({0,3,5} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({0,3,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,3,5} = {1,2,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_036 : intBasisTerm ({0,3,6} : Finset (Fin 7)) = 4 := by
  have h : ({0,3,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,3,6} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({0,3,6} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({0,3,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=0) (j:=3) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,3,6} = {1,2,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_045 : intBasisTerm ({0,4,5} : Finset (Fin 7)) = 3 := by
  have h : ({0,4,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,4,5} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({0,4,5} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({0,4,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,4,5} = {1,2,3,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_046 : intBasisTerm ({0,4,6} : Finset (Fin 7)) = 19 := by
  have h : ({0,4,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,4,6} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({0,4,6} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({0,4,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=0) (j:=4) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,4,6} = {1,2,3,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_056 : intBasisTerm ({0,5,6} : Finset (Fin 7)) = 42 := by
  have h : ({0,5,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({0,5,6} : Finset (Fin 7)) h 0=0 := by
    exact basisIndex_triple (i:=0) (j:=5) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({0,5,6} : Finset (Fin 7)) h 1=5 := by
    exact basisIndex_triple (i:=0) (j:=5) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({0,5,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=0) (j:=5) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {0,5,6} = {1,2,3,4} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_123 : intBasisTerm ({1,2,3} : Finset (Fin 7)) = -30 := by
  have h : ({1,2,3} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,2,3} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=3) (by decide) (by decide) h 0
  have hj : basisIndex ({1,2,3} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=3) (by decide) (by decide) h 1
  have hk : basisIndex ({1,2,3} : Finset (Fin 7)) h 2=3 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=3) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,2,3} = {0,4,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_124 : intBasisTerm ({1,2,4} : Finset (Fin 7)) = -10 := by
  have h : ({1,2,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,2,4} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({1,2,4} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({1,2,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,2,4} = {0,3,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_125 : intBasisTerm ({1,2,5} : Finset (Fin 7)) = -15 := by
  have h : ({1,2,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,2,5} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({1,2,5} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({1,2,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,2,5} = {0,3,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_126 : intBasisTerm ({1,2,6} : Finset (Fin 7)) = -25 := by
  have h : ({1,2,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,2,6} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({1,2,6} : Finset (Fin 7)) h 1=2 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({1,2,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=1) (j:=2) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,2,6} = {0,3,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_134 : intBasisTerm ({1,3,4} : Finset (Fin 7)) = 18 := by
  have h : ({1,3,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,3,4} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({1,3,4} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({1,3,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,3,4} = {0,2,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_135 : intBasisTerm ({1,3,5} : Finset (Fin 7)) = 15 := by
  have h : ({1,3,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,3,5} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({1,3,5} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({1,3,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,3,5} = {0,2,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_136 : intBasisTerm ({1,3,6} : Finset (Fin 7)) = 51 := by
  have h : ({1,3,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,3,6} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({1,3,6} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({1,3,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=1) (j:=3) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,3,6} = {0,2,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_145 : intBasisTerm ({1,4,5} : Finset (Fin 7)) = 14 := by
  have h : ({1,4,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,4,5} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({1,4,5} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({1,4,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,4,5} = {0,2,3,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_146 : intBasisTerm ({1,4,6} : Finset (Fin 7)) = 2 := by
  have h : ({1,4,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,4,6} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({1,4,6} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({1,4,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=1) (j:=4) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,4,6} = {0,2,3,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_156 : intBasisTerm ({1,5,6} : Finset (Fin 7)) = 38 := by
  have h : ({1,5,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({1,5,6} : Finset (Fin 7)) h 0=1 := by
    exact basisIndex_triple (i:=1) (j:=5) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({1,5,6} : Finset (Fin 7)) h 1=5 := by
    exact basisIndex_triple (i:=1) (j:=5) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({1,5,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=1) (j:=5) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {1,5,6} = {0,2,3,4} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_234 : intBasisTerm ({2,3,4} : Finset (Fin 7)) = 2 := by
  have h : ({2,3,4} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,3,4} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=4) (by decide) (by decide) h 0
  have hj : basisIndex ({2,3,4} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=4) (by decide) (by decide) h 1
  have hk : basisIndex ({2,3,4} : Finset (Fin 7)) h 2=4 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=4) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,3,4} = {0,1,5,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_235 : intBasisTerm ({2,3,5} : Finset (Fin 7)) = 30 := by
  have h : ({2,3,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,3,5} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({2,3,5} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({2,3,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,3,5} = {0,1,4,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_236 : intBasisTerm ({2,3,6} : Finset (Fin 7)) = 46 := by
  have h : ({2,3,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,3,6} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({2,3,6} : Finset (Fin 7)) h 1=3 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({2,3,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=2) (j:=3) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,3,6} = {0,1,4,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_245 : intBasisTerm ({2,4,5} : Finset (Fin 7)) = 11 := by
  have h : ({2,4,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,4,5} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({2,4,5} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({2,4,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,4,5} = {0,1,3,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_246 : intBasisTerm ({2,4,6} : Finset (Fin 7)) = 17 := by
  have h : ({2,4,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,4,6} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({2,4,6} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({2,4,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=2) (j:=4) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,4,6} = {0,1,3,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_256 : intBasisTerm ({2,5,6} : Finset (Fin 7)) = 2 := by
  have h : ({2,5,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({2,5,6} : Finset (Fin 7)) h 0=2 := by
    exact basisIndex_triple (i:=2) (j:=5) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({2,5,6} : Finset (Fin 7)) h 1=5 := by
    exact basisIndex_triple (i:=2) (j:=5) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({2,5,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=2) (j:=5) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {2,5,6} = {0,1,3,4} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_345 : intBasisTerm ({3,4,5} : Finset (Fin 7)) = -17 := by
  have h : ({3,4,5} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({3,4,5} : Finset (Fin 7)) h 0=3 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=5) (by decide) (by decide) h 0
  have hj : basisIndex ({3,4,5} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=5) (by decide) (by decide) h 1
  have hk : basisIndex ({3,4,5} : Finset (Fin 7)) h 2=5 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=5) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {3,4,5} = {0,1,2,6} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_346 : intBasisTerm ({3,4,6} : Finset (Fin 7)) = -31 := by
  have h : ({3,4,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({3,4,6} : Finset (Fin 7)) h 0=3 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({3,4,6} : Finset (Fin 7)) h 1=4 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({3,4,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=3) (j:=4) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {3,4,6} = {0,1,2,5} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_356 : intBasisTerm ({3,5,6} : Finset (Fin 7)) = -74 := by
  have h : ({3,5,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({3,5,6} : Finset (Fin 7)) h 0=3 := by
    exact basisIndex_triple (i:=3) (j:=5) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({3,5,6} : Finset (Fin 7)) h 1=5 := by
    exact basisIndex_triple (i:=3) (j:=5) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({3,5,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=3) (j:=5) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {3,5,6} = {0,1,2,4} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem term_456 : intBasisTerm ({4,5,6} : Finset (Fin 7)) = -26 := by
  have h : ({4,5,6} : Finset (Fin 7)).card=3 := by decide
  rw [intBasisTerm,dite_eq_left h]
  have hi : basisIndex ({4,5,6} : Finset (Fin 7)) h 0=4 := by
    exact basisIndex_triple (i:=4) (j:=5) (k:=6) (by decide) (by decide) h 0
  have hj : basisIndex ({4,5,6} : Finset (Fin 7)) h 1=5 := by
    exact basisIndex_triple (i:=4) (j:=5) (k:=6) (by decide) (by decide) h 1
  have hk : basisIndex ({4,5,6} : Finset (Fin 7)) h 2=6 := by
    exact basisIndex_triple (i:=4) (j:=5) (k:=6) (by decide) (by decide) h 2
  simp only [hi,hj,hk]
  have hc : (univ : Finset (Fin 7)) \ {4,5,6} = {0,1,2,3} := by
    ext x; fin_cases x <;> decide
  rw [hc]
  decide

theorem exact_powerset_sum :
    (∑ I∈(univ : Finset (Fin 7)).powersetCard 3,intBasisTerm I)=-2 := by
  rw [← explicitTriples_eq]
  unfold explicitTriples
  repeat (rw [Finset.sum_insert]; swap; decide)
  rw [Finset.sum_singleton]
  rw [term_012, term_013, term_014, term_015, term_016, term_023, term_024, term_025, term_026, term_034, term_035, term_036, term_045, term_046, term_056, term_123, term_124, term_125, term_126, term_134, term_135, term_136, term_145, term_146, term_156, term_234, term_235, term_236, term_245, term_246, term_256, term_345, term_346, term_356, term_456]
  norm_num

#print axioms exact_powerset_sum
end AleskerMoment.GenericWitness
