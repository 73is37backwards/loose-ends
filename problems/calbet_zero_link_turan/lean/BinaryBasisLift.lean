module
public import problems.calbet_zero_link_turan.lean.B3Core
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fin.Tuple.Basic
@[expose] public section

namespace SignedDaisies
open Finset
open scoped BigOperators

abbrev BinaryVec (s : ℕ) := Fin s → ZMod 2
abbrev NonzeroBinaryVec (s : ℕ) := {v : BinaryVec s // v ≠ 0}

/-- A copy of the actual r-augmentation of the binary rank-s basis hypergraph.
Every ordered independent s-tuple is a basis because the space has dimension s. -/
def BinaryBasisCopy {n : ℕ} (s r : ℕ) (E : Finset (Finset (Fin n))) : Prop :=
  ∃ (S : Finset (Fin n)) (f : NonzeroBinaryVec s → Fin n),
    S.card+s=r ∧ Function.Injective f ∧ (∀ i, f i∉S) ∧
    ∀ u : Fin s → NonzeroBinaryVec s,
      LinearIndependent (ZMod 2) (fun i=>(u i).val) →
      S ∪ univ.image (fun i=>f (u i)) ∈ E

def bitVec (i : Fin 7) : BinaryVec 3 :=
  ![![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]] i

theorem bit_nonzero (i : Fin 7) : bitVec i≠0 := by
  revert i
  decide

private theorem bit_injective : Function.Injective bitVec := by
  unfold Function.Injective
  decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem bit_relation : ∀ a b c : Fin 7, basisTriple a b c →
    ∀ x y z : ZMod 2, x • bitVec a+y • bitVec b+z • bitVec c=0 → x=0 ∧ y=0 ∧ z=0 := by
  simp only [basisTriple]
  decide

theorem bit_basis (a b c : Fin 7) (h : basisTriple a b c) :
    LinearIndependent (ZMod 2) (![bitVec a,bitVec b,bitVec c] : Fin 3 → BinaryVec 3) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have hz : x 0 • bitVec a+x 1 • bitVec b+x 2 • bitVec c=0 := by
    simpa [Fin.sum_univ_three] using hx
  obtain ⟨h0,h1,h2⟩:=bit_relation a b c h _ _ _ hz
  fin_cases i <;> assumption

def pad {k : ℕ} (x : BinaryVec 3) : BinaryVec (3+k) := Fin.append x (0 : BinaryVec k)

def extra {k : ℕ} (j : Fin k) : BinaryVec (3+k) := Fin.append (0 : BinaryVec 3) (fun i=>if i=j then 1 else 0)

private theorem pad_injective {k : ℕ} : Function.Injective (pad (k:=k)) := by
  intro x y he
  funext i
  simpa only [pad,Fin.append_left] using congrFun he (Fin.castAdd k i)

private theorem extra_injective {k : ℕ} : Function.Injective (extra (k:=k)) := by
  intro i j he
  by_contra hn
  have H:=congrFun he (Fin.natAdd 3 i)
  simp [extra,Fin.append_right,hn] at H

private theorem pad_ne_extra {k : ℕ} (x : BinaryVec 3) (j : Fin k) : pad x ≠ extra j := by
  intro he
  have H:=congrFun he (Fin.natAdd 3 j)
  simp [pad,extra] at H

theorem pad_nonzero {k : ℕ} {x : BinaryVec 3} (hx:x≠0) : pad (k:=k) x ≠ 0 := by
  intro h
  apply hx
  apply pad_injective (k:=k)
  have hz : pad (k:=k) 0=0 := by
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [pad]
  exact h.trans hz.symm

theorem extra_nonzero {k : ℕ} (j : Fin k) : extra j≠0 := by
  intro he
  have H:=congrFun he (Fin.natAdd 3 j)
  simp [extra] at H

def padBit (k : ℕ) (i : Fin 7) : NonzeroBinaryVec (3+k) := ⟨pad (bitVec i),pad_nonzero (bit_nonzero i)⟩
def extraNz {k : ℕ} (j : Fin k) : NonzeroBinaryVec (3+k) := ⟨extra j,extra_nonzero j⟩

private theorem padBit_injective (k : ℕ) : Function.Injective (padBit k) := by
  intro i j h
  exact bit_injective (pad_injective (congrArg Subtype.val h))

private theorem extraNz_injective {k : ℕ} : Function.Injective (extraNz (k:=k)) := by
  intro i j h
  exact extra_injective (congrArg Subtype.val h)

private theorem padBit_ne_extra {k : ℕ} (i : Fin 7) (j : Fin k) : padBit k i≠extraNz j := by
  intro h
  exact pad_ne_extra (bitVec i) j (congrArg Subtype.val h)

/-- A rank-three binary basis extended by the standard coordinate vectors
in the complementary k coordinates. -/
def liftedBasis (k : ℕ) (a b c : Fin 7) : Fin (3+k) → NonzeroBinaryVec (3+k) :=
  Fin.append ![padBit k a,padBit k b,padBit k c] extraNz

private theorem lifted_basis_independent (k : ℕ) (a b c : Fin 7) (h : basisTriple a b c) :
    LinearIndependent (ZMod 2) (fun i=>(liftedBasis k a b c i).val) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have hrow (j : Fin 3) : (liftedBasis k a b c (Fin.castAdd k j)).val =
      pad ((![bitVec a,bitVec b,bitVec c] : Fin 3 → BinaryVec 3) j) := by
    fin_cases j <;> simp [liftedBasis,padBit]
  have htail (j : Fin k) : (liftedBasis k a b c (Fin.natAdd 3 j)).val = extra j := by
    simp [liftedBasis,extraNz]
  have H := bit_basis a b c h
  rw [Fintype.linearIndependent_iff] at H
  have hl : ∑ j : Fin 3, x (Fin.castAdd k j) • (![bitVec a,bitVec b,bitVec c] : Fin 3 → BinaryVec 3) j=0 := by
    funext l
    have hl := congrFun hx (Fin.castAdd k l)
    rw [Fin.sum_univ_add] at hl
    simpa [hrow,htail,pad,extra,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hl
  have hleft := H _ hl
  have hright : ∀ j : Fin k, x (Fin.natAdd 3 j)=0 := by
    intro j
    have hj := congrFun hx (Fin.natAdd 3 j)
    rw [Fin.sum_univ_add] at hj
    simpa [hrow,htail,pad,extra,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite] using hj
  exact Fin.addCases (motive:=fun j=>x j=0) hleft hright i

theorem binaryBasisCopy_implies_B3Copy {n s r : ℕ} {E : Finset (Finset (Fin n))}
    (hs : 3≤s) (h : BinaryBasisCopy s r E) : B3Copy r E := by
  classical
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hs
  obtain ⟨S,f,hS,hf,hdis,hE⟩:=h
  let X : Finset (Fin n) := univ.image (fun j : Fin k=>f (extraNz j))
  let g : Fin 7 → Fin n := fun i=>f (padBit k i)
  have hSX : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro u hu hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hx
    exact hdis _ hu
  have hXcard : X.card=k := by
    change (univ.image (fun j : Fin k=>f (extraNz j))).card=k
    have hinj : Function.Injective (fun j : Fin k=>f (extraNz j)) := hf.comp extraNz_injective
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  refine ⟨S∪X,g,?_,hf.comp (padBit_injective k),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hSX,hXcard]
    omega
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hdis _ hi
    · obtain ⟨j,_,hj⟩:=mem_image.mp hi
      exact padBit_ne_extra i j (hf hj.symm)
  · intro a b c habc
    have hmem:=hE (liftedBasis k a b c) (lifted_basis_independent k a b c habc)
    have he : univ.image (fun i=>f (liftedBasis k a b c i)) = X ∪ {g a,g b,g c} := by
      ext y
      simp only [mem_image,mem_univ,true_and,mem_union,mem_insert,mem_singleton,X,g]
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.addCases (fun j=>?_) (fun j=>?_) i
        · fin_cases j <;> simp [liftedBasis]
        · exact Or.inl ⟨j,by simp [liftedBasis]⟩
      · rintro (⟨j,rfl⟩|rfl|rfl|rfl)
        · exact ⟨Fin.natAdd 3 j,by simp [liftedBasis]⟩
        · exact ⟨Fin.castAdd k 0,by simp [liftedBasis]⟩
        · exact ⟨Fin.castAdd k 1,by simp [liftedBasis]⟩
        · exact ⟨Fin.castAdd k 2,by simp [liftedBasis]⟩
    rw [he,←Finset.union_assoc] at hmem
    exact hmem

#print axioms bit_basis
#print axioms binaryBasisCopy_implies_B3Copy
end SignedDaisies
