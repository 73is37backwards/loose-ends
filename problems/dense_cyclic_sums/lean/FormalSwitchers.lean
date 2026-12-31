module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

/-- Additive version of the switcher chain, with labels allowed to repeat. -/
def formalPotential {m : ℕ} (d : Fin m → G) (i : Fin m) : G :=
  -(∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), d j)

theorem formalPotential_rotate {m : ℕ} (d : Fin (m+1) → G)
    (hd : ∑ i, d i = 0) (i : Fin (m+1)) :
    formalPotential d (finRotate _ i) = formalPotential d i - d i := by
  classical
  by_cases hi : i = Fin.last m
  · subst i
    rw [finRotate_last]
    have hfilter : Finset.univ.filter (fun j : Fin (m+1) => j < Fin.last m) =
        Finset.univ.erase (Fin.last m) := by
      ext j
      simp [Fin.lt_last_iff_ne_last]
    simp only [formalPotential, hfilter]
    have hs := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin (m+1)))) d
      (Finset.mem_univ (Fin.last m))
    rw [hd] at hs
    rw [show Finset.univ.filter (fun j : Fin (m+1) => j < (0 : Fin (m+1))) = ∅ by simp]
    simp only [Finset.sum_empty, neg_zero]
    rw [show -(∑ j ∈ Finset.univ.erase (Fin.last m), d j) - d (Fin.last m) =
      -((∑ j ∈ Finset.univ.erase (Fin.last m), d j) + d (Fin.last m)) by abel]
    rw [hs, neg_zero]
  · have hlt : i < finRotate (m+1) i := (lt_finRotate_iff_ne_last i).2 hi
    have hfilter : Finset.univ.filter (fun j : Fin (m+1) => j < finRotate (m+1) i) =
        insert i (Finset.univ.filter (fun j : Fin (m+1) => j < i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change (j.val < (finRotate (m+1) i).val) ↔ j = i ∨ j.val < i.val
      rw [coe_finRotate_of_ne_last hi]
      constructor
      · intro h
        by_cases he : j.val = i.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | h)
        · omega
        · omega
    unfold formalPotential
    rw [hfilter, Finset.sum_insert (by simp)]
    abel

/-- Left summand denotes actual external vertices, right summand formal helpers.
The two constructors remain disjoint even when the labels coincide. -/
abbrev FormalVertex (m : ℕ) := Fin m ⊕ (Fin m × Bool)
abbrev FormalActive (m : ℕ) := Fin m ⊕ (Fin m ⊕ Fin m)

def formalActiveX (m : ℕ) : FormalActive m ≃ FormalVertex m where
  toFun := fun
    | .inl i => .inr (i,false)
    | .inr (.inl i) => .inl i
    | .inr (.inr i) => .inr (i,true)
  invFun := fun
    | .inl i => .inr (.inl i)
    | .inr (i,false) => .inl i
    | .inr (i,true) => .inr (.inr i)
  left_inv := by intro i; rcases i with i|i <;> first | rfl | rcases i with i|i <;> rfl
  right_inv := by intro i; rcases i with i|⟨i,b⟩ <;> first | rfl | cases b <;> rfl

def formalActiveY (m : ℕ) : FormalActive m ≃ FormalVertex m where
  toFun := fun
    | .inl i => .inr (finRotate m i,false)
    | .inr (.inl i) => .inr (i,true)
    | .inr (.inr i) => .inl i
  invFun := fun
    | .inl i => .inr (.inr i)
    | .inr (i,false) => .inl ((finRotate m).symm i)
    | .inr (i,true) => .inr (.inl i)
  left_inv := by
    intro i
    rcases i with i|i
    · change Sum.inl ((finRotate m).symm (finRotate m i)) = Sum.inl i
      rw [Equiv.symm_apply_apply]
    · rcases i with i|i <;> rfl
  right_inv := by
    intro i
    rcases i with i|⟨i,b⟩
    · rfl
    · cases b
      · change Sum.inr (finRotate m ((finRotate m).symm i), false) = Sum.inr (i,false)
        rw [Equiv.apply_symm_apply]
      · rfl

def formalActiveZ (m : ℕ) : FormalActive m ≃ FormalVertex m where
  toFun := fun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (i,true)
    | .inr (.inr i) => .inr (i,false)
  invFun := fun
    | .inl i => .inl i
    | .inr (i,false) => .inr (.inr i)
    | .inr (i,true) => .inr (.inl i)
  left_inv := by intro i; rcases i with i|i <;> first | rfl | rcases i with i|i <;> rfl
  right_inv := by intro i; rcases i with i|⟨i,b⟩ <;> first | rfl | cases b <;> rfl

def formalLabelX {m : ℕ} (a b t : Fin m → G) : FormalVertex m → G
  | .inl i => a i
  | .inr (i,false) => a i+b i-t i
  | .inr (i,true) => a i

def formalLabelY {m : ℕ} (a b t : Fin m → G) : FormalVertex m → G
  | .inl i => b i
  | .inr (i,false) => t i
  | .inr (i,true) => -a i

def formalLabelZ {m : ℕ} (a b c : Fin m → G) : FormalVertex m → G
  | .inl i => c i
  | .inr (i,false) => -(a i+b i)
  | .inr (_,true) => 0

theorem formal_base_valid {m : ℕ} (a b c t : Fin m → G) (j : Fin m × Bool) :
    formalLabelX a b t (.inr j) + formalLabelY a b t (.inr j) +
      formalLabelZ a b c (.inr j) = 0 := by
  rcases j with ⟨i,b'⟩
  cases b' <;> simp [formalLabelX,formalLabelY,formalLabelZ]

/-- Activation is a perfect matching of the real and auxiliary identities:
each of its coordinate maps is an equivalence, and each edge has one real
vertex. The charge is used only to justify cyclic closure. -/
theorem formal_active_valid {m : ℕ} (a b c : Fin (m+1) → G)
    (hcharge : ∑ i, (a i+b i+c i) = 0) (j : FormalActive (m+1)) :
    let t := formalPotential (fun i => a i+b i+c i)
    formalLabelX a b t (formalActiveX _ j) +
      formalLabelY a b t (formalActiveY _ j) +
      formalLabelZ a b c (formalActiveZ _ j) = 0 := by
  dsimp only
  rcases j with j|j
  · simp only [formalActiveX,formalActiveY,formalActiveZ, Equiv.coe_fn_mk,
      formalLabelX,formalLabelY,formalLabelZ]
    rw [formalPotential_rotate (fun i => a i+b i+c i) hcharge j]
    abel
  · rcases j with j|j <;>
      simp only [formalActiveX,formalActiveY,formalActiveZ, Equiv.coe_fn_mk,
        formalLabelX,formalLabelY,formalLabelZ] <;> abel

def formalExternal {m : ℕ} : FormalVertex m → Bool
  | .inl _ => true
  | .inr _ => false

theorem formal_active_one_external {m : ℕ} (j : FormalActive m) :
    (formalExternal (formalActiveX m j) = true ∧
      formalExternal (formalActiveY m j) = false ∧
      formalExternal (formalActiveZ m j) = false) ∨
    (formalExternal (formalActiveX m j) = false ∧
      formalExternal (formalActiveY m j) = true ∧
      formalExternal (formalActiveZ m j) = false) ∨
    (formalExternal (formalActiveX m j) = false ∧
      formalExternal (formalActiveY m j) = false ∧
      formalExternal (formalActiveZ m j) = true) := by
  rcases j with j|j
  · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · rcases j with j|j
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

end DenseCyclicSums
