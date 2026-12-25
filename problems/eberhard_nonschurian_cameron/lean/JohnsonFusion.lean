module

public import problems.eberhard_nonschurian_cameron.lean.Blocks

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Blocks
variable {α R : Type*} [Fintype α] [DecidableEq α] [Field R] [CharZero R]

omit [CharZero R] in
theorem fourAlt_wordOf (p : Fin 4 → Equiv.Perm α) :
    fourAlt (R := R) (wordOf p) = (((∏ b, (p b).sign : ℤˣ) : ℤ) : R) := by
  simp [fourAlt, wordOf, alternating_perm]

omit [CharZero R] in
theorem fourAlt_wordOf_unit (p : Fin 4 → Equiv.Perm α) :
    fourAlt (R := R) (wordOf p) = 1 ∨ fourAlt (R := R) (wordOf p) = -1 := by
  rw [fourAlt_wordOf]
  rcases Int.units_eq_one_or (∏ b, (p b).sign) with h|h <;> simp [h]

omit [CharZero R] in
theorem fourAlt_nonzero (x : Wrd α) :
    fourAlt (R := R) x ≠ 0 ↔ Transversal x := by
  constructor
  · intro hn b
    by_contra hb
    have hz : fourAlt (R := R) x = 0 := by
      unfold fourAlt
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      exact alternating_not_bijective _ hb
    exact hn hz
  · intro hx
    let p : Fin 4 → Equiv.Perm α := fun b => Equiv.ofBijective _ (hx b)
    have h : x = wordOf p := by rfl
    rw [h]
    rcases fourAlt_wordOf_unit (R := R) p with hp|hp <;> simp [hp]

omit [CharZero R] in
theorem fourAlt_range (x : Wrd α) (h : fourAlt (R := R) x ≠ 0) :
    fourAlt (R := R) x = 1 ∨ fourAlt (R := R) x = -1 := by
  have hx := (fourAlt_nonzero x).mp h
  let p : Fin 4 → Equiv.Perm α := fun b => Equiv.ofBijective _ (hx b)
  exact fourAlt_wordOf_unit p

omit [CharZero R] in
theorem signs_witnesses (a b : α) (hab : a ≠ b) :
    ∃ xp xm : Wrd α, fourAlt (R := R) xp = 1 ∧ fourAlt (R := R) xm = -1 := by
  let p : Fin 4 → Equiv.Perm α := fun j => if j = 0 then Equiv.swap a b else Equiv.refl _
  refine ⟨identityWord α,wordOf p,?_,?_⟩
  · simp [identityWord, fourAlt_wordOf]
  · simp [fourAlt_wordOf, p, Fin.prod_univ_four, Equiv.Perm.sign_swap hab]

/-- The actual new label is the old orbit and the alternating product (zero off the
all-transversal orbit, the two signs on that orbit). -/
noncomputable def splitLabel (R : Type*) [Field R] [CharZero R] (x : Wrd α) :=
  (label x, fourAlt (R := R) x)

/-- Every simultaneous alphabet transform preserves this explicitly constructed
partition, for arbitrary finite alphabets with two different letters. -/
theorem split_transform (a b : α) (hab : a ≠ b) (M : Matrix α α R) (u : Wrd α → R)
    (hu : CellConstant (splitLabel R) u) : CellConstant (splitLabel R) (wordTransform M u) := by
  obtain ⟨xp,xm,hp,hm⟩ := signs_witnesses (R := R) a b hab
  exact transform_fission_const label (goodPlaces α) orbitLabel fourAlt
    (label (identityWord α)) (fun x => (fourAlt_nonzero x).trans (same_transversal_cell x).symm)
    (fun x => fourAlt_range x) xp xm hp hm M (M.det ^ 4) (wordTransform_fourAlt M) u hu

open Classical in
/-- Literal intersection-number equality for the explicit cyclic four-block fission.
The two premises M,N are the base eigenmatrix and its left inverse. No assumption
about the fusion or the fission enters this theorem. -/
theorem cameron_four_block_coherent (a b : α) (hab : a ≠ b)
    (p : α → α → α → R) (M N : Matrix α α R) (hinv : N * M = 1)
    (hM : ∀ i u v, (∑ j, M i j * p u v j) = M i u * M i v)
    (x y u v : Wrd α) (hxy : splitLabel R x = splitLabel R y) :
    tensorConv p (fun z => if splitLabel R z = splitLabel R u then 1 else 0)
      (fun z => if splitLabel R z = splitLabel R v then 1 else 0) x =
    tensorConv p (fun z => if splitLabel R z = splitLabel R u then 1 else 0)
      (fun z => if splitLabel R z = splitLabel R v then 1 else 0) y := by
  apply tensorConv_cellConstant (splitLabel R) p M N hinv hM
    (split_transform a b hab M) (split_transform a b hab N) _ _ _ _ x y hxy
  all_goals intro x y heq; simp [heq]

end Cameron.Blocks

