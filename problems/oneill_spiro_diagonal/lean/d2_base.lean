module

public import problems.oneill_spiro_diagonal.lean.local
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-! The 30-vertex template and its kernel-checked finite properties. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
open scoped Classical
abbrev D2Base := Fin 30

def clockwise (a b : D2Base) : Nat := (b.val + 30 - a.val) % 30
def nextLength : Nat → Option Nat
  | 1 => some 9
  | 9 => some 20
  | 20 => some 1
  | 2 => some 4
  | 4 => some 24
  | 24 => some 2
  | 5 => some 12
  | 12 => some 13
  | 13 => some 5
  | 6 => some 8
  | 8 => some 16
  | 16 => some 6
  | 10 => some 10
  | _ => none

def BaseDir (a b : D2Base) : Bool := (nextLength (clockwise a b)).isSome
def BasePos (a b c : D2Base) : Prop :=
  CCW a b c ∧ nextLength (clockwise a b) = some (clockwise b c)
instance (a b c : D2Base) : Decidable (BasePos a b c) := by
  unfold BasePos CCW; infer_instance

/-- All five cyclic gap patterns are represented, the short orbit by its self-rotation. -/
def baseWord (a b c : D2Base) : Prop := a<b ∧ b<c ∧ BasePos a b c
instance (a b c : D2Base) : Decidable (baseWord a b c) := by
  unfold baseWord; infer_instance

def baseWords : Finset (D2Base × D2Base × D2Base) :=
  univ.filter (fun t => baseWord t.1 t.2.1 t.2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseWords_count : baseWords.card = 130 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basePos_rotate (a b c : D2Base) (h : BasePos a b c) : BasePos b c a := by
  have v : ∀ a b c : D2Base, BasePos a b c → BasePos b c a := by decide +kernel
  exact v a b c h

theorem basePos_rotate_iff (a b c : D2Base) : BasePos a b c ↔ BasePos b c a :=
  ⟨basePos_rotate a b c, fun h => basePos_rotate c a b (basePos_rotate b c a h)⟩

theorem basePos_dir {a b c : D2Base} (h : BasePos a b c) : BaseDir a b = true := by
  simp [BaseDir,h.2]

theorem basePos_unique {a b c d : D2Base} (h : BasePos a b c) (g : BasePos a b d) : c=d := by
  have E := Option.some.inj (h.2.symm.trans g.2)
  apply Fin.ext
  unfold clockwise at E
  have cb := c.isLt
  have db := d.isLt
  have bb := b.isLt
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseDir_cover (a b c : D2Base) (h : CCW a b c) :
    BaseDir a b = true ∨ BaseDir b c = true ∨ BaseDir c a = true := by
  have v : ∀ a b c : D2Base, CCW a b c →
      BaseDir a b = true ∨ BaseDir b c = true ∨ BaseDir c a = true := by
    unfold CCW; decide +kernel
  exact v a b c h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseDir_completion (a b : D2Base) (h : BaseDir a b = true) :
    ∃ c, BasePos a b c := by
  have v : ∀ a b : D2Base, BaseDir a b = true → ∃ c, BasePos a b c := by decide +kernel
  exact v a b h

def helper (a : D2Base) : D2Base := a+3

theorem helper_no_loop (a : D2Base) : helper a ≠ a := by
  have v : ∀ a : D2Base, helper a ≠ a := by decide +kernel
  exact v a

theorem helper_no_two (a : D2Base) : helper (helper a) ≠ a := by
  have v : ∀ a : D2Base, helper (helper a) ≠ a := by decide +kernel
  exact v a

theorem helper_no_dir (a : D2Base) :
    BaseDir a (helper a) = false ∧ BaseDir (helper a) a = false := by
  have v : ∀ a : D2Base, BaseDir a (helper a) = false ∧ BaseDir (helper a) a = false :=
    by decide +kernel
  exact v a

end ConvexDiagonal
