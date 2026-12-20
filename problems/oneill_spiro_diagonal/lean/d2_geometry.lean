module

public import problems.oneill_spiro_diagonal.lean.d2_local
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-! Cyclic order on the lexicographic block host. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
abbrev BlV (m : ℕ) := Fin 30 ×ₗ Fin m
abbrev blk {m : ℕ} (a : BlV m) := (ofLex a).1
abbrev res {m : ℕ} (a : BlV m) := (ofLex a).2
abbrev loc {m : ℕ} (i : Fin 30) (x : Fin m) : BlV m := toLex (i,x)

theorem bl_ext {m} {a b : BlV m} (h : blk a = blk b) (g : res a = res b) : a=b :=
  congrArg toLex (Prod.ext h g)
theorem ccw_lift {m} {a b c : BlV m} (h : CCW (blk a) (blk b) (blk c)) : CCW a b c := by
  simp only [CCW,Prod.Lex.lt_iff] at *; tauto
theorem ccw_repair {m} {a b c : BlV m} (eq : blk a = blk b) (lt : res a < res b)
    (diff : blk c ≠ blk a) : CCW a b c := by
  have t := lt_or_gt_of_ne diff
  simp only [CCW,Prod.Lex.lt_iff]
  dsimp only [blk,res] at *
  grind
theorem ccw_cases {m} {a b c : BlV m} (h : CCW a b c) :
    CCW (blk a) (blk b) (blk c) ∨ (blk a = blk b ∧ res a < res b) ∨
      (blk b = blk c ∧ res b < res c) ∨ (blk c = blk a ∧ res c < res a) := by
  simp only [CCW,Prod.Lex.lt_iff] at h
  unfold CCW; dsimp only [blk,res]; grind
theorem rotate_tri {V : Type*} [DecidableEq V] (a b c : V) :
    ({a,b,c}:Finset V)={b,c,a} := by ext x; simp only [mem_insert,mem_singleton]; tauto

end ConvexDiagonal
