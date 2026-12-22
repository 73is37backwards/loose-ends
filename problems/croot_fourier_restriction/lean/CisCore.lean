module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators
namespace CrootRestriction
noncomputable section

def cis (t : ℝ) : ℂ := Complex.exp ((2*Real.pi*t:ℝ)*Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (s t : ℝ) : cis (s+t)=cis s*cis t := by
  unfold cis
  rw [←Complex.exp_add]
  push_cast
  ring_nf

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem cis_nat (t : ℝ) (n : ℕ) : cis (n*t) = cis t^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,cis_add,ih,pow_succ]

@[simp] theorem cis_int (n : ℤ) : cis n=1 := by
  unfold cis
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

theorem cis_add_int (t : ℝ) (n : ℤ) : cis (t+n)=cis t := by
  rw [cis_add,cis_int,mul_one]


end
end CrootRestriction

