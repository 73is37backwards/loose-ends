module
public import problems.erdos_sarkozy_divisor_constant.lean.ShellPartition
public import Mathlib.Data.Nat.Sqrt
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped BigOperators Classical

/-- The integer prime cutoff for a shell of log width s. -/
noncomputable def shellPrimeCut (s:ℕ) : ℕ := ⌊exp (s:ℝ)⌋₊

theorem shell_prime_cut_bounds {s:ℕ} (hs:2≤s) :
    3≤shellPrimeCut s ∧ (s:ℝ)/2≤log (shellPrimeCut s:ℝ) ∧
      log (shellPrimeCut s:ℝ)≤s := by
  have hsR:(2:ℝ)≤s:=by exact_mod_cast hs
  have he:2≤exp (s:ℝ) := by linarith [Real.add_one_le_exp (s:ℝ)]
  have he3:3≤exp (s:ℝ) := by linarith [Real.add_one_le_exp (s:ℝ)]
  have hy3:3≤shellPrimeCut s:=Nat.le_floor (by exact_mod_cast he3)
  have hypos:(0:ℝ)<shellPrimeCut s:=by exact_mod_cast (show 0<shellPrimeCut s by omega)
  have hfloor:exp (s:ℝ)/2≤(shellPrimeCut s:ℝ) := by
    have H := Nat.lt_floor_add_one (exp (s:ℝ))
    change exp (s:ℝ) < (shellPrimeCut s:ℝ)+1 at H
    linarith
  have h := log_le_log (show 0<exp (s:ℝ)/2 by positivity) hfloor
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h
  have hlog2:log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have htop : log (shellPrimeCut s:ℝ)≤s := by
    exact (log_le_log hypos (Nat.floor_le (exp_pos _).le)).trans_eq (log_exp _)
  exact ⟨hy3,by linarith,htop⟩

theorem shell_top_mono {n i j:ℕ} (h:i≤j) : shellTop n j≤shellTop n i := by
  unfold shellTop
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h))

theorem shell_member_geometry {n s a:ℕ} (hs:2≤s) (ha:a∈shellSet n s) :
    a≤shellTop n s ∧ shellPrimeCut s≤a ∧ 1<a := by
  have H := mem_filter.mp ha
  have hab := mem_Icc.mp H.1
  have hsle : s≤shellIndex n a := H.2.2.1
  have ha0:(0:ℝ)<a:=by exact_mod_cast (show 0<a by omega)
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hgap := shell_index_bounds hab.1 hab.2
  have hsgap : (s:ℝ)≤shellGap n a := (by exact_mod_cast hsle : (s:ℝ)≤shellIndex n a).trans (Nat.floor_le hgap.1)
  have hsq: (n:ℝ)<(a:ℝ)^2:=by exact_mod_cast H.2.1
  have hlog2 : log (n:ℝ)<2*log (a:ℝ) := by
    have J := log_lt_log hn0 hsq
    rw [log_pow] at J
    norm_num at J
    linarith
  have hsy : exp (s:ℝ)≤a := by
    rw [←exp_log ha0]
    apply exp_le_exp.mpr
    unfold shellGap at hsgap
    linarith
  have hy : shellPrimeCut s≤a := by
    unfold shellPrimeCut
    have H := Nat.floor_mono hsy
    simpa using H
  have ht := (shell_bin_bounds hab.1 hab.2 (rfl : shellIndex n a=shellIndex n a)).1.trans (shell_top_mono hsle)
  have hy3 := (shell_prime_cut_bounds hs).1
  exact ⟨ht,hy,by omega⟩

theorem shell_top_gap {n s:ℕ} (hs:0<s) (hz:0<shellTop n s) :
    shellTop n s<n ∧ (s:ℝ)≤log (n:ℝ)-log (shellTop n s:ℝ) := by
  have hn0:(0:ℝ)<n:=by
    by_contra! h
    have he:n=0:=by exact_mod_cast (show (n:ℝ)=(0:ℝ) by exact le_antisymm h (by positivity))
    subst n
    simp [shellTop] at hz
  have hz0:(0:ℝ)<shellTop n s:=by exact_mod_cast hz
  have hs0:(0:ℝ)<s:=by exact_mod_cast hs
  have hZ:(shellTop n s:ℝ)≤(n:ℝ)*exp (-(s:ℝ)) := Nat.floor_le (by positivity)
  have hE:exp (-(s:ℝ))<1:=exp_lt_one_iff.mpr (by linarith)
  have hlt : (shellTop n s:ℝ)<n := hZ.trans_lt (mul_lt_of_lt_one_right hn0 hE)
  have hlog := log_le_log hz0 hZ
  rw [log_mul hn0.ne' (exp_pos _).ne',log_exp] at hlog
  exact ⟨by exact_mod_cast hlt,by linarith⟩

#print axioms shell_prime_cut_bounds
#print axioms shell_top_mono
#print axioms shell_member_geometry
#print axioms shell_top_gap
end ErdosSarkozySharp
