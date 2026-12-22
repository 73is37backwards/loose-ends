module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open Filter Real
open scoped Topology
namespace GapsetGrowth

def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * pell (n+1) + pell n

@[simp] theorem pell_zero : pell 0 = 0 := rfl
@[simp] theorem pell_one : pell 1 = 1 := rfl
theorem pell_next (n : ℕ) : pell (n+2) = 2*pell (n+1)+pell n := rfl

noncomputable def alpha : ℝ := 1+Real.sqrt 2
noncomputable def beta : ℝ := 1-Real.sqrt 2

theorem sqrt_two_sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

theorem alpha_sq : alpha^2=2*alpha+1 := by unfold alpha; nlinarith [sqrt_two_sq]
theorem beta_sq : beta^2=2*beta+1 := by unfold beta; nlinarith [sqrt_two_sq]
theorem alpha_gt_two : 2<alpha := by unfold alpha; linarith [sqrt_two_gt_one]

theorem pell_binet (n : ℕ) :
    (pell n : ℝ) = (alpha^n-beta^n)/(2*Real.sqrt 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [alpha,beta]
    have hn : Real.sqrt 2 ≠ 0 := by linarith [sqrt_two_gt_one]
    field_simp
    ring
  | more n h0 h1 =>
    rw [pell_next, Nat.cast_add, Nat.cast_mul, h0, h1, Nat.cast_ofNat]
    have ha : alpha^(n+2)=2*alpha^(n+1)+alpha^n := by
      rw [pow_add alpha n 2, pow_succ alpha n, alpha_sq]
      ring
    have hb : beta^(n+2)=2*beta^(n+1)+beta^n := by
      rw [pow_add beta n 2, pow_succ beta n, beta_sq]
      ring
    rw [ha,hb]
    ring

theorem fib_bounded_pow (n : ℕ) : Nat.fib n ≤ 2^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => decide
  | more n h0 h1 =>
    rw [Nat.fib_add_two,pow_add _ n 2]
    rw [pow_succ _ n] at h1
    norm_num
    omega

theorem fib_le_pell (n : ℕ) : Nat.fib n≤pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h0 h1 =>
    rw [Nat.fib_add_two,pell_next]
    omega

/-- This is the exact coefficient sequence of the singleton generating function. -/
def singletonCoeff (n : ℕ) : ℕ := 2*pell n - Nat.fib n

theorem singletonCoeff_cast (n : ℕ) :
    (singletonCoeff n : ℝ) = 2*(pell n:ℝ)-(Nat.fib n:ℝ) := by
  have hh := fib_le_pell n
  unfold singletonCoeff
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]

theorem tendsto_fib_div_alpha_pow :
    Tendsto (fun n : ℕ => (Nat.fib n : ℝ)/alpha^n) atTop (𝓝 0) := by
  have hα : 0<alpha := by linarith [alpha_gt_two]
  have hrat : |(2:ℝ)/alpha|<1 := by
    rw [abs_of_pos (by positivity),div_lt_one hα]
    exact alpha_gt_two
  apply squeeze_zero (fun n => by positivity) (g:=fun n => ((2:ℝ)/alpha)^n)
  · intro n
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast fib_bounded_pow n
  · exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat

theorem tendsto_pell_div_alpha_pow :
    Tendsto (fun n : ℕ => (pell n:ℝ)/alpha^n) atTop (𝓝 (1/(2*Real.sqrt 2))) := by
  have hα : 0<alpha := by linarith [alpha_gt_two]
  have hrat : |beta/alpha|<1 := by
    rw [abs_div,abs_of_pos hα,div_lt_one hα,abs_lt]
    unfold alpha beta
    constructor <;> linarith [sqrt_two_gt_one,sqrt_two_lt_two]
  have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrat
  have hform : ∀ n : ℕ, (pell n : ℝ)/alpha^n =
       (1-(beta/alpha)^n)/(2*Real.sqrt 2) := by
    intro n
    rw [pell_binet,div_pow]
    field_simp
  simp_rw [hform]
  simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub h).div_const (2*Real.sqrt 2)

theorem tendsto_singletonCoeff_div_alpha_pow :
    Tendsto (fun n : ℕ => (singletonCoeff n:ℝ)/alpha^n) atTop (𝓝 (1/Real.sqrt 2)) := by
  have h := (tendsto_pell_div_alpha_pow.const_mul (2:ℝ)).sub tendsto_fib_div_alpha_pow
  have ht : 2*(1/(2*Real.sqrt 2))-0=1/Real.sqrt 2 := by ring
  rw [ht] at h
  convert h using 1
  ext n
  rw [singletonCoeff_cast]
  ring

/-- The non-dominant part of the singleton count is bounded explicitly. -/
theorem singletonCoeff_error (n : ℕ) :
    |(singletonCoeff n : ℝ)-alpha^n/Real.sqrt 2|≤2*(2:ℝ)^n := by
  rw [singletonCoeff_cast,pell_binet]
  have hs : 0<Real.sqrt 2 := by linarith [sqrt_two_gt_one]
  have hb : |beta|≤1 := by
    rw [abs_le]
    unfold beta
    constructor <;> linarith [sqrt_two_gt_one,sqrt_two_lt_two]
  have hβ : |beta^n|≤1 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb _).trans_eq (one_pow _)
  have he : 2*((alpha^n-beta^n)/(2*Real.sqrt 2))-(Nat.fib n:ℝ)-alpha^n/Real.sqrt 2 =
        -(beta^n/Real.sqrt 2)-(Nat.fib n:ℝ) := by ring
  rw [he]
  have hF : (Nat.fib n : ℝ)≤(2:ℝ)^n := by exact_mod_cast fib_bounded_pow n
  have hβ' : |beta^n/Real.sqrt 2|≤(2:ℝ)^n := by
    rw [abs_div,abs_of_pos hs]
    apply (div_le_div_of_nonneg_right hβ hs.le).trans
    have hh : 1/Real.sqrt 2≤1 := (div_le_one hs).2 (by linarith [sqrt_two_gt_one])
    exact hh.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  calc
    _ ≤ |-(beta^n/Real.sqrt 2)|+|(Nat.fib n:ℝ)| := by
      simpa using abs_sub_le (-(beta^n/Real.sqrt 2)) 0 (Nat.fib n:ℝ)
    _ ≤ _ := by
      rw [abs_neg,abs_of_nonneg (by positivity : 0≤(Nat.fib n:ℝ))]
      linarith
#print axioms singletonCoeff_error
#print axioms pell_binet
#print axioms tendsto_singletonCoeff_div_alpha_pow
end GapsetGrowth
