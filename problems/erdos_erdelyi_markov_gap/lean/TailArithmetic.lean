module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

@[expose] public section

namespace MarkovGap

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The exponentially small coefficient bound remains exponentially
small in a full terminal interval of degrees, despite the radius factor. -/
theorem coefficient_exponential_tail {a q ell : ℝ}
    (ha0 : 0<a) (ha1 : a<1) (hq0 : 0<q) (hq1 : q<1) (hell : 0<ell) :
    ∃ η ρ C : ℝ, 0<η ∧ η<1 ∧ 0<ρ ∧ ρ<1 ∧ 0<C ∧
      ∀ n j : ℕ, j≤n → ⌊(1-η)*(n:ℝ)⌋₊ < j →
        2*a^(-((n-j:ℕ):ℝ))*q^⌊ell*(n:ℝ)⌋₊ ≤ C*ρ^n := by
  let η := min (1/2:ℝ) (ell*Real.log q/(2*Real.log a))
  have haLog : Real.log a<0 := Real.log_neg ha0 ha1
  have hqLog : Real.log q<0 := Real.log_neg hq0 hq1
  have hη : 0<η := by
    unfold η
    apply lt_min (by norm_num)
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hell hqLog) (by linarith)
  have hη1 : η<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηlog : ell*Real.log q ≤ η*(2*Real.log a) :=
    (le_div_iff_of_neg (by linarith : 2*Real.log a<0)).mp (min_le_right _ _)
  let ρ := a^(-η)*q^ell
  have hρ0 : 0<ρ := mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hq0 _)
  have hρ1 : ρ<1 := by
    unfold ρ
    rw [Real.rpow_def_of_pos ha0,Real.rpow_def_of_pos hq0,←Real.exp_add,Real.exp_lt_one_iff]
    nlinarith [mul_neg_of_pos_of_neg hell hqLog]
  refine ⟨η,ρ,2/q,hη,hη1,hρ0,hρ1,by positivity,?_⟩
  intro n j hj hj'
  have hn : (0:ℝ)≤n := by positivity
  have hjr : ((n-j:ℕ):ℝ) = (n:ℝ)-j := Nat.cast_sub hj
  have hcut : (1-η)*(n:ℝ)<j := Nat.lt_of_floor_lt hj'
  have hrad : a^(-((n-j:ℕ):ℝ)) ≤ a^(-η*(n:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le
    rw [hjr]
    nlinarith
  have hfloor : ell*(n:ℝ)-1 ≤ (⌊ell*(n:ℝ)⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one (ell*(n:ℝ))]
  have hf : q^⌊ell*(n:ℝ)⌋₊ ≤ q^(ell*(n:ℝ)-1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hfloor
  calc
    _ ≤ 2*a^(-η*(n:ℝ))*q^(ell*(n:ℝ)-1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrad (by norm_num)) hf
        (by positivity) (by positivity)
    _ = _ := by
      unfold ρ
      rw [Real.rpow_sub hq0,Real.rpow_one,
        ← Real.rpow_natCast (a^(-η)*q^ell) n,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul ha0.le,← Real.rpow_mul hq0.le]
      ring

/-- Polynomially many exponentially decaying terms still have vanishing
total weight. -/
theorem tailMass_tendsto_zero {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ<1) (C : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*C*ρ^n) atTop (𝓝 0) := by
  have h := tendsto_self_mul_const_pow_of_lt_one hρ0 hρ1
  have h' := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have H := (h.add h').const_mul C
  simp only [add_zero,mul_zero] at H
  exact H.congr (fun n=>by ring)

end
end MarkovGap
