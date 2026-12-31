module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationCore
public import problems.erdos_sarkozy_divisor_constant.lean.WeightCut
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

theorem dilate_ge {δ:ℝ} (hδ:0≤δ) {n:ℕ} (hn:1≤n) :
    n≤dilate δ n := by
  unfold dilate
  apply Nat.le_floor
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  calc
    (n:ℝ)=(n:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _≤_ := Real.rpow_le_rpow_of_exponent_le hnR (by linarith)

theorem dilate_log_gap_eventual {δ:ℝ} (hδ:0<δ) :
    ∀ᶠ n:ℕ in atTop, δ/2*log (n:ℝ)≤log (dilate δ n:ℝ)-log (n:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (2*log 2/δ),eventually_ge_atTop (2:ℕ)] with n hlog hn
  let X:ℝ:=(n:ℝ)^(1+δ)
  let Y:=dilate δ n
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hy : 2≤Y := hn.trans (dilate_ge hδ.le (by omega))
  have hyR : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hX : 2≤X := by
    have H := Nat.floor_le (a:=X) (Real.rpow_nonneg hnR.le _)
    change (Y:ℝ)≤X at H
    exact (by exact_mod_cast hy : (2:ℝ)≤Y).trans H
  have hfloor : X/2≤(Y:ℝ) := by
    have H := Nat.lt_floor_add_one (a:=X)
    change X<(Y:ℝ)+1 at H
    linarith
  have hlogY := Real.log_le_log (by linarith : 0<X/2) hfloor
  rw [Real.log_div (by linarith) (by norm_num)] at hlogY
  have hXlog : log X=(1+δ)*log (n:ℝ) := by
    dsimp [X]
    rw [Real.log_rpow hnR]
  rw [hXlog] at hlogY
  have hlog' := (div_le_iff₀ hδ).mp hlog
  change 2*log 2≤log (n:ℝ)*δ at hlog'
  change δ/2*log (n:ℝ)≤log (Y:ℝ)-log (n:ℝ)
  nlinarith

theorem dilationWeight_bounds {β lam:ℝ} (hlam:0≤lam) {n p:ℕ} (hp:Nat.Prime p) :
    0≤dilationWeight β lam n p ∧ dilationWeight β lam n p≤1 := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp.pos
  unfold dilationWeight
  exact ⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩

theorem dilation_weight_cost {β lam:ℝ} (_hlam:0≤lam) {n:ℕ} (hn:3≤n) :
    (∑ p∈n.primesLE,log (p:ℝ)*dilationWeight β lam n p)≤
      lam*log (n:ℝ)*(∑p∈n.primesLE,exp (-(1-β)*(ell n-ell p))/(p:ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hpP := (Nat.mem_primesLE.mp hp).2
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hpP.pos
  have hlogp : 0<log (p:ℝ) := Real.log_pos (by exact_mod_cast hpP.one_lt)
  have hlogn : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hle : dilationWeight β lam n p≤lam*exp (β*(ell n-ell p))/(p:ℝ) := min_le_right _ _
  calc
    _≤log (p:ℝ)*(lam*exp (β*(ell n-ell p))/(p:ℝ)) := mul_le_mul_of_nonneg_left hle hlogp.le
    _= _ := by
      have H : log (p:ℝ)*exp (β*(ell n-ell p)) =
          log (n:ℝ)*exp (-(1-β)*(ell n-ell p)) := by
        rw [←ell_exp_eq_log hpP.one_lt,←ell_exp_eq_log (show 1<n by omega),←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      calc
        _=lam*(log (p:ℝ)*exp (β*(ell n-ell p)))/(p:ℝ) := by ring
        _=_ := by rw [H]; ring

/-- A fixed positive lam gives the LCM amplifier's logarithmic cost budget.
The reverse prime-sum estimate is discharged by uniform Mertens discrepancy. -/
theorem dilation_budget_of_reverse {δ β C:ℝ} (hδ:0<δ) (_hβ:0<β) (hβ1:β<1)
    (hC:0≤C)
    (hrev:∀ n:ℕ,3≤n→∑p∈n.primesLE,exp (-(1-β)*(ell n-ell p))/(p:ℝ)≤1/(1-β)+C) :
    ∃ lam:ℝ,0<lam ∧ lam≤1 ∧ ∀ᶠ n:ℕ in atTop,
      (∀p∈n.primesLE,0≤dilationWeight β lam n p ∧ dilationWeight β lam n p≤1) ∧
      (∑p∈n.primesLE,log (p:ℝ)*dilationWeight β lam n p)≤
         (log (dilate δ n:ℝ)-log (n:ℝ))/2 := by
  let B:=1/(1-β)+C
  have hB : 0<B := by positivity
  let lam:=min 1 (δ/(4*B))
  have hlam : 0<lam := lt_min (by norm_num) (by positivity)
  have hcap : lam≤δ/(4*B) := min_le_right _ _
  refine ⟨lam,hlam,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),dilate_log_gap_eventual hδ] with n hn hgap
  have hlog : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  refine ⟨fun p hp=>dilationWeight_bounds hlam.le (Nat.mem_primesLE.mp hp).2,?_⟩
  have hlamB : lam*B≤δ/4 := by
    have H := (le_div_iff₀ (by positivity : 0<4*B)).mp hcap
    linarith
  calc
    _≤lam*log (n:ℝ)*(∑p∈n.primesLE,exp (-(1-β)*(ell n-ell p))/(p:ℝ)) := dilation_weight_cost hlam.le hn
    _≤lam*log (n:ℝ)*B := mul_le_mul_of_nonneg_left (hrev n hn) (by positivity)
    _=(lam*B)*log (n:ℝ) := by ring
    _≤(δ/4)*log (n:ℝ) := mul_le_mul_of_nonneg_right hlamB hlog.le
    _≤_ := by linarith

#print axioms dilation_budget_of_reverse
end ErdosSarkozySharp
