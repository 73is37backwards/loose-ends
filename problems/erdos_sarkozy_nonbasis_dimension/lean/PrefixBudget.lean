module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic

@[expose] public section
namespace NonbasisDimension

noncomputable section
open Filter Topology

/-- Block scale for the sparse and dense prefix counting arguments. -/
def sparseBudget (j n : ℕ) : ℕ := (n+2)^(j^2+1)
def denseContainerBudget (j n : ℕ) : ℕ :=
  (n+1+j^4)/2 + (j+1)*(n+1)/(2*j^2) + (n+1)/(j+1) + 2
def denseFingerprintBudget (j n : ℕ) : ℕ :=
  (n+2)^(j^2+(n+1)/(j+1)+1)
def denseBudget (j n : ℕ) : ℕ :=
  denseFingerprintBudget j n * 2^(denseContainerBudget j n)

/-- A single explicit error term tending to zero controls both budgets. -/
def budgetError (j : ℕ) : ℝ :=
  (21*Real.log ((j:ℝ)+1)/Real.log 2+5)/(j:ℝ)

theorem budgetError_tendsto : Tendsto budgetError atTop (𝓝 0) := by
  have hj : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hj1 : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) hj
  have hlog : Tendsto (fun j : ℕ => Real.log ((j:ℝ)+1)/(j:ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hj1
    apply h.congr
    intro j
    simp
  have hi : Tendsto (fun j : ℕ => ((j:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hj
  have h := (hlog.const_mul (21/Real.log 2)).add (hi.const_mul 5)
  simp only [mul_zero,add_zero] at h
  apply h.congr
  intro j
  unfold budgetError
  ring

theorem budgetError_nonneg (j : ℕ) : 0 ≤ budgetError j := by
  unfold budgetError
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  positivity

theorem cast_natDiv_le (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/ (b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b

theorem log_n_add_two_le {j n : ℕ} (hj : 1 ≤ j) (hn : n < (j+1)^6) :
    Real.log ((n:ℝ)+2) ≤ 7*Real.log ((j:ℝ)+1) := by
  have hpow : 1 ≤ (j+1)^6 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n+2 ≤ (j+1)^6+1 := by omega
  have hta : (j+1)^6+1 ≤ (j+1)^7 := by
    rw [show (j+1)^7 = (j+1)^6*(j+1) by ring, Nat.mul_add, Nat.mul_one]
    have hmul := Nat.le_mul_of_pos_right ((j+1)^6) (show 0<j by omega)
    omega
  have h : ((n:ℝ)+2) ≤ ((j:ℝ)+1)^7 := by exact_mod_cast hn'.trans hta
  have hh := Real.log_le_log (show 0<(n:ℝ)+2 by positivity) h
  rwa [Real.log_pow] at hh

theorem sparse_count_bound {j n : ℕ} (hj : 1≤j) (hn : n < (j+1)^6) :
    (sparseBudget j n:ℝ) ≤ (2:ℝ)^(budgetError j*((j:ℝ)^4+1)) := by
  have hj1 : (1:ℝ)≤j := by exact_mod_cast hj
  have hj0 : 0<(j:ℝ) := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogJ : 0≤Real.log ((j:ℝ)+1) := Real.log_nonneg (by linarith)
  have hlogN : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
  have hpow : ((j:ℝ)^2+1)*(j:ℝ) ≤ 2*((j:ℝ)^4+1) := by
    have h₃ : (j:ℝ)^3≤(j:ℝ)^4 := pow_le_pow_right₀ hj1 (by decide)
    have h₁ : (j:ℝ)≤(j:ℝ)^4 := le_self_pow₀ hj1 (by decide)
    nlinarith
  have hq : (j:ℝ)^2+1 ≤ 2*((j:ℝ)^4+1)/(j:ℝ) := (le_div_iff₀ hj0).2 hpow
  apply (Real.log_le_log_iff (by unfold sparseBudget; positivity) (by positivity)).1
  unfold sparseBudget
  push_cast
  rw [Real.log_pow,Real.log_rpow (by norm_num)]
  push_cast
  calc
    ((j:ℝ)^2+1)*Real.log ((n:ℝ)+2)
       ≤ (2*((j:ℝ)^4+1)/(j:ℝ))*(7*Real.log ((j:ℝ)+1)) :=
         mul_le_mul hq (log_n_add_two_le hj hn) hlogN (by positivity)
    _ ≤ budgetError j*((j:ℝ)^4+1)*Real.log 2 := by
      unfold budgetError
      rw [show (21*Real.log ((j:ℝ)+1)/Real.log 2+5)/(j:ℝ)*((j:ℝ)^4+1)*Real.log 2 =
        ((21*Real.log ((j:ℝ)+1)+5*Real.log 2)*((j:ℝ)^4+1))/(j:ℝ) by
          field_simp [hlog2.ne',hj0.ne']]
      apply (le_div_iff₀ hj0).2
      have hh : (2*((j:ℝ)^4+1)/(j:ℝ))*(7*Real.log ((j:ℝ)+1))*(j:ℝ) =
          14*Real.log ((j:ℝ)+1)*((j:ℝ)^4+1) := by field_simp [hj0.ne']; ring
      rw [hh]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem denseFingerprint_exponent_bound {j n : ℕ} (hj : 1≤j) (hn : j^6≤n) :
    ((j^2+(n+1)/(j+1)+1:ℕ):ℝ) ≤ 3*((n:ℝ)+1)/(j:ℝ) := by
  have hj1 : (1:ℝ)≤j := by exact_mod_cast hj
  have hj0 : 0<(j:ℝ) := by linarith
  have hN : (j:ℝ)^6 ≤ (n:ℝ)+1 := by exact_mod_cast (show j^6≤n+1 by omega)
  have h₁ : (j:ℝ)^2 ≤ ((n:ℝ)+1)/(j:ℝ) := by
    apply (le_div_iff₀ hj0).2
    have h := pow_le_pow_right₀ hj1 (by decide : 3≤6)
    nlinarith
  have h₂ : (1:ℝ) ≤ ((n:ℝ)+1)/(j:ℝ) := by
    apply (le_div_iff₀ hj0).2
    have h := le_self_pow₀ hj1 (by decide : 6≠0)
    nlinarith
  have h₃ : (((n+1)/(j+1):ℕ):ℝ) ≤ ((n:ℝ)+1)/(j:ℝ) := by
    calc
      _ ≤ ((n:ℝ)+1)/((j:ℝ)+1) := by exact_mod_cast (cast_natDiv_le (n+1) (j+1) (by positivity))
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hj0 (by linarith)
  push_cast
  calc
    _ ≤ ((n:ℝ)+1)/(j:ℝ) + ((n:ℝ)+1)/(j:ℝ) + ((n:ℝ)+1)/(j:ℝ) := add_le_add (add_le_add h₁ h₃) h₂
    _ = _ := by ring

theorem denseContainer_exponent_bound {j n : ℕ} (hj : 1≤j) (hn : j^6≤n) :
    (denseContainerBudget j n:ℝ) ≤ ((n:ℝ)+1)/2+5*((n:ℝ)+1)/(j:ℝ) := by
  have hj1 : (1:ℝ)≤j := by exact_mod_cast hj
  have hj0 : 0<(j:ℝ) := by linarith
  have hN : (j:ℝ)^6 ≤ (n:ℝ)+1 := by exact_mod_cast (show j^6≤n+1 by omega)
  have hA := cast_natDiv_le (n+1+j^4) 2 (by decide)
  have hB := cast_natDiv_le ((j+1)*(n+1)) (2*j^2) (by positivity)
  have hC := cast_natDiv_le (n+1) (j+1) (by positivity)
  push_cast at hA hB hC
  have h₁ : (j:ℝ)^4/2 ≤ ((n:ℝ)+1)/(j:ℝ) := by
    apply (le_div_iff₀ hj0).2
    have h := pow_le_pow_right₀ hj1 (by decide : 5≤6)
    have hpow : 0≤(j:ℝ)^5 := by positivity
    nlinarith
  have h₂ : (((j:ℝ)+1)*((n:ℝ)+1))/(2*(j:ℝ)^2) ≤ ((n:ℝ)+1)/(j:ℝ) := by
    have hb : 0<2*(j:ℝ)^2 := by positivity
    apply (div_le_div_iff₀ hb hj0).2
    have hh := mul_nonneg (sub_nonneg.mpr hj1) (mul_nonneg hj0.le (show 0≤(n:ℝ)+1 by positivity))
    nlinarith
  have h₃ : ((n:ℝ)+1)/((j:ℝ)+1) ≤ ((n:ℝ)+1)/(j:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hj0 (by linarith)
  have h₄ : (2:ℝ) ≤ 2*((n:ℝ)+1)/(j:ℝ) := by
    apply (le_div_iff₀ hj0).2
    have h := le_self_pow₀ hj1 (by decide : 6≠0)
    nlinarith
  unfold denseContainerBudget
  push_cast
  calc
    _ ≤ ((n:ℝ)+1+(j:ℝ)^4)/2 + (((j:ℝ)+1)*((n:ℝ)+1))/(2*(j:ℝ)^2) + ((n:ℝ)+1)/((j:ℝ)+1) + 2 :=
       add_le_add (add_le_add (add_le_add hA hB) hC) le_rfl
    _ = ((n:ℝ)+1)/2+((j:ℝ)^4/2) + (((j:ℝ)+1)*((n:ℝ)+1))/(2*(j:ℝ)^2) + ((n:ℝ)+1)/((j:ℝ)+1) + 2 := by ring
    _ ≤ ((n:ℝ)+1)/2 + ((n:ℝ)+1)/(j:ℝ) + ((n:ℝ)+1)/(j:ℝ) + ((n:ℝ)+1)/(j:ℝ) + 2*((n:ℝ)+1)/(j:ℝ) :=
      add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃) h₄
    _ = _ := by ring

theorem dense_count_bound {j n : ℕ} (hj : 1≤j) (hn : j^6≤n)
    (hn' : n < (j+1)^6) :
    (denseBudget j n:ℝ) ≤ (2:ℝ)^((1/2+budgetError j)*((n:ℝ)+1)) := by
  have hj0 : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
  have hlogJ : 0≤Real.log ((j:ℝ)+1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ)≤j)])
  apply (Real.log_le_log_iff (by unfold denseBudget denseFingerprintBudget; positivity) (by positivity)).1
  unfold denseBudget denseFingerprintBudget
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_rpow (by norm_num)]
  push_cast
  have he := denseFingerprint_exponent_bound hj hn
  have hc := denseContainer_exponent_bound hj hn
  have hf := mul_le_mul he (log_n_add_two_le hj hn') hlogN (by positivity : 0≤3*((n:ℝ)+1)/(j:ℝ))
  have hg := mul_le_mul_of_nonneg_right hc hlog2.le
  push_cast at hf
  calc
    _ ≤ (3*((n:ℝ)+1)/(j:ℝ))*(7*Real.log ((j:ℝ)+1))+
        (((n:ℝ)+1)/2+5*((n:ℝ)+1)/(j:ℝ))*Real.log 2 := add_le_add hf hg
    _ = _ := by unfold budgetError; field_simp [hj0.ne',hlog2.ne']; ring

/-- Both prefix-count estimates hold uniformly throughout all sufficiently
large integer blocks j⁶≤n<(j+1)⁶. -/
theorem eventual_prefix_budgets (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, j^6≤n → n<(j+1)^6 →
      (sparseBudget j n:ℝ) ≤ (2:ℝ)^(ε*((j:ℝ)^4+1)) ∧
      (denseBudget j n:ℝ) ≤ (2:ℝ)^((1/2+ε)*((n:ℝ)+1)) := by
  have he := (tendsto_order.1 budgetError_tendsto).2 ε hε
  filter_upwards [he,eventually_ge_atTop (1:ℕ)] with j hj h1 n hn hn'
  refine ⟨(sparse_count_bound h1 hn').trans ?_,(dense_count_bound h1 hn hn').trans ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hj.le (by positivity)
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end NonbasisDimension
