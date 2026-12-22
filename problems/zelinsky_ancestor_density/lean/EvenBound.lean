module

public import problems.zelinsky_ancestor_density.lean.ErrorBound

@[expose] public section

open Finset Real Filter
open scoped Topology
namespace ZelinskyAncestor
theorem even_eventual (e:ℕ) (C0 C1:ℝ) (hHR:HR C0 C1) :
    ∀ᶠ X:ℕ in atTop, ((exponentFinset e X).card:ℝ) ≤
      2*base X/(scaleT (lam C1 X):ℝ)^18 := by
  let c := 4*C0*(e+1)*2^e
  have hc : 0 < c := by have := hHR.1; dsimp [c]; positivity
  have hG := logX_tendsto.eventually (log_power_bound (e+18) (1/2) c (by norm_num) hc)
  filter_upwards [hG,eventual_hypotheses C1,error_eventual C1] with X hg h he
  obtain ⟨hx,hloglog,hl,ht,hL,htL⟩ := h
  have hL1 : 1≤L X := (le_max_left _ _).trans hL
  have hLC : C1≤L X := (le_max_right _ _).trans hL
  have htR : (0:ℝ) < scaleT (lam C1 X) := by exact_mod_cast (show 0 < scaleT (lam C1 X) by omega)
  have hLX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hSQ : Real.sqrt (Real.log X)>0 := Real.sqrt_pos.mpr hLX
  have hC0 := hHR.1
  have hC1 := hHR.2.1
  have hLP : 0≤L X+C1 := by linarith
  let P := ∑ r∈range e, (L X+C1)^r/(r.factorial:ℝ)
  have hPnon : 0≤P := sum_nonneg (fun _ _=>by positivity)
  have hP : P≤(e:ℝ)*(2*L X)^e := by
    calc
      _ ≤ ∑ r∈range e, (2*L X)^e := by
        apply sum_le_sum
        intro r hr
        have hle : r≤e := (mem_range.mp hr).le
        have hrfac : (1:ℝ)≤r.factorial := by exact_mod_cast Nat.factorial_pos r
        apply (div_le_self (by positivity) hrfac).trans
        exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith) hle)
      _ = _ := by simp
  have hcnt := count_decomposed (exponentFinset e X) X C0 C1 {e} (fun _=>1)
    hHR hx (by simp) hloglog (even_decomp X e)
  have hf : ∑ j∈({e}:Finset ℕ).filter (fun j=>j < cutoffE X), (1/2:ℝ)^j/((1:ℕ):ℝ)^2*
      (∑ r∈range j, (L X+C1)^r/(r.factorial:ℝ)) ≤ P := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>by positivity)).trans
    simp [P]
    have hpow : (1/2:ℝ)^e≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_left hPnon (by simpa using hpow)
  have hmain : 4*C0*X/Real.log X*P ≤ base X/(scaleT (lam C1 X):ℝ)^18 := by
    have hh : 4*C0*P*(scaleT (lam C1 X):ℝ)^18≤Real.sqrt (Real.log X) := by
      calc
        _ ≤ 4*C0*((e:ℝ)*(2*L X)^e)*(L X)^18 := by gcongr
        _ = 4*C0*(e:ℝ)*2^e*(L X)^(e+18) := by rw [pow_add,mul_pow]; ring
        _ ≤ c*(L X)^(e+18) := by dsimp [c];gcongr;linarith
        _ ≤ _ := by simpa [L,Real.sqrt_eq_rpow] using hg
    unfold base
    rw [div_div,div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hLX (by positivity)).2
    have hsq := Real.sq_sqrt hLX.le
    have hmul := mul_le_mul_of_nonneg_right hh (show 0≤(X:ℝ)*Real.sqrt (Real.log X) by positivity)
    calc
      _ = (4*C0*P*(scaleT (lam C1 X):ℝ)^18)*(X*Real.sqrt (Real.log X)) := by ring
      _ ≤ _ := hmul
      _ = _ := by rw [←hsq]; rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
  have hmul := mul_le_mul_of_nonneg_left hf (show 0≤4*C0*X/Real.log X by positivity)
  change _ ≤ 4*C0*X/Real.log X* (∑ j∈({e}:Finset ℕ).filter (fun j=>j < cutoffE X), (1/2:ℝ)^j/((1:ℕ):ℝ)^2*
      (∑ r∈range j, (L X+C1)^r/(r.factorial:ℝ)))+_+_+_ at hcnt
  unfold error at he
  ring_nf at hcnt hmul hmain he ⊢
  linarith
#print axioms even_eventual
end ZelinskyAncestor
