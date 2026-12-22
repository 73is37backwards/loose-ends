module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Oscillatory
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.MertensCore

@[expose] public section
namespace Occupancy
open MeasureTheory Set intervalIntegral Finset
open scoped BigOperators
noncomputable section

/-- Subtype weights and log-prime coordinates are identified with the
cumulative Mertens difference, including the open lower endpoint. -/
theorem prime_tail_eq (H : ℕ) (hH:2≤H) {z t : ℝ} (hz:Real.log H≤z) (hzt:z≤t) :
    recipTail (fun i : ↑(tailPrimes H t)=>1/(i.val:ℝ))
      (fun i=>Real.log i.val) z=primeRecipLog t-primeRecipLog z := by
  classical
  rw [primeRecipLog_sub z t hzt]
  have hEq : (tailPrimes H t).filter (fun p:ℕ=>z<Real.log p) =
      (logPrimes t).filter (fun p:ℕ=>z<Real.log p) := by
    ext p
    simp only [mem_filter,mem_tailPrimes,mem_logPrimes]
    constructor
    · rintro ⟨⟨hp,_,ht⟩,hz'⟩
      exact ⟨⟨hp,ht⟩,hz'⟩
    · rintro ⟨⟨hp,ht⟩,hz'⟩
      have hh : Real.log (H:ℝ)<Real.log (p:ℝ) := hz.trans_lt hz'
      have hHp := (Real.log_lt_log_iff (by exact_mod_cast (show 0<H by omega))
        (by exact_mod_cast hp.pos)).mp hh
      exact ⟨⟨hp,by exact_mod_cast hHp,ht⟩,hz'⟩
  rw [←hEq]
  unfold recipTail
  rw [sum_filter,sum_filter,←sum_attach (s:=tailPrimes H t)]
  rfl

theorem prime_tail_error (H : ℕ) (hH:2≤H) {C K z t : ℝ}
    (hK:∀ s≥Real.log 2,|primeRecipLog s-Real.log s-C|≤K/s^2)
    (hz:Real.log H≤z) (hzt:z≤t) :
    |recipTail (fun i : ↑(tailPrimes H t)=>1/(i.val:ℝ))
      (fun i=>Real.log i.val) z-(Real.log t-Real.log z)|≤K/t^2+K/z^2 := by
  rw [prime_tail_eq H hH hz hzt]
  have h2H : Real.log 2≤Real.log (H:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hH)
  have he : primeRecipLog t-primeRecipLog z-(Real.log t-Real.log z) =
      (primeRecipLog t-Real.log t-C)-(primeRecipLog z-Real.log z-C) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (hK t (h2H.trans (hz.trans hzt))) (hK z (h2H.trans hz)))

/-- A single constant bounds all logarithmic grid means, uniformly in the
upper cutoff, as well as both required oscillatory cosines. -/
theorem quantitative_tail_controls (H:ℕ) (hH:2≤H) (T:ℝ) (hT:0<T)
    (hM:MertensRecipQuant) :
    ∃ M:ℝ,0≤M ∧
      (∀ (t:ℝ) (j:ℕ), Real.log H≤t*Real.exp (-(j:ℝ)) →
        |recipTail (fun i:↑(tailPrimes H t)=>1/(i.val:ℝ)) (fun i=>Real.log i.val)
          (t*Real.exp (-(j:ℝ)))-(j:ℝ)|≤M) ∧
      (∀ (z t θ:ℝ), Real.log H≤z → z≤t → 0<θ → θ≤2*T → 1≤θ*z →
        |∑ i∈univ.filter (fun i : ↑(tailPrimes H t)=>z<Real.log i.val),
          (1/(i.val:ℝ))*Real.cos (θ*Real.log i.val)|≤M) := by
  obtain ⟨C,K,hK0,hK⟩:=hM
  have hHlog : 0<Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast (show 1<H by omega))
  let M := 2+2*K/(Real.log (H:ℝ))^2+2*T*K/Real.log (H:ℝ)
  refine ⟨M,by positivity,?_,?_⟩
  · intro t j hz
    let z:=t*Real.exp (-(j:ℝ))
    have hz0 : 0<z := hHlog.trans_le hz
    have ht0 : 0<t := pos_of_mul_pos_left hz0 (Real.exp_pos _).le
    have hex : Real.exp (-(j:ℝ))≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hzt : z≤t := by
      change t*Real.exp (-(j:ℝ))≤t
      simpa using mul_le_mul_of_nonneg_left hex ht0.le
    have hlog : Real.log t-Real.log z=(j:ℝ) := by
      rw [show z=t*Real.exp (-(j:ℝ)) from rfl,Real.log_mul ht0.ne' (Real.exp_pos _).ne',Real.log_exp]
      ring
    have HE := prime_tail_error H hH hK hz hzt
    rw [hlog] at HE
    change |_ - (j:ℝ)|≤M
    have H1 : K/t^2≤K/(Real.log (H:ℝ))^2 := div_le_div_of_nonneg_left hK0
      (by positivity) (pow_le_pow_left₀ hHlog.le (hz.trans hzt) _)
    have H2 : K/z^2≤K/(Real.log (H:ℝ))^2 := div_le_div_of_nonneg_left hK0
      (by positivity) (pow_le_pow_left₀ hHlog.le hz _)
    have hnon : 0≤2*T*K/Real.log (H:ℝ) := by positivity
    apply HE.trans
    unfold M
    rw [mul_div_assoc]
    linarith
  · intro z t θ hz hzt hθ hθT hcut
    have hz0 := hHlog.trans_le hz
    have h := oscillatory_tail_bound (fun i:↑(tailPrimes H t)=>1/(i.val:ℝ))
      (fun i=>Real.log i.val) z t θ K hz0 hzt hθ hcut hK0
      (fun i=>(mem_tailPrimes.mp i.property).2.2)
      (fun s hs=>prime_tail_error H hH hK (hz.trans hs.1) hs.2)
    apply h.trans
    unfold M
    have H1 : 2*K/z^2≤2*K/(Real.log (H:ℝ))^2 := div_le_div_of_nonneg_left
      (by positivity) (by positivity) (pow_le_pow_left₀ hHlog.le hz _)
    have H2 : θ*K/z≤2*T*K/Real.log (H:ℝ) := by
      apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθT hK0) hz0.le)
      exact div_le_div_of_nonneg_left (by positivity) hHlog hz
    linarith

#print axioms prime_tail_eq
#print axioms quantitative_tail_controls
end
end Occupancy

