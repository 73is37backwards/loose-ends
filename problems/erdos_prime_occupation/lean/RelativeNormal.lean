module
public import problems.erdos_prime_occupation.lean.JointSum
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def normalApprox (μ V m:ℝ) : ℝ :=
  Real.exp (-((m-μ)^2)/(2*V))/Real.sqrt (2*Real.pi*V)

theorem bounded_div_tendsto_zero (x d:ℕ→ℝ) (D:ℝ)
    (hd:Tendsto d atTop atTop) (hpos:∀ n,0<d n) (hx:∀ n,|x n|≤D) :
    Tendsto (fun n=>x n/d n) atTop (𝓝 0) := by
  have H := tendsto_inv_atTop_zero.comp hd
  have H1 : Tendsto (fun n=>D/d n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul H (a:=D)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun n=>-(D/d n)) atTop (𝓝 0) by simpa using H1.neg) H1
  · exact Eventually.of_forall (fun n=>by rw [←neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp (hx n)).1 (hpos n).le)
  · exact Eventually.of_forall (fun n=>div_le_div_of_nonneg_right (abs_le.mp (hx n)).2 (hpos n).le)

theorem relative_Normal_sequence (d μ V m p:ℕ→ℝ) (D:ℝ) (_hD:0≤D)
    (hd:Tendsto d atTop atTop) (hdpos:∀ n,0<d n)
    (hμ:∀ n,|μ n-d n|≤D) (hV:∀ n,|V n-d n|≤D)
    (hm:∀ n,|m n-d n|≤D) (hVpos:∀ n,1≤V n)
    (hp:∀ n,|p n-normalApprox (μ n) (V n) (m n)|≤5/V n) :
    Tendsto (fun n=>Real.sqrt (2*Real.pi*d n)*p n) atTop (𝓝 1) := by
  have hv : Tendsto V atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.mp hd (b+D)] with n hn
    linarith [(abs_le.mp (hV n)).1]
  have hvpos (n:ℕ) : 0<V n := by linarith [hVpos n]
  have hVr0 := bounded_div_tendsto_zero (fun n=>V n-d n) d D hd hdpos hV
  have hVr : Tendsto (fun n=>V n/d n) atTop (𝓝 1) := by
    have H := hVr0.add_const 1
    have he (n:ℕ) : (V n-d n)/d n+1=V n/d n := by field_simp [(hdpos n).ne']; ring
    simpa only [he,zero_add] using H
  have hR : Tendsto (fun n=>d n/V n) atTop (𝓝 1) := by
    have H := hVr.inv₀ one_ne_zero
    simpa [inv_div] using H
  have hratio : Tendsto (fun n=>Real.sqrt (2*Real.pi*d n)/Real.sqrt (2*Real.pi*V n)) atTop (𝓝 1) := by
    have H := Real.continuous_sqrt.continuousAt.tendsto.comp hR
    have he (n:ℕ) : Real.sqrt (2*Real.pi*d n)/Real.sqrt (2*Real.pi*V n)=Real.sqrt (d n/V n) := by
      rw [←Real.sqrt_div (by exact mul_nonneg (by positivity) (hdpos n).le)]
      congr 1
      field_simp [(hvpos n).ne',Real.pi_pos.ne']
    convert H using 1
    · funext n; exact he n
    · simp
  have hM : ∀ n, |(m n-μ n)^2|≤4*D^2 := by
    intro n
    have A := abs_le.mp (hm n)
    have B := abs_le.mp (hμ n)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0≤2*D-(m n-μ n) by linarith) (show 0≤2*D+(m n-μ n) by linarith)]
  have he0 := bounded_div_tendsto_zero (fun n=>(m n-μ n)^2) V (4*D^2) hv hvpos hM
  have hex : Tendsto (fun n=>Real.exp (-((m n-μ n)^2)/(2*V n))) atTop (𝓝 1) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp (he0.const_mul (-1/2))
    convert H using 1
    · funext n; congr 1; ring
    · simp
  have hMain : Tendsto (fun n=>Real.sqrt (2*Real.pi*d n)*normalApprox (μ n) (V n) (m n)) atTop (𝓝 1) := by
    have H := hratio.mul hex
    convert H using 1
    · funext n; unfold normalApprox; ring
    · norm_num
  have hSqrtD : Tendsto (fun n=>Real.sqrt (d n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hd
  have hInv := tendsto_inv_atTop_zero.comp hSqrtD
  have hErr : Tendsto (fun n=>Real.sqrt (2*Real.pi*d n)*(5/V n)) atTop (𝓝 0) := by
    have H := (hInv.mul hR).const_mul (5*Real.sqrt (2*Real.pi))
    have he (n:ℕ) : Real.sqrt (2*Real.pi*d n)*(5/V n)=
        (5*Real.sqrt (2*Real.pi))*((Real.sqrt (d n))⁻¹*(d n/V n)) := by
      rw [Real.sqrt_mul (by positivity)]
      have hs := Real.sq_sqrt (hdpos n).le
      field_simp [(hvpos n).ne',(Real.sqrt_pos.2 (hdpos n)).ne']
      nlinarith
    simpa [he] using H
  have hdiff : Tendsto (fun n=>Real.sqrt (2*Real.pi*d n)*(p n-normalApprox (μ n) (V n) (m n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
      (fun n=> -(Real.sqrt (2*Real.pi*d n)*(5/V n))) atTop (𝓝 0) by simpa using hErr.neg) hErr
    · exact Eventually.of_forall (fun n=>by
        rw [←mul_neg]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hp n)).1 (Real.sqrt_nonneg _))
    · exact Eventually.of_forall (fun n=>mul_le_mul_of_nonneg_left (abs_le.mp (hp n)).2 (Real.sqrt_nonneg _))
  have H := hMain.add hdiff
  convert H using 1
  · funext n; ring
  · norm_num

theorem relative_Normal_uniform (D ε:ℝ) (hD:0≤D) (hε:0<ε) :
    ∃ K:ℕ, ∀ (d:ℕ), K≤d → 0<d → ∀ μ V m p:ℝ,
      |μ-(d:ℝ)|≤D → |V-(d:ℝ)|≤D → |m-(d:ℝ)|≤D → 1≤V →
      |p-normalApprox μ V m|≤5/V →
      |Real.sqrt (2*Real.pi*(d:ℝ))*p-1|≤ε := by
  by_contra! h
  choose d hd hdpos μ V m p hμ hV hm hVpos hp hbad using h
  have hd' : Tendsto (fun n=>(d n:ℝ)) atTop atTop := tendsto_atTop_mono
    (fun n=>by exact_mod_cast hd n) tendsto_natCast_atTop_atTop
  have H := relative_Normal_sequence (fun n=>(d n:ℝ)) μ V m p D hD hd'
    (fun n=>by exact_mod_cast hdpos n) hμ hV hm hVpos hp
  have E := Metric.tendsto_atTop.mp H ε hε
  obtain ⟨n,hn⟩:=E
  have J := hn n le_rfl
  rw [Real.dist_eq] at J
  exact (not_lt_of_ge (hbad n).le) J

#print axioms relative_Normal_uniform
end
end PrimeOccupation

