module

public import problems.zelinsky_ancestor_density.lean.AssembleCount
public import problems.zelinsky_ancestor_density.lean.ScaleReal

@[expose] public section

open Nat Real Finset Filter
open scoped Topology
namespace ZelinskyAncestor
open ZelinskyPrimitive
noncomputable def L (X:ℕ) : ℝ := Real.log (Real.log X)
noncomputable def lam (C1:ℝ) (X:ℕ) := (L X+C1)/2
noncomputable def base (X:ℕ) : ℝ := (X:ℝ)/Real.sqrt (Real.log X)
noncomputable def error (X:ℕ) : ℝ := 2*(X.sqrt:ℝ)+(X:ℝ)/2^cutoffE X+(X:ℝ)/cutoffB X

theorem exp_lam (C1:ℝ) {X:ℕ} (hX:1 < X) :
    Real.exp (lam C1 X)=Real.exp (C1/2)*Real.sqrt (Real.log X) := by
  have hp : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  rw [lam,L,add_div,add_comm,Real.exp_add]
  congr 1
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp.le,←Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(Real.log (Real.log X)/2)=Real.log (Real.log X) by ring,Real.exp_log hp]

theorem odd_bound_explicit (X:ℕ) (C0 C1:ℝ) (hHR:HR C0 C1)
    (hx:4≤X) (hloglog:0≤Real.log (Real.log X/2)+C1)
    (hl:0≤lam C1 X) (ht:2≤scaleT (lam C1 X)) :
    ((oddAncestorFinset X).card:ℝ)≤
      (4*C0*Real.exp (C1/2)*(3+36*(64*(131072:ℝ))^3))*base X/(scaleT (lam C1 X):ℝ)^18 + error X := by
  let l := lam C1 X
  let t := scaleT l
  let K : ℝ := 131072
  have hs := scaleT_bounds hl (by omega : 1≤scaleT (lam C1 X))
  have htR : (0:ℝ) < t := by exact_mod_cast (show 0 < scaleT (lam C1 X) by omega)
  have hc := count_decomposed (oddAncestorFinset X) X C0 C1 (range (X+1)) De hHR hx De_pos hloglog (odd_decomp X)
  have hw := weighted_total_scale t (X+1) l K ht hs.1 hs.2 (by norm_num) de se (fun e=>⟨(ds_pos e).1,(ds_spec e).1⟩)
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hterm (e:ℕ) :
      (1/2:ℝ)^e/(De e:ℝ)^2*(∑ r∈range e, (L X+C1)^r/(r.factorial:ℝ)) =
        Real.exp l*(wpm l e / ((e+1:ℕ):ℝ) / (de e:ℝ)) := by
    have hh := wpm_hr_identity l e
    have h2l : 2*l=L X+C1 := by dsimp [l,lam];ring
    rw [h2l] at hh
    have hD : (De e:ℝ)^2=((e+1:ℕ):ℝ)*(de e:ℝ) := by exact_mod_cast De_sq e
    rw [hD]
    calc
      _ = ((1/2:ℝ)^e*(∑ r∈range e, (L X+C1)^r/(r.factorial:ℝ)))/(((e+1:ℕ):ℝ)*(de e:ℝ)) := by ring
      _ = _ := by rw [hh];ring
  have hsum : ∑ e∈(range (X+1)).filter (fun e=>e < cutoffE X),
      (1/2:ℝ)^e/(De e:ℝ)^2*(∑ r∈range e, (L X+C1)^r/(r.factorial:ℝ)) ≤
      Real.exp l*(3+36*(64*K)^3)/(t:ℝ)^18 := by
    simp only [hterm]
    rw [←mul_sum,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun e _ _=>?_)).trans hw
    exact div_nonneg (div_nonneg (wpm_nonneg hl e) (by positivity)) (by positivity)
  have hC0 := hHR.1
  change _ ≤ _ * base X/(t:ℝ)^18 + error X
  change ((oddAncestorFinset X).card:ℝ)≤4*C0*X/Real.log X*
    (∑ e∈(range (X+1)).filter (fun e=>e < cutoffE X),
      (1/2:ℝ)^e/(De e:ℝ)^2*(∑ r∈range e, (L X+C1)^r/(r.factorial:ℝ)))+_+_+_ at hc
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0≤4*C0*X/Real.log X by positivity)
  have hfactor : (4*C0*X/Real.log X)*(Real.exp l*(3+36*(64*K)^3)/(t:ℝ)^18)=
      (4*C0*Real.exp (C1/2)*(3+36*(64*K)^3))*base X/(t:ℝ)^18 := by
    rw [show Real.exp l=Real.exp (C1/2)*Real.sqrt (Real.log X) from exp_lam C1 (by omega)]
    unfold base
    have hsq := Real.sq_sqrt hlog.le
    have hsqrt := Real.sqrt_pos.2 hlog
    field_simp
    rw [←hsq,Real.sq_sqrt (sq_nonneg _)]
  rw [hfactor] at hmul
  unfold error
  linarith
#print axioms odd_bound_explicit
end ZelinskyAncestor
