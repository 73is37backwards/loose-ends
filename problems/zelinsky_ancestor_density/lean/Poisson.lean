module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open scoped NNReal
open Real Nat Finset
namespace ZelinskyAncestor
noncomputable def ppm (l : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-l)*l^r/(r.factorial : ℝ)

theorem ppm_nonneg {l : ℝ} (hl : 0≤l) (r : ℕ) : 0≤ppm l r := by
  unfold ppm
  positivity

theorem ppm_succ (l : ℝ) (r : ℕ) : ppm l (r+1)*(r+1) = ppm l r*l := by
  rw [ppm,ppm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

theorem ppm_le_mode {l : ℝ} (hl : 0≤l) (r : ℕ) :
    ppm l r ≤ ppm l ⌊l⌋₊ := by
  let m := ⌊l⌋₊
  have hm : (m:ℝ) ≤ l := Nat.floor_le hl
  have hml : l < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hinc (n : ℕ) (hn : n < m) : ppm l n≤ppm l (n+1) := by
    have hh : (n:ℝ)+1 ≤ l := by exact (by exact_mod_cast hn : (n:ℝ)+1 ≤ m).trans hm
    have hr := ppm_succ l n
    have hp := ppm_nonneg hl n
    nlinarith
  have hdec (n : ℕ) (hn : m ≤ n) : ppm l (n+1)≤ppm l n := by
    have hh : l ≤ (n:ℝ)+1 := by exact hml.le.trans (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hr := ppm_succ l n
    have hp := ppm_nonneg hl n
    nlinarith
  by_cases hh : r ≤ m
  · exact monotoneOn_of_le_succ Set.ordConnected_Iic (fun n _ _ hn' => hinc n (by simpa [Nat.succ_eq_add_one,Nat.succ_le_iff] using hn')) (show r∈Set.Iic m from hh) (show m∈Set.Iic m by simp) hh
  · exact antitoneOn_of_succ_le Set.ordConnected_Ici (fun n _ hn _ => hdec n hn) (show m∈Set.Ici m by simp) (show r∈Set.Ici m from le_of_not_ge hh) (le_of_not_ge hh)

theorem ppm_bound_at_positive {l : ℝ} (hl : 0 < l) {r : ℕ} (hr : 0 < r) :
    ppm l r ≤ 1 / Real.sqrt (2*Real.pi*r) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hs : 0 < Real.sqrt (2*Real.pi*r) := by positivity
  have hE : Real.exp (-l)*l^r ≤ ((r:ℝ)/Real.exp 1)^r := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_pow,Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_exp]
    have h := Real.log_le_sub_one_of_pos (show 0 < l/(r:ℝ) by positivity)
    rw [Real.log_div hl.ne' hp.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have hh : (r:ℝ)*(l/r-1)=l-r := by field_simp
    rw [hh] at h'
    linarith
  rw [ppm]
  apply (div_le_div_iff₀ (by positivity) hs).mpr
  rw [one_mul]
  calc
    _ ≤ ((r:ℝ)/Real.exp 1)^r * Real.sqrt (2*Real.pi*r) :=
      mul_le_mul_of_nonneg_right hE hs.le
    _ ≤ _ := by simpa [mul_comm] using Stirling.le_factorial_stirling r

theorem ppm_uniform {l : ℝ} (hl : 2≤l) (r : ℕ) :
    ppm l r ≤ 1 / Real.sqrt l := by
  let m := ⌊l⌋₊
  have hm : (m:ℝ)≤l := Nat.floor_le (by linarith)
  have hml : l < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmpos : 0 < m := by
    by_contra hn
    have hz : m=0 := by omega
    rw [hz] at hml
    norm_num at hml
    linarith
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hmpos
  have hbig : l≤2*Real.pi*(m:ℝ) := by
    nlinarith [Real.pi_gt_three]
  exact (ppm_le_mode (by linarith) r).trans ((ppm_bound_at_positive (by linarith) hmpos).trans
    (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt hbig)))

theorem ppm_hasSum (l : ℝ) (hl : 0≤l) : HasSum (ppm l) 1 := by
  exact ProbabilityTheory.hasSum_one_poissonMeasure (⟨l,hl⟩ : ℝ≥0)

noncomputable def wpm (l : ℝ) (e : ℕ) : ℝ :=
  ∑ r ∈ range e, ppm l r*(1/2:ℝ)^(e-r)

theorem wpm_nonneg {l : ℝ} (hl : 0≤l) (e : ℕ) : 0≤wpm l e := by
  apply sum_nonneg
  intro r _
  exact mul_nonneg (ppm_nonneg hl r) (by positivity)

theorem geom_range_le_one (e : ℕ) : ∑ r ∈ range e, (1/2:ℝ)^(e-r) ≤ 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    have h : ∑ r ∈ range e, (1/2:ℝ)^(e+1-r) =
        (∑ r ∈ range e, (1/2:ℝ)^(e-r))*(1/2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r hr
      have hh := mem_range.mp hr
      rw [show e+1-r=e-r+1 by omega,pow_succ]
    rw [h]
    norm_num
    linarith

theorem wpm_uniform {l : ℝ} (hl : 2≤l) (e : ℕ) : wpm l e≤1/Real.sqrt l := by
  calc
    _ ≤ ∑ r ∈ range e, (1/Real.sqrt l)*(1/2:ℝ)^(e-r) := by
      apply sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_right (ppm_uniform hl r) (by positivity)
    _ = (1/Real.sqrt l)*(∑ r ∈ range e, (1/2:ℝ)^(e-r)) := (mul_sum ..).symm
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left (geom_range_le_one e) (show 0≤1/Real.sqrt l by positivity)
#print axioms wpm_uniform

theorem wpm_succ (l : ℝ) (e : ℕ) :
    wpm l (e+1)=(wpm l e + ppm l e)/2 := by
  rw [wpm,sum_range_succ,wpm,add_div]
  congr 1
  · rw [show (∑ r ∈ range e, ppm l r * (1/2:ℝ) ^ (e-r))/2 = (∑ r ∈ range e, ppm l r * (1/2:ℝ) ^ (e-r))*2⁻¹ by ring, sum_mul]
    apply sum_congr rfl
    intro r hr
    rw [show e+1-r=e-r+1 by have := mem_range.mp hr; omega,pow_succ]
    ring
  · norm_num; ring
theorem wpm_zero (l : ℝ) : wpm l 0=0 := by simp [wpm]

theorem ppm_mgf_partial {l : ℝ} (hl : 0≤l) (q : ℝ) (hq : 0≤q) (N : ℕ) :
    ∑ e ∈ range N, ppm l e*q^e ≤ Real.exp (l*(q-1)) := by
  have hh : HasSum (fun e => ppm l e*q^e) (Real.exp (l*(q-1))) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (l*q)).mul_left (Real.exp (-l))
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add] at H
    convert H using 1
    · ext e
      simp only [ppm,mul_pow]
      ring
    · congr 1
      ring
  rw [← hh.tsum_eq]
  exact hh.summable.sum_le_tsum _ (fun e _ => mul_nonneg (ppm_nonneg hl e) (pow_nonneg hq e))

theorem wpm_mgf_partial {l q : ℝ} (hl : 0≤l) (hq : 0≤q) (h2 : q < 2) (N : ℕ) :
    ∑ e ∈ range N, wpm l e*q^e ≤ q/(2-q)*Real.exp (l*(q-1)) := by
  let A (N : ℕ) := ∑ e ∈ range N, wpm l e*q^e
  let B (N : ℕ) := ∑ e ∈ range N, ppm l e*q^e
  have hstep (n : ℕ) : A (n+1)=q/2*(A n + B n) := by
    induction n with
    | zero => simp [A,B,wpm_zero]
    | succ n ih =>
      have hA (e : ℕ) : A (e+1)=A e+wpm l e*q^e := by simp [A,sum_range_succ]
      have hB (e : ℕ) : B (e+1)=B e+ppm l e*q^e := by simp [B,sum_range_succ]
      rw [hA (n+1),hA n,hB n,wpm_succ,pow_succ]
      rw [hA n] at ih
      ring_nf at ih ⊢
      linarith
  cases N with
  | zero => simp; positivity
  | succ N =>
    change A (N+1) ≤ _
    have hmono : A N≤A (N+1) := by
      simp only [A,sum_range_succ]
      linarith [mul_nonneg (wpm_nonneg hl N) (pow_nonneg hq N)]
    have hB := ppm_mgf_partial hl q hq N
    change B N≤_ at hB
    have hh := mul_le_mul_of_nonneg_left (add_le_add hmono hB) (by linarith : 0≤q/2)
    rw [←hstep] at hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith : 0 < 2-q)).mpr
    nlinarith

theorem wpm_centered_mgf {l s : ℝ} (hl : 0≤l) (hs : |s|≤1/4) (N : ℕ) :
    ∑ e ∈ range N, wpm l e*Real.exp (s*((e:ℝ)-l)) ≤ 3*Real.exp (l*s^2) := by
  have hh := Real.abs_exp_sub_one_sub_id_le (show |s|≤1 by linarith)
  have he := (abs_le.mp hh).2
  have hs' := abs_le.mp hs
  have hsq : s^2≤1/16 := by nlinarith
  have hex : Real.exp s≤3/2 := by linarith
  have hm := wpm_mgf_partial hl (Real.exp_pos s).le (show Real.exp s < 2 by linarith) N
  have hsum : ∑ e ∈ range N, wpm l e*Real.exp (s*((e:ℝ)-l)) =
      (∑ e ∈ range N, wpm l e*(Real.exp s)^e)*Real.exp (-s*l) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro e _
    rw [show s*((e:ℝ)-l)=e*s+(-s*l) by ring,Real.exp_add,Real.exp_nat_mul]
    ring
  rw [hsum]
  apply (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans
  have hfrac : Real.exp s/(2-Real.exp s)≤3 := by
    apply (div_le_iff₀ (by linarith : 0 < 2-Real.exp s)).mpr
    linarith
  rw [mul_assoc, ←Real.exp_add]
  apply mul_le_mul hfrac _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left he hl]

theorem wpm_tail {l s A : ℝ} (hl : 0≤l) (hs : |s|≤1/4) (N : ℕ)
    (F : Finset ℕ) (hF : F⊆range N)
    (htail : ∀ e∈F, A ≤ s*((e:ℝ)-l)) :
    ∑ e∈F, wpm l e ≤ 3*Real.exp (l*s^2-A) := by
  have h1 : (∑ e∈F, wpm l e)*Real.exp A ≤ ∑ e∈F, wpm l e*Real.exp (s*((e:ℝ)-l)) := by
    rw [sum_mul]
    exact sum_le_sum (fun e he => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htail e he)) (wpm_nonneg hl e))
  have h2 : (∑ e∈F, wpm l e*Real.exp (s*((e:ℝ)-l))) ≤ ∑ e∈range N, wpm l e*Real.exp (s*((e:ℝ)-l)) :=
    sum_le_sum_of_subset_of_nonneg hF (fun e _ _ => mul_nonneg (wpm_nonneg hl e) (Real.exp_pos _).le)
  have h := h1.trans (h2.trans (wpm_centered_mgf hl hs N))
  have h' := (le_div_iff₀ (Real.exp_pos A)).2 h
  rw [mul_div_assoc,←Real.exp_sub] at h'
  exact h'
#print axioms wpm_tail
end ZelinskyAncestor
