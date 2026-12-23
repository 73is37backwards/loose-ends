module

public import problems.erdos_prime_occupation.lean.Convolution
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section
namespace ErdosPrimeTargets
open Finset Filter Real Nat Asymptotics
open scoped BigOperators Topology
noncomputable section

/-- Exact Wallis identity giving the central-binomial asymptotic. -/
theorem centralWeight_wallis (n:ℕ) :
    Wallis.W n*(2*(n:ℝ)+1)*(centralWeight n)^2=1 := by
  have H := Nat.choose_mul_factorial_mul_factorial (n:=2*n) (k:=n) (by omega)
  rw [show 2*n-n=n by omega,←Nat.centralBinom_eq_two_mul_choose] at H
  have H' : (Nat.centralBinom n:ℝ)*(Nat.factorial n:ℝ)^2=(Nat.factorial (2*n):ℝ) := by
    have H'' : (Nat.centralBinom n:ℝ)*(Nat.factorial n:ℝ)*(Nat.factorial n:ℝ)=(Nat.factorial (2*n):ℝ) := by exact_mod_cast H
    linear_combination H''
  rw [Wallis.W_eq_factorial_ratio,←H']
  unfold centralWeight
  have hp : (2:ℝ)^(4*n)=((4:ℝ)^n)^2 := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  rw [hp]
  field_simp [show (Nat.centralBinom n:ℝ)≠0 by exact_mod_cast Nat.centralBinom_ne_zero n,
    show (Nat.factorial n:ℝ)≠0 by positivity]

theorem centralWeight_sqrt_limit :
    Tendsto (fun n:ℕ=>Real.sqrt ((n:ℝ)+1)*centralWeight n) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  have Hratio : Tendsto (fun n:ℕ=>((n:ℝ)+1)/(2*(n:ℝ)+1)) atTop (𝓝 (1/2)) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub Stirling.tendsto_self_div_two_mul_self_add_one
    convert H using 1
    · funext n
      field_simp
      ring
    · norm_num
  have H := Hratio.div Wallis.tendsto_W_nhds_pi_div_two (by positivity)
  have he (n:ℕ) : ((n:ℝ)+1)/(2*(n:ℝ)+1)/Wallis.W n=((n:ℝ)+1)*(centralWeight n)^2 := by
    have H' := centralWeight_wallis n
    field_simp [ne_of_gt (Wallis.W_pos n)]
    nlinarith
  have Hcentral : Tendsto (fun n:ℕ=>((n:ℝ)+1)*(centralWeight n)^2) atTop (𝓝 ((1/2:ℝ)/(Real.pi/2))) :=
    H.congr' (Eventually.of_forall he)
  have HH := (Real.continuous_sqrt.continuousAt.tendsto).comp Hcentral
  have helimit : Real.sqrt ((1/2:ℝ)/(Real.pi/2))=1/Real.sqrt Real.pi := by
    rw [show (1/2:ℝ)/(Real.pi/2)=1/Real.pi by field_simp,Real.sqrt_div (by norm_num),Real.sqrt_one]
  rw [helimit] at HH
  convert HH using 1
  funext n
  simp only [Function.comp_apply]
  rw [Real.sqrt_mul (by positivity : 0≤(n:ℝ)+1),Real.sqrt_sq (centralWeight_nonneg n)]

theorem gapWeight_sqrt_limit :
    Tendsto (fun d:ℕ=>Real.sqrt (d:ℝ)*gapWeight d) atTop (𝓝 (1/Real.sqrt Real.pi)) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  simpa only [gapWeight_succ,Nat.cast_add,Nat.cast_one] using centralWeight_sqrt_limit

theorem gapWeight_sqrt_bounds :
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ d:ℕ,0<d→
      c≤Real.sqrt (d:ℝ)*gapWeight d ∧ Real.sqrt (d:ℝ)*gapWeight d≤C := by
  let L:=1/Real.sqrt Real.pi
  have hL : 0<L := by unfold L; positivity
  have H := (Metric.tendsto_nhds.mp gapWeight_sqrt_limit) (L/2) (by positivity)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  let s:Finset ℝ := ((Icc 1 (N+1)).image (fun d:ℕ=>Real.sqrt (d:ℝ)*gapWeight d))∪{L/2,2*L}
  have hs:s.Nonempty := ⟨L/2,by simp [s]⟩
  have hspos : ∀ a∈s,0<a := by
    intro a ha
    simp only [s,mem_union,mem_image,mem_insert,mem_singleton] at ha
    rcases ha with ⟨d,hd,rfl⟩|h|h
    · have hd0:0<d := by have:1≤d:=(mem_Icc.mp hd).1;omega
      rw [show d=(d-1)+1 by omega,gapWeight_succ]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (centralWeight_pos _)
    · rw [h];positivity
    · rw [h];positivity
  refine ⟨s.min' hs,s.max' hs,hspos _ (min'_mem _ _),hspos _ (max'_mem _ _),?_⟩
  intro d hd
  by_cases h:d≤N+1
  · have hd' : Real.sqrt (d:ℝ)*gapWeight d∈s := by
      exact mem_union_left _ (mem_image.mpr ⟨d,mem_Icc.mpr ⟨by omega,h⟩,rfl⟩)
    exact ⟨min'_le _ _ hd',le_max' _ _ hd'⟩
  · have HH := hN d (by omega)
    rw [Real.dist_eq] at HH
    have H' := abs_lt.mp HH
    have h1:L/2∈s := by simp [s]
    have h2:2*L∈s := by simp [s]
    exact ⟨(min'_le _ _ h1).trans (by linarith),
      (by linarith : Real.sqrt (d:ℝ)*gapWeight d≤2*L).trans (le_max' _ _ h2)⟩

/-- The normalized shifted binomial cumulative coefficient tends to 1/m!. -/
theorem even_gap_limit (m:ℕ) :
    Tendsto (fun N:ℕ=>(∑ d∈gapTuples (2*m) N,∏i,gapWeight (d i))/(N:ℝ)^m)
      atTop (𝓝 (1/(m.factorial:ℝ))) := by
  have H := isEquivalent_choose m
  have hz : ∀ᶠ n:ℕ in atTop, ((n:ℝ)^m/(m.factorial:ℝ))≠0 :=
    eventually_atTop.mpr ⟨1,fun n hn=>by
      have hd:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
      exact ne_of_gt (div_pos (pow_pos hd _) (by positivity))⟩
  rw [isEquivalent_iff_tendsto_one hz] at H
  have HH := H.div_const (m.factorial:ℝ)
  have H0 : Tendsto (fun n:ℕ=>(n.choose m:ℝ)/(n:ℝ)^m) atTop (𝓝 (1/(m.factorial:ℝ))) := by
    apply HH.congr'
    exact eventually_atTop.mpr ⟨1,fun n hn=>by
      have h:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
      change ((n.choose m:ℝ)/((n:ℝ)^m/(m.factorial:ℝ)))/(m.factorial:ℝ)=(n.choose m:ℝ)/(n:ℝ)^m
      field_simp
    ⟩
  have Hr := (tendsto_natCast_div_add_atTop (m:ℝ)).pow m
  have Hmul := H0.mul Hr
  rw [one_pow,mul_one] at Hmul
  apply (tendsto_add_atTop_iff_nat m).1
  apply Hmul.congr'
  exact eventually_atTop.mpr ⟨max m 1,fun n hn=>by
    have hn0:(0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hnm : 2*m≤n+m := by omega
    change (n.choose m:ℝ)/(n:ℝ)^m*((n:ℝ)/((n:ℝ)+m))^m =
      (∑ d∈gapTuples (2*m) (n+m),∏i,gapWeight (d i))/((n+m:ℕ):ℝ)^m
    rw [even_gap_exact m (n+m) hnm,add_tsub_cancel_right,Nat.cast_add,div_pow]
    field_simp
  ⟩

#print axioms gapWeight_sqrt_limit
#print axioms gapWeight_sqrt_bounds
#print axioms even_gap_limit
end
end ErdosPrimeTargets

