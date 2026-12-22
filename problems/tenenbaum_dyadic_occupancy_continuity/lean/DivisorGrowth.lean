module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Empirical
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Occupancy
noncomputable section

def reciprocalTau (n:ℕ) : ℝ := 1/(n.divisors.card:ℝ)

theorem reciprocalTau_nonneg (n:ℕ) : 0≤reciprocalTau n := by unfold reciprocalTau;positivity

theorem reciprocalTau_le_one (n:ℕ) : reciprocalTau n≤1 := by
  by_cases hn : n=0
  · simp [hn,reciprocalTau]
  · have H : 1≤n.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩⟩
    exact (div_le_one (by positivity : 0<(n.divisors.card:ℝ))).mpr (by exact_mod_cast H)

theorem smoothPart_dvd {ι:Type*} [Fintype ι] [DecidableEq ι] (p:ι→ℕ)
    (hp:∀ i,(p i).Prime) (hinj:Function.Injective p) (n:ℕ) (hn:0<n) :
    smoothPart p n ∣ n := by
  unfold smoothPart
  have H (s:Finset ι) : (∏ i∈s,p i^(n.factorization (p i)))∣n := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (((hp i).pow_dvd_iff_le_factorization hn.ne').mpr le_rfl) ih
      exact Nat.Coprime.prod_right (fun j hj=>Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun he=>hi (hinj he ▸ hj)))
  exact H Finset.univ

theorem tau_model {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℕ) (hp:∀ i,(p i).Prime) (hinj:Function.Injective p) (k:ι→ℕ) :
    (smoothModel p k).divisors.card=∏ i,(k i+1) := by
  unfold smoothModel
  have H (s:Finset ι) : (∏ i∈s,p i^(k i)).divisors.card=∏ i∈s,(k i+1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,divisor_count_mul,ih,Nat.divisors_prime_pow (hp i),Finset.card_map,Finset.card_range]
      exact Nat.Coprime.prod_right (fun j hj=>Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun he=>hi (hinj he ▸ hj)))
  exact H Finset.univ

theorem reciprocalTau_le_smooth {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℕ) (hp:∀ i,(p i).Prime) (hinj:Function.Injective p) (n:ℕ) (hn:0<n) :
    reciprocalTau n≤reciprocalTau (smoothPart p n) := by
  have hd := smoothPart_dvd p hp hinj n hn
  have hcard := Finset.card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd)
  have hc : 0<smoothPart p n := Nat.pos_of_dvd_of_pos hd hn
  have hcard' : 0<(smoothPart p n).divisors.card :=
    Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hc.ne'⟩⟩
  unfold reciprocalTau
  exact one_div_le_one_div_of_le (by exact_mod_cast hcard') (by exact_mod_cast hcard)

theorem geometric_reciprocal_le (p:ℕ) (hp:2≤p) :
    (∫ k:ℕ,1/((k:ℝ)+1) ∂(geometricMeasure (primeParam p hp))) ≤ 1-1/(2*(p:ℝ)) := by
  let μ:=geometricMeasure (primeParam p hp)
  let f : ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have hfi : Integrable f μ := Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
    (ae_of_all _ (fun k=>by
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/((k:ℝ)+1))]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])))
  let A : Set ℕ := {0}
  have ha : MeasurableSet A := measurableSet_singleton _
  have hcomp : (∫ k in Aᶜ,f k ∂μ) ≤ μ.real Aᶜ/2 := by
    have H := norm_integral_le_of_norm_le_const (μ:=μ.restrict Aᶜ) (C:=1/2) (f:=f) ?_
    · have h := le_abs_self (∫ k in Aᶜ,f k ∂μ)
      exact h.trans (by simpa [Real.norm_eq_abs,measureReal_restrict_apply MeasurableSet.univ,div_eq_mul_inv,mul_comm] using H)
    · rw [ae_restrict_iff' ha.compl]
      apply ae_of_all
      intro k hk
      have hk' : 1≤k := by
        have : k≠0 := hk
        omega
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/((k:ℝ)+1))]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by norm_num; exact_mod_cast (show 2≤k+1 by omega))
  change (∫ k,f k ∂μ) ≤ _
  rw [←integral_add_compl ha hfi]
  change (∫ k in {0},f k ∂μ)+(∫ k in Aᶜ,f k ∂μ) ≤ _
  rw [integral_singleton]
  dsimp [f]
  rw [show μ.real {0}=1-1/(p:ℝ) from by simpa using geometric_singleton_real p hp 0]
  have hmass : μ.real Aᶜ=1/(p:ℝ) := by
    rw [measureReal_compl ha,probReal_univ]
    dsimp [A,μ]
    rw [geometric_singleton_real]
    simp
  rw [hmass] at hcomp
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  simp only [Nat.cast_zero,zero_add,div_one,mul_one]
  rw [show 1/(2*(p:ℝ))= (1/(p:ℝ))/2 by ring]
  linarith

theorem geometric_smooth_reciprocal_le {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ι→ℕ) (hp:∀ i,(p i).Prime) (hinj:Function.Injective p) :
    (∫ k,reciprocalTau (smoothModel p k) ∂geometricPrimeModel p (fun i=>(hp i).two_le)) ≤
      ∏ i,(1-1/(2*(p i:ℝ))) := by
  simp only [reciprocalTau,tau_model p hp hinj,Nat.cast_prod,Nat.cast_add,Nat.cast_one,one_div]
  simp_rw [←Finset.prod_inv_distrib]
  unfold geometricPrimeModel
  rw [Measure.infinitePi_eq_pi]
  let F : ι→ℕ→ℝ := fun _ k=>( (k:ℝ)+1)⁻¹
  change (∫ k,∏ i,F i (k i) ∂Measure.pi (fun i=>geometricMeasure (primeParam (p i) (hp i).two_le))) ≤ _
  rw [integral_fintype_prod_eq_prod F]
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg (fun _=>by positivity)
  · intro i _
    simpa [F,one_div] using geometric_reciprocal_le (p i) (hp i).two_le

/-- Assuming only the standard divergence of reciprocal primes in its equivalent
finite product form, the average inverse divisor count tends to zero. -/
theorem reciprocalTau_mean_zero
    (hP : ∀ ε:ℝ,0<ε → ∃ P:Finset ℕ,(∀ p∈P,p.Prime) ∧
        ∏ p∈P,(1-1/(2*(p:ℝ)))<ε) :
    Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,reciprocalTau n)/(N:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P,hprime,hP⟩:=hP (ε/2) (by positivity)
  let p : P→ℕ := Subtype.val
  have hp : ∀ i:P,(p i).Prime := fun i=>hprime _ i.property
  have hi : Function.Injective p := Subtype.val_injective
  let μ := geometricPrimeModel p (fun i=>(hp i).two_le)
  have H := finite_smooth_law p hp hi reciprocalTau 1 (by norm_num)
    (fun n=>by rw [abs_of_nonneg (reciprocalTau_nonneg n)];exact reciprocalTau_le_one n)
  have hmean := geometric_smooth_reciprocal_le p hp hi
  have hlim: (∫ k,reciprocalTau (smoothModel p k) ∂μ) < ε := by
    apply lt_of_le_of_lt hmean
    have he : (∏ i:P, (1-1/(2*(p i:ℝ)))) = ∏ a∈P,(1-1/(2*(a:ℝ))) := by simpa [p] using (Finset.prod_coe_sort P (fun a:ℕ=>1-1/(2*(a:ℝ))))
    rw [he]
    linarith
  obtain ⟨N0,hN0⟩:=eventually_atTop.mp (H.eventually (gt_mem_nhds hlim))
  refine ⟨N0,fun N hN=>?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Finset.sum_nonneg (fun n _=>reciprocalTau_nonneg n)) (by positivity))]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n hn=>
    reciprocalTau_le_smooth p hp hi n (by have := (mem_Icc.mp hn).1;omega))) (by positivity)) (hN0 N hN)

theorem prime_product_arbitrarily_small (ε:ℝ) (hε:0<ε) :
    ∃ P:Finset ℕ,(∀ p∈P,p.Prime) ∧ ∏ p∈P,(1-1/(2*(p:ℝ)))<ε := by
  classical
  have H : ∃ S:Finset Nat.Primes, -2*Real.log ε < ∑ p∈S,(1/(p:ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _=>by positivity) h)
  obtain ⟨S,hS⟩:=H
  let P:=S.map ⟨fun p=>p.val,Subtype.val_injective⟩
  have hprime : ∀ p∈P,p.Prime := by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact q.property
  refine ⟨P,hprime,?_⟩
  have hsum : -2*Real.log ε < ∑ p∈P,1/(p:ℝ) := by
    dsimp [P]
    rw [Finset.sum_map]
    exact hS
  have h1 : (∏ p∈P,(1-1/(2*(p:ℝ)))) ≤ ∏ p∈P,Real.exp (-1/(2*(p:ℝ))) := by
    apply Finset.prod_le_prod₀
    · intro p hp
      have H : (2:ℝ)≤p := by exact_mod_cast (hprime p hp).two_le
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
    · intro p hp
      have H := Real.add_one_le_exp (-1/(2*(p:ℝ)))
      simpa [neg_div,sub_eq_add_neg,add_comm] using H
  apply lt_of_le_of_lt h1
  rw [←Real.exp_sum]
  rw [←Real.exp_log hε]
  apply Real.exp_lt_exp.mpr
  have he : (∑ p∈P,-1/(2*(p:ℝ)))= -(∑ p∈P,1/(p:ℝ))/2 := by
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  linarith

theorem reciprocalTau_mean_zero_unconditional :
    Tendsto (fun N:ℕ=>(∑ n∈Icc 1 N,reciprocalTau n)/(N:ℝ)) atTop (𝓝 0) :=
  reciprocalTau_mean_zero prime_product_arbitrarily_small

#print axioms reciprocalTau_mean_zero
#print axioms reciprocalTau_mean_zero_unconditional
end
end Occupancy
