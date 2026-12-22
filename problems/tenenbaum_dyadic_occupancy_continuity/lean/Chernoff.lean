module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FourierGrid
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open scoped BigOperators
open Finset Set
namespace Occupancy
noncomputable section
open ErdosHall

/-- Elementary second-order upper estimate for the exponential on the
negative real half-line. -/
theorem exp_neg_quadratic_le {x : ℝ} (hx:0≤x) :
    Real.exp (-x)≤1-x+x^2/2 := by
  let f : ℝ→ℝ := fun t=>1-t+t^2/2-Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt f (-1+t+Real.exp (-t)) t := by
    have H := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2) |>.sub ((hasDerivAt_id t).neg.exp)
    convert H using 1
    · funext u
      simp [f,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    · simp
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · fun_prop
    · intro t _
      exact (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp [f] at he
  simp at he
  linarith

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
theorem exp_count_product (B : Ω→ι→Bool) (ell : ι→ℝ) (ω : Ω) (z δ : ℝ) :
    Real.exp (-δ*(topCount B ell ω z:ℝ)) =
      ∏ i,if z<ell i ∧ B ω i=true then Real.exp (-δ) else 1 := by
  rw [←prod_filter,prod_const]
  unfold topCount
  rw [←Real.exp_nat_mul]
  congr 1
  ring

omit [DecidableEq ι] in
/-- The Bernoulli lower-tail inequality follows from the actual product law.
No probabilistic inequality is postulated. -/
theorem chernoff_of_product (B : Ω→ι→Bool) (q ell : ι→ℝ)
    (hprod:ProductLaw B q) (hq0:∀i,0≤q i) (hq1:∀i,q i≤1) :
    ChernoffLower B q ell := by
  intro z δ hδ hδ1
  let μ := meanAbove q ell z
  have hμ : 0≤μ := sum_nonneg (fun i _=>hq0 i)
  let F : Finset Ω := univ.filter (fun ω=>(topCount B ell ω z:ℝ)≤(1-δ)*μ)
  let a := Real.exp (-δ*(1-δ)*μ)
  have ha : 0<a := Real.exp_pos _
  have hmark := expect_markov F (fun ω=>Real.exp (-δ*(topCount B ell ω z:ℝ))) a
    (fun ω=>Real.exp_nonneg _) ha.le (fun ω hw=>by
      apply Real.exp_le_exp.mpr
      have hh := (mem_filter.mp hw).2
      nlinarith [mul_le_mul_of_nonneg_left hh hδ.le])
  let f (i:ι) := if z<ell i then Real.exp (-δ) else 1
  have hex : (fun ω=>Real.exp (-δ*(topCount B ell ω z:ℝ))) =
      fun ω=>∏ i,if B ω i then f i else 1 := by
    funext ω
    rw [exp_count_product]
    apply prod_congr rfl
    intro i _
    by_cases hz:z<ell i <;> by_cases hb:B ω i=true <;> simp [f,hz,hb]
  rw [hex,hprod f] at hmark
  have hn : ∀ i,0≤1+q i*(f i-1) := by
    intro i
    have hf : 0≤f i := by unfold f; split;exact Real.exp_nonneg _;norm_num
    nlinarith [mul_nonneg (hq0 i) hf,hq1 i]
  have hprodle : (∏ i,(1+q i*(f i-1))) ≤ Real.exp ((Real.exp (-δ)-1)*μ) := by
    calc
      _ ≤ ∏ i,Real.exp (q i*(f i-1)) :=
        prod_le_prod₀ (fun i _=>hn i) (fun i _=>by linarith [Real.add_one_le_exp (q i*(f i-1))])
      _ = Real.exp (∑ i,q i*(f i-1)) := by rw [Real.exp_sum]
      _ = _ := by
        congr 1
        unfold μ meanAbove
        rw [mul_sum,sum_filter]
        apply sum_congr rfl
        intro i _
        unfold f
        by_cases hz:z<ell i
        · simp only [hz,ite_true]
          ring
        · simp [hz]
  have hprob : eventProb F ≤ Real.exp ((Real.exp (-δ)-1)*μ)/a :=
    (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hmark.trans hprodle)
  refine hprob.trans ?_
  unfold a
  rw [←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have he := exp_neg_quadratic_le hδ.le
  nlinarith [mul_le_mul_of_nonneg_right he hμ]

#print axioms chernoff_of_product

end
end Occupancy

