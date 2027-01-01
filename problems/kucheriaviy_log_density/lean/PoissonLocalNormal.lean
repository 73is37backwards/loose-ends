module
public import problems.kucheriaviy_log_density.lean.PoissonResidualProduct
public import problems.kucheriaviy_log_density.lean.RankExtend
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Nat Filter Topology

@[simp] theorem rankExtend_natCast (f : ℕ → ℝ) (k : ℕ) :
    rankExtend f (k : ℤ) = f k := by simp [rankExtend]

theorem rankExtend_of_neg (f : ℕ → ℝ) {k : ℤ} (hk : k < 0) : rankExtend f k = 0 := by
  simp [rankExtend, not_le.mpr hk]

def normalDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2/2))

theorem normalDensity_nonneg (x : ℝ) : 0 ≤ normalDensity x := by
  unfold normalDensity
  positivity

theorem normalDensity_factor_le_one : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 := by
  have hp := Real.pi_gt_three
  have hs : 1 ≤ Real.sqrt (2*Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).2
    nlinarith
  exact inv_le_one_of_one_le₀ hs

theorem normalDensity_le_one (x : ℝ) : normalDensity x ≤ 1 := by
  unfold normalDensity
  have h := Real.exp_le_one_iff.mpr (show -(x^2/2) ≤ 0 by nlinarith [sq_nonneg x])
  have he := Real.exp_pos (-(x^2/2))
  simpa using mul_le_mul normalDensity_factor_le_one h he.le (by norm_num)

theorem normalDensity_hasDerivAt (x : ℝ) :
    HasDerivAt normalDensity (-x * normalDensity x) x := by
  unfold normalDensity
  convert (((((hasDerivAt_id x).pow 2).div_const 2).neg).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹) using 1
  · funext y
    simp [Pi.pow_apply]
  · simp [Pi.pow_apply]
    ring

theorem normalDensity_lipschitz (x y : ℝ) :
    |normalDensity x-normalDensity y| ≤ |x-y| := by
  have hb : ∀ t : ℝ, ‖deriv normalDensity t‖ ≤ 1 := by
    intro t
    rw [(normalDensity_hasDerivAt t).deriv, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (normalDensity_nonneg t)]
    unfold normalDensity
    have hh : |t| ≤ Real.exp (t^2/2) := by
      have h := Real.add_one_le_exp (t^2/2)
      have ht : |t| ≤ 1 + t^2/2 := by
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]
          nlinarith [sq_nonneg (t-1)]
        · rw [abs_of_neg (lt_of_not_ge ht)]
          nlinarith [sq_nonneg (t+1)]
      linarith
    calc |t| *((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(t^2/2)))
        ≤ Real.exp (t^2/2)*((Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(t^2/2))) :=
          mul_le_mul_of_nonneg_right hh (by positivity)
      _ = (Real.sqrt (2*Real.pi))⁻¹ := by rw [← mul_assoc, mul_comm (Real.exp (t^2/2)),
           mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 := normalDensity_factor_le_one
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Set.univ) (f:=normalDensity) (fun t _ => (normalDensity_hasDerivAt t).differentiableAt)
    (fun t _ => hb t) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hh

theorem normalDensity_tail (x : ℝ) :
    normalDensity x ≤ (1+x^2/2)⁻¹ := by
  have h := Real.add_one_le_exp (x^2/2)
  calc
    normalDensity x ≤ Real.exp (-(x^2/2)) := by
      unfold normalDensity
      simpa using mul_le_mul_of_nonneg_right normalDensity_factor_le_one (Real.exp_pos _).le
    _ ≤ (1+x^2/2)⁻¹ := by
      rw [Real.exp_neg]
      apply inv_anti₀ (by positivity)
      linarith

/-- Uniform local approximation is stable under convolution with a residual
whose first moment is small compared with the scaling parameter. -/
theorem conv_uniform_lipschitz {f R : ℕ → ℝ} (hR : IsPMF R) (hmR : MomentFinite R)
    {s μ e C : ℝ} (hs : 0 < s) (_he : 0 ≤ e) (_hC : 0 ≤ C)
    (g : ℝ → ℝ) (hg : ∀ x y, |g x-g y| ≤ C*|x-y|)
    (hApprox : ∀ k : ℤ, |s*rankExtend f k-g (((k:ℝ)-μ)/s)| ≤ e)
    (k : ℕ) : |s*conv f R k-g (((k:ℝ)-μ)/s)| ≤ e + C/s*moment R := by
  let A : ℕ → ℝ := fun j => s*rankExtend f ((k:ℤ)-(j:ℤ))*R j
  let c : ℝ := g (((k:ℝ)-μ)/s)
  have hA : HasSum A (s*conv f R k) := by
    have hh : ∀ j ∉ range (k+1), A j = 0 := by
      intro j hj
      have hlt : k < j := by simpa [mem_range] using hj
      simp [A, rankExtend_of_neg f (show (k:ℤ)-(j:ℤ) < 0 by omega)]
    have hsum : HasSum A (∑ j ∈ range (k+1), A j) := hasSum_sum_of_ne_finset_zero hh
    convert hsum using 1
    unfold conv
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [A, rankExtend, hj', mul_assoc]
  have hB := (hR.2.mul_left c)
  rw [mul_one] at hB
  have hdiff := hA.sub hB
  have hbound := (hR.2.mul_left e).add (hmR.hasSum.mul_left (C/s))
  rw [mul_one] at hbound
  apply hdiff.norm_le_of_bounded hbound
  intro j
  simp only [A, c, Real.norm_eq_abs]
  rw [← sub_mul, abs_mul, abs_of_nonneg (hR.1 j)]
  have hshift := hApprox ((k:ℤ)-(j:ℤ))
  push_cast at hshift
  have hlocal := hg (((k:ℝ)-(j:ℝ)-μ)/s) (((k:ℝ)-μ)/s)
  have heq : (((k:ℝ)-(j:ℝ)-μ)/s)-(((k:ℝ)-μ)/s) = -(j:ℝ)/s := by ring
  have hab : |-(j:ℝ)/s| = (j:ℝ)/s := by
    rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hs]
  rw [heq, hab] at hlocal
  have habs : |s*rankExtend f ((k:ℤ)-(j:ℤ))-g (((k:ℝ)-μ)/s)| ≤ e+C*((j:ℝ)/s) := by
    calc _ ≤ |s*rankExtend f ((k:ℤ)-(j:ℤ))-g (((k:ℝ)-(j:ℝ)-μ)/s)| +
          |g (((k:ℝ)-(j:ℝ)-μ)/s)-g (((k:ℝ)-μ)/s)| := by
            convert abs_add_le
              (s*rankExtend f ((k:ℤ)-(j:ℤ))-g (((k:ℝ)-(j:ℝ)-μ)/s))
              (g (((k:ℝ)-(j:ℝ)-μ)/s)-g (((k:ℝ)-μ)/s)) using 1
            ring
      _ ≤ _ := add_le_add hshift hlocal
  calc _ ≤ (e+C*((j:ℝ)/s))*R j := mul_le_mul_of_nonneg_right habs (hR.1 j)
    _ = _ := by ring

/-- Explicit published premise, Chauvin–Klein–Marckert–Rouault (2005),
EJP 10, immediately before equation (57), citing Petrov (1975);
also Ouimet (2021), JMAA 499, 125033, equations (2.1)–(2.2). -/
def PoissonLocalLimit : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ a : ℝ, A ≤ a → 0 < a → ∀ k : ℕ,
    |Real.sqrt a * poissonPMF a k -
      normalDensity (((k:ℝ)-a)/Real.sqrt a)| ≤ ε

/-- Negatively indexed terms vanish, and their Gaussian comparison is in the left tail. -/
theorem poissonLocalLimit_int (hLLT : PoissonLocalLimit) :
    ∀ ε > 0, ∃ A : ℝ, ∀ a : ℝ, A ≤ a → 0 < a → ∀ k : ℤ,
      |Real.sqrt a * rankExtend (poissonPMF a) k -
        normalDensity (((k:ℝ)-a)/Real.sqrt a)| ≤ ε := by
  intro ε hε
  obtain ⟨A,hA⟩ := hLLT ε hε
  refine ⟨max A (2/ε),?_⟩
  intro a ha hap k
  by_cases hk : 0 ≤ k
  · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    simpa [rankExtend, hk, hcast] using hA a ((le_max_left _ _).trans ha) hap k.toNat
  · rw [rankExtend_of_neg _ (lt_of_not_ge hk), mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (normalDensity_nonneg _)]
    have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 hap
    have hsq : (((k:ℝ)-a)/Real.sqrt a)^2 ≥ a := by
      rw [div_pow, Real.sq_sqrt hap.le]
      apply (le_div_iff₀ hap).2
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hk)
      nlinarith
    have haε : 2/ε ≤ a := (le_max_right _ _).trans ha
    calc _ ≤ (1+(((k:ℝ)-a)/Real.sqrt a)^2/2)⁻¹ := normalDensity_tail _
      _ ≤ (a/2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ ≤ ε := by
        apply (inv_le_iff_one_le_mul₀ (by positivity)).2
        have h := (div_le_iff₀ hε).1 haε
        nlinarith

theorem normalizedRank_localNormal_bound
    {d : ℕ} (q : Fin d → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq2 : ∀ i, q i ≤ 2/3)
    {e : ℝ} (he : 0 ≤ e) (hμ : 0 < ∑ i,q i)
    (hApprox : ∀ k : ℤ,
      |Real.sqrt (∑ i,q i) * rankExtend (poissonPMF (∑ i,q i)) k -
       normalDensity (((k:ℝ)-(∑ i,q i))/Real.sqrt (∑ i,q i))| ≤ e)
    (k : ℕ) :
    |Real.sqrt (∑ i,q i)*normalizedRank q k-
      normalDensity (((k:ℝ)-(∑ i,q i))/Real.sqrt (∑ i,q i))| ≤
      e + residualBound * (∑ i,(q i)^2)/Real.sqrt (∑ i,q i) := by
  obtain ⟨R,hR,hmR,hb,hr⟩ := normalizedRank_poisson_residual q hq0 hq2
  rw [hr]
  have hs : 0 < Real.sqrt (∑ i,q i) := Real.sqrt_pos.2 hμ
  have h := conv_uniform_lipschitz hR hmR hs he (show (0:ℝ)≤1 by norm_num)
    normalDensity (fun x y => by simpa using normalDensity_lipschitz x y) hApprox k
  calc _ ≤ e + 1/Real.sqrt (∑ i,q i)*moment R := h
    _ ≤ _ := by
      gcongr
      calc 1/Real.sqrt (∑ i,q i)*moment R ≤
        1/Real.sqrt (∑ i,q i)*(residualBound * (∑ i,(q i)^2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring

/-- Uniform normal local limit for arbitrary triangular arrays with bounded
sum of squares and diverging Poisson parameter (no assumed geometric LLT). -/
theorem normalizedRank_localNormal (hLLT : PoissonLocalLimit)
    (d : ℕ → ℕ) (q : ∀ N, Fin (d N) → ℝ)
    (hq0 : ∀ N i, 0 ≤ q N i) (hq2 : ∀ N i, q N i ≤ 2/3)
    (hμ : Tendsto (fun N => ∑ i,q N i) atTop atTop)
    (hsquares : ∃ B : ℝ, ∀ N, ∑ i,(q N i)^2 ≤ B) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ k : ℕ,
      |Real.sqrt (∑ i,q N i)*normalizedRank (q N) k-
        normalDensity (((k:ℝ)-(∑ i,q N i))/Real.sqrt (∑ i,q N i))| ≤ ε := by
  intro ε hε
  obtain ⟨A,hA⟩ := poissonLocalLimit_int hLLT (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hsquares
  have hB0 : 0 ≤ B := (sum_nonneg fun i _ => sq_nonneg (q 0 i)).trans (hB 0)
  let C := residualBound * B
  have hC : 0 ≤ C := mul_nonneg residualBound_nonneg hB0
  have hh : ∀ᶠ N in atTop, max (max A 1) ((2*C/ε)^2) ≤ ∑ i,q N i :=
    (tendsto_atTop.1 hμ) _
  filter_upwards [hh] with N hN k
  have hμp : 0 < ∑ i,q N i := zero_lt_one.trans_le
    ((le_max_right A 1).trans ((le_max_left _ _).trans hN))
  have hs : 0 < Real.sqrt (∑ i,q N i) := Real.sqrt_pos.2 hμp
  have hA' : A ≤ ∑ i,q N i := (le_max_left A 1).trans ((le_max_left _ _).trans hN)
  have hsc : 2*C/ε ≤ Real.sqrt (∑ i,q N i) := by
    apply (Real.le_sqrt (by positivity) hμp.le).2
    exact (le_max_right _ _).trans hN
  have h := normalizedRank_localNormal_bound (q N) (hq0 N) (hq2 N)
    (show 0≤ε/2 by positivity) hμp (hA _ hA' hμp) k
  calc _ ≤ ε/2 + residualBound * (∑ i,(q N i)^2)/Real.sqrt (∑ i,q N i) := h
    _ ≤ ε/2+C/Real.sqrt (∑ i,q N i) := by
      gcongr
      exact mul_le_mul_of_nonneg_left (hB N) residualBound_nonneg
    _ ≤ ε := by
      have hc : C/Real.sqrt (∑ i,q N i) ≤ ε/2 := by
        apply (div_le_iff₀ hs).2
        have hh' := (div_le_iff₀ hε).1 hsc
        nlinarith
      linarith

end
end Kucheriaviy.WeightedSperner
