module

public import problems.fu_li_reverse_rogozin.lean.ALCDF
public import problems.fu_li_reverse_rogozin.lean.SplitPeak
public import Mathlib.MeasureTheory.Group.IntegralConvolution

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- Convolution closure, subsequently discharged by the analytic closure theorem. -/
def ClosureHyp : Prop := ∀ d e : ModeDensity, ∃ w : ModeDensity,
  w.f = (fun x => kernel d.f (densityMeasure e.f) x)

/-- The intrinsic density bound implies the same bound on every value of the
    log-concave representative, including at a support endpoint. -/
def DominationHyp : Prop := ∀ (d : ModeDensity) (C : ℝ), 0≤C →
  densityMeasure d.f ≤ ENNReal.ofReal C • volume → ∀x, d.f x≤C

def HasModeDensity (μ : Measure ℝ) : Prop := ∃ d : ModeDensity, densityMeasure d.f=μ

theorem ModeDensity.unimodal (d : ModeDensity) : UnimodalAt d.f d.m := by
  constructor
  · intro x hx y hy hxy
    have H := logConcave_product d.nonneg d.lc (l:=x) (u:=y) (v:=x+d.m-y) (r:=d.m)
      hxy hy (by ring)
    have K := mul_le_mul_of_nonneg_left (d.mode (x+d.m-y)) (d.nonneg y)
    exact (mul_le_mul_iff_left₀ d.M_pos).mp (H.trans K)
  · intro x hx y hy hxy
    have H := logConcave_product d.nonneg d.lc (l:=d.m) (u:=x) (v:=d.m+y-x) (r:=y)
      hx hxy (by ring)
    have K := mul_le_mul_of_nonneg_left (d.mode (d.m+y-x)) (d.nonneg x)
    exact (mul_le_mul_iff_left₀ d.M_pos).mp ((show d.f y*d.f d.m≤d.f x*d.f (d.m+y-x) by simpa [mul_comm] using H).trans K)

theorem density_bound {f : ℝ→ℝ} {C:ℝ} (h : ∀x, f x≤C) :
    densityMeasure f ≤ ENNReal.ofReal C • volume := by
  unfold densityMeasure
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (h x))

theorem mode_convolution_density (d e:ModeDensity) :
    densityMeasure e.f ∗ densityMeasure d.f =
      densityMeasure (fun x => kernel d.f (densityMeasure e.f) x) :=
  density_conv_kernel d.f e.f d.measurable e.measurable d.nonneg e.nonneg e.integrable d.mode

theorem HasModeDensity.convolution (hc:ClosureHyp) {μ ν:Measure ℝ}
    (hμ:HasModeDensity μ) (hν:HasModeDensity ν) : HasModeDensity (μ∗ν) := by
  obtain ⟨d,rfl⟩:=hμ
  obtain ⟨e,rfl⟩:=hν
  obtain ⟨w,hw⟩:=hc e d
  exact ⟨w,by rw [hw,← mode_convolution_density]⟩

/-- Replacing one summand by its matching asymmetric Laplace cannot increase
    the peak of the convolution with a nonempty log-concave remaining sum. -/
theorem replace_dominance (hc:ClosureHyp) (hd:DominationHyp)
    (d ref : ModeDensity) (href : ∀x,cdf (densityMeasure ref.f) x=d.G x)
    {ρ:Measure ℝ} (hρ:HasModeDensity ρ) (C:ℝ) (hC:0≤C)
    (hbound : ρ ∗ densityMeasure d.f ≤ ENNReal.ofReal C • volume) :
    ρ ∗ densityMeasure ref.f ≤ ENNReal.ofReal C • volume := by
  obtain ⟨g,rfl⟩ := hρ
  have := d.prob
  have := ref.prob
  have := g.prob
  have : NullSingletonClass (densityMeasure ref.f) := by unfold densityMeasure; infer_instance
  have Hmap := d.T_map (densityMeasure ref.f) href
  obtain ⟨w,hw⟩:=hc g d
  have hwlaw : densityMeasure w.f = densityMeasure g.f ∗ densityMeasure d.f := by
    rw [hw,← mode_convolution_density,conv_comm]
  have hwp := hd w C hC (hwlaw ▸ hbound)
  rw [hw] at hwp
  rw [conv_comm,mode_convolution_density]
  apply density_bound
  intro x
  have H := convolution_transport_pointwise g.measurable (B:=g.M)
    (fun x=>by rw [Real.norm_of_nonneg (g.nonneg x)]; exact g.mode x)
    g.unimodal d.T_contraction (densityMeasure ref.f) x
  rw [Hmap] at H
  exact H.trans (hwp _)

/-- Convolution of n copies, with the empty sum represented by delta zero. -/
def measurePow (μ:Measure ℝ) : ℕ→Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => measurePow μ n ∗ μ

instance measurePow_prob (μ:Measure ℝ) [IsProbabilityMeasure μ] (n:ℕ) :
    IsProbabilityMeasure (measurePow μ n) := by
  induction n with
  | zero => unfold measurePow; infer_instance
  | succ n ih => unfold measurePow; infer_instance

theorem measurePow_succ (μ:Measure ℝ) [IsProbabilityMeasure μ] (n:ℕ) :
    measurePow μ (n+1)=convCopies μ n := by
  induction n with
  | zero => simp [measurePow,convCopies,dirac_zero_conv]
  | succ n ih => rw [measurePow,ih,convCopies]

theorem copies_hasDensity (hc:ClosureHyp) {μ:Measure ℝ} (hμ:HasModeDensity μ) (n:ℕ) :
    HasModeDensity (convCopies μ n) := by
  induction n with
  | zero => exact hμ
  | succ n ih => exact HasModeDensity.convolution hc ih hμ

theorem pow_hasDensity (hc:ClosureHyp) {μ:Measure ℝ} [IsProbabilityMeasure μ]
    (hμ:HasModeDensity μ) {n:ℕ} (hn:0<n) : HasModeDensity (measurePow μ n) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [measurePow_succ]
  exact copies_hasDensity hc hμ k

def mixed (μ ν:Measure ℝ) (k l:ℕ) : Measure ℝ := measurePow μ k ∗ measurePow ν l

instance mixed_prob (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k l:ℕ) :
    IsProbabilityMeasure (mixed μ ν k l) := by unfold mixed; infer_instance

theorem mixed_hasDensity (hc:ClosureHyp) {μ ν:Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ:HasModeDensity μ) (hν:HasModeDensity ν)
    {k l:ℕ} (hkl:0<k+l) : HasModeDensity (mixed μ ν k l) := by
  by_cases hk:k=0
  · subst k
    unfold mixed
    rw [show measurePow μ 0=Measure.dirac 0 by rfl,dirac_zero_conv]
    exact pow_hasDensity hc hν (by omega)
  by_cases hl:l=0
  · subst l
    unfold mixed
    rw [show measurePow ν 0=Measure.dirac 0 by rfl,conv_dirac_zero]
    exact pow_hasDensity hc hμ (by omega)
  exact HasModeDensity.convolution hc (pow_hasDensity hc hμ (by omega)) (pow_hasDensity hc hν (by omega))

theorem mixed_add_left (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k l:ℕ) :
    mixed μ ν (k+1) l = mixed μ ν k l ∗ μ := by
  unfold mixed
  rw [measurePow,conv_assoc,conv_assoc,conv_comm μ (measurePow ν l)]

theorem mixed_add_right (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (k l:ℕ) :
    mixed μ ν k (l+1) = mixed μ ν k l ∗ ν := by
  unfold mixed
  rw [measurePow,conv_assoc]

/-- For n≥2 replace all copies, one at a time; each remaining sum contains
    at least one summand, so its log-concave density can be used as the unimodal
    kernel in the transport lemma. -/
theorem all_replaced (hc:ClosureHyp) (hd:DominationHyp) (d ref:ModeDensity)
    (href:∀x,cdf (densityMeasure ref.f) x=d.G x) (n:ℕ) (hn:2≤n)
    (C:ℝ) (hC:0≤C)
    (hb : measurePow (densityMeasure d.f) n ≤ ENNReal.ofReal C • volume) :
    measurePow (densityMeasure ref.f) n ≤ ENNReal.ofReal C • volume := by
  let μ := densityMeasure d.f
  let ν := densityMeasure ref.f
  have hμ : IsProbabilityMeasure μ := d.prob
  have hν : IsProbabilityMeasure ν := ref.prob
  have hdμ : HasModeDensity μ := ⟨d,rfl⟩
  have hdν : HasModeDensity ν := ⟨ref,rfl⟩
  have H : ∀ k≤n, mixed μ ν (n-k) k ≤ ENNReal.ofReal C • volume := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [mixed,measurePow,conv_dirac_zero] using hb
    | succ k ih =>
      intro hk
      let r := n-(k+1)
      have hr : n-k=r+1 := by dsimp [r]; omega
      have H' := ih (Nat.le_of_succ_le hk)
      rw [hr,mixed_add_left] at H'
      have hdρ : HasModeDensity (mixed μ ν r k) := mixed_hasDensity hc hdμ hdν (by dsimp [r]; omega)
      have H'' := replace_dominance hc hd d ref href hdρ C hC H'
      have he : n-(k+1)=r := rfl
      rw [he,mixed_add_right]
      exact H''
  simpa [mixed,measurePow,dirac_zero_conv] using H n le_rfl

theorem copies_replaced (hc:ClosureHyp) (hd:DominationHyp) (d ref:ModeDensity)
    (href:∀x,cdf (densityMeasure ref.f) x=d.G x) (m:ℕ) (hm:0<m)
    (C:ℝ) (hC:0≤C) (hb : convCopies (densityMeasure d.f) m ≤ ENNReal.ofReal C • volume) :
    convCopies (densityMeasure ref.f) m ≤ ENNReal.ofReal C • volume := by
  have := d.prob
  have := ref.prob
  rw [← measurePow_succ] at hb ⊢
  exact all_replaced hc hd d ref href (m+1) (by omega) C hC hb

end ReverseRogozin
#print axioms ReverseRogozin.copies_replaced
