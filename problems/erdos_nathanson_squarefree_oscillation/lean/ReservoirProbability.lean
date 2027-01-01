module
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirMean
@[expose] public section
open scoped BigOperators ENNReal
open Filter MeasureTheory
namespace SquarefreeOscillation

abbrev Outcomes := ℕ → Bool
def sampleSet (w : Outcomes) : Set ℕ := {x | w x = true}

def CylinderLaw (p : ℕ → ℝ) (P : Measure Outcomes) : Prop :=
  ∀ t : Finset ℕ, P.real {w | ∀ x ∈ t, x ∈ sampleSet w} = ∏ x ∈ t, p x

noncomputable def hits (H : Finset (Finset ℕ)) (w : Outcomes) : Finset (Finset ℕ) :=
  H.filter (fun t => ∀ x ∈ t, w x = true)

/-- Published Janson lower-tail inequality at ε=1/2, in the form printed by ET (1990), p.260.
    Ordered pairs of distinct intersecting edges define the correlation correction. -/
def JansonHalf : Prop := ∀ (p : ℕ → ℝ) (P : Measure Outcomes), IsProbabilityMeasure P →
  (∀ x, 0 ≤ p x ∧ p x ≤ 1) → CylinderLaw p P → ∀ H : Finset (Finset ℕ), 0 < meanEdges p H →
  P.real {w | ((hits H w).card : ℝ) ≤ meanEdges p H / 2} ≤
    Real.exp (-(meanEdges p H)^2 / (8*(meanEdges p H + pairMass p H)))

theorem hits_reps (h n : ℕ) (E : Set ℕ) (w : Outcomes) :
    hits (reps h E n) w = reps h (E ∩ sampleSet w) n := by
  classical
  ext t
  simp only [hits, reps, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨ht,k⟩,hs⟩,hw⟩
    refine ⟨⟨?_,k⟩,hs⟩
    intro x hx
    have H := ht hx
    simp only [initialSegment, Finset.mem_filter, Set.mem_inter_iff] at H ⊢
    exact ⟨H.1,H.2,hw x hx⟩
  · rintro ⟨⟨ht,k⟩,hs⟩
    have H : ∀ x ∈ t, x ∈ initialSegment E n ∧ w x = true := by
      intro x hx
      have H' := ht hx
      simp only [initialSegment, Finset.mem_filter, Set.mem_inter_iff] at H' ⊢
      exact ⟨⟨H'.1,H'.2.1⟩,H'.2.2⟩
    exact ⟨⟨⟨(fun _ hx => (H _ hx).1),k⟩,hs⟩,(fun x hx => (H x hx).2)⟩

/-- Borel–Cantelli converts the *unrestricted* ET overlap estimate and host lower expectation
    into abundance of representations in the restricted random set. -/
theorem host_abundance_ae (J : JansonHalf) (h : ℕ) (E : Set ℕ) (p : ℕ → ℝ)
    (P : Measure Outcomes) [IsProbabilityMeasure P] (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (law : CylinderLaw p P)
    (mu : ∀ᶠ n : ℕ in atTop, 64*Real.log n ≤ meanEdges p (reps h E n))
    (delta : ∀ᶠ n : ℕ in atTop, pairMass p (reps h Set.univ n) ≤ 1) :
    ∀ᵐ w ∂P, ∀ K : ℕ, ∃ N, ∀ n ≥ N, K ≤ (reps h (E ∩ sampleSet w) n).card := by
  let H := fun n => reps h E n
  let A := fun n => meanEdges p (H n)
  let B := fun n => pairMass p (H n)
  let bad := fun n => {w : Outcomes | ((hits (H n) w).card : ℝ) ≤ A n/2}
  have logUp := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop)
  have bd : ∀ᶠ n : ℕ in atTop, P.real (bad n) ≤ ((n : ℝ)^2)⁻¹ := by
    filter_upwards [mu,delta,logUp.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hmu hd hln hn
    change (1:ℝ) ≤ Real.log (n:ℝ) at hln
    change 64*Real.log n ≤ A n at hmu
    have hΔ : B n ≤ 1 := (pairMass_mono (fun x => (hp x).1)
      (reservoir_reps_mono (Set.subset_univ E))).trans hd
    have posA : 0 < A n := by linarith
    have nonB : 0 ≤ B n := Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun x _ => (hp x).1))
    have hj := J p P inferInstance hp law (H n) posA
    apply hj.trans
    have hr : -(A n)^2/(8*(A n+B n)) ≤ -2*Real.log n := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hmu) posA.le,
        mul_nonneg (sub_nonneg.mpr hΔ) (show 0 ≤ Real.log (n:ℝ) by linarith),
        mul_nonneg (show 0 ≤ A n-1 by linarith) (show 0 ≤ Real.log (n:ℝ) by linarith)]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
    calc
      _ ≤ Real.exp (-2*Real.log (n:ℝ)) := Real.exp_le_exp.mpr hr
      _ = ((n:ℝ)^2)⁻¹ := by rw [show -2*Real.log (n:ℝ) = -(2*Real.log n) by ring,
        Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn', pow_two]
  have summ : Summable (fun n : ℕ => P.real (bad n)) := by
    apply Summable.of_norm_bounded_eventually_nat (Real.summable_nat_pow_inv.mpr (by decide : 1<2))
    simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using bd
  have sm : (∑' n : ℕ, P (bad n)) ≠ ∞ := by
    have e := ENNReal.ofReal_tsum_of_nonneg (fun n => (measureReal_nonneg : 0 ≤ P.real (bad n))) summ
    have eq : (∑' n : ℕ, P (bad n)) = ∑' n : ℕ, ENNReal.ofReal (P.real (bad n)) :=
      tsum_congr (fun n => (ofReal_measureReal (measure_ne_top P (bad n))).symm)
    rw [eq, ← e]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem sm] with w hw
  intro K
  apply eventually_atTop.mp
  filter_upwards [hw,mu,logUp.eventually_ge_atTop (K : ℝ)] with n hnb hm hkl
  have hrep : A n/2 < ((hits (H n) w).card : ℝ) := lt_of_not_ge hnb
  change 64*Real.log n ≤ A n at hm
  change (K:ℝ) ≤ Real.log (n:ℝ) at hkl
  rw [hits_reps] at hrep
  exact_mod_cast (show (K:ℝ) ≤ ((reps h (E ∩ sampleSet w) n).card : ℝ) by linarith)
end SquarefreeOscillation
