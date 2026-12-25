module

public import problems.steinerberger_distance_variance.lean.BallReduction

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace DistanceVariance.BallReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- True four-dimensional distance-variance comparison, strict for competitors not equal a.e.
to the centered unit ball. The Haar normalization makes a unit-radius ball mass one.
Explicit unresolved inputs: published sharp unit-ball moments and radial potential profile;
concavity of this actual profile, its one-point quartic lower bound, and the spherical
coarse bound for the actual competitor. No variance inequality is assumed. -/
theorem four_ball_strict (μ : Measure E) [μ.IsAddHaarMeasure] (hd : Module.finrank ℝ E = 4)
    (S : Set E) (hS : MeasurableSet S) (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1)
    (h2 : IntegrableOn (fun x:E=>‖x‖^2) S μ) (hcS : ∫ x in S, x ∂μ = 0)
    (hcB : ∫ x in ball (0:E) 1, x ∂μ = 0) (u : E) (hu : ‖u‖=1)
    (hBmom : (∫ x in ball (0:E) 1, ‖x‖^2 ∂μ)=2/3)
    (hb : avgD (μ.restrict (ball (0:E) 1)) (μ.restrict (ball 0 1))=fourMean)
    (G : ℝ→ℝ) (hG : ConcaveOn ℝ (Ici 0) G)
    (hp : ∀ x:E, G (‖x‖^2)=potential (μ.restrict (ball 0 1)) x)
    (h0 : G 0=4/5) (h1 : G 1=9*fourMean/8) (hthird : 691/720 ≤ G (1/3))
    (hcoarse : (avgD (μ.restrict S) (μ.restrict S))^2 ≤ fourChord^2*(∫ x in S, ‖x‖^2 ∂μ))
    (hne : ¬ S =ᵐ[μ] ball (0:E) 1) :
    varD (μ.restrict (ball (0:E) 1)) < varD (μ.restrict S) := by
  let B : Set E := ball 0 1
  let σ := μ.restrict S; let τ := μ.restrict B
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hS1⟩
  have : IsProbabilityMeasure τ := ⟨by simpa [τ,B] using hB1⟩
  have hB2 : Integrable (fun x:E=>‖x‖^2) τ :=
    Integrable.of_integral_ne_zero (show (∫ x, ‖x‖^2 ∂τ) ≠ 0 by rw [show (∫ x, ‖x‖^2 ∂τ)=2/3 from hBmom]; norm_num)
  let e:=avgD σ σ
  have en : 0 ≤ e := integral_nonneg (fun _=>integral_nonneg (fun _=>dist_nonneg))
  let f := fun t:ℝ => t-2*e*G t
  have hf : ConvexOn ℝ (Ici 0) f := (convexOn_id (convex_Ici _)).sub (ConcaveOn.smul (by positivity : 0 ≤ 2*e) hG)
  let w := fun x:E => f (‖x‖^2)-f 1
  have hident : (fun x:E=> ‖x‖^2-2*e*potential τ x-f 1) = w := by
    ext x; change ‖x‖^2-2*e*potential τ x-f 1 = ‖x‖^2-2*e*G (‖x‖^2)-f 1; rw [hp x]
  have H := pair_variational_lower σ τ h2 hB2 hcS hcB u hu (f 1)
  change Integrable (fun x:E=>‖x‖^2-2*e*potential τ x-f 1) σ ∧
      Integrable (fun x:E=>‖x‖^2-2*e*potential τ x-f 1) τ ∧
      (e-avgD τ τ)^2+2*((∫ x, ‖x‖^2-2*e*potential τ x-f 1 ∂σ)-(∫ x, ‖x‖^2-2*e*potential τ x-f 1 ∂τ))
          ≤ varD σ-varD τ at H
  rw [hident,show avgD τ τ = fourMean from hb] at H
  obtain ⟨iS,iB,H⟩ := H
  have Vball : varD τ=4/3-fourMean^2 := by
    have H := centered_pair_variance τ hB2 hcB
    change varD τ=2*(∫ x, ‖x‖^2 ∂τ)-(avgD τ τ)^2 at H
    rw [show (∫ x, ‖x‖^2 ∂τ)=2/3 from hBmom,show avgD τ τ = fourMean from hb] at H
    linarith
  change varD τ < varD σ
  by_cases large : 117/100 ≤ e
  · have V := centered_pair_variance σ h2 hcS
    change varD σ=2*(∫ x, ‖x‖^2 ∂σ)-e^2 at V
    have Hm : e^2/fourChord^2 ≤ ∫ x, ‖x‖^2 ∂σ := (div_le_iff₀ (sq_pos_of_pos four_bounds.2.2.1)).mpr (by simpa only [mul_comm] using hcoarse)
    rw [Vball,V]; apply (four_coarse_strict e large).trans_le
    calc (2/fourChord^2-1)*e^2 = 2*(e^2/fourChord^2)-e^2 := by ring
      _ ≤ _ := by linarith only [Hm]
  have ed : f 0 - f 1 = e/fourThreshold-1 := by
    dsimp [f]; rw [h0,h1]; simp [fourThreshold,div_eq_mul_inv]; ring
  have hTp : 0 < fourThreshold := by linarith [four_bounds.2.2.2.2]
  have Mone : μ.real B=1 := by simp [B,Measure.real,hB1]
  have wt (A:ℝ) (hA:0≤A) (hstart:f 0-f 1≤A) (hmid:f (1/3)≤f 1) :
      (∫ x, w x ∂τ)-(∫ x, w x ∂σ) ≤ A/27 := by
    have H := ConvexPotential.four_bathtub μ hd S hS hf hA hstart hmid iS iB
    change (∫ x, w x ∂τ)-(∫ x, w x ∂σ) ≤ A*(μ.real B/27) at H
    rw [Mone] at H; simpa [div_eq_mul_inv] using H
  by_cases lo : e≤fourThreshold
  · have hl : f 0 ≤ f 1 := by have H0 := (div_le_one hTp).mpr lo; linarith only [H0,ed]
    by_cases eb : e=fourMean
    · have hlt : e<fourThreshold := by rw [eb]; linarith [four_bounds.2.1,four_bounds.2.2.2.2]
      have hf0 : f 0<f 1 := by have H0 := (div_lt_one hTp).mpr hlt; linarith only [H0,ed]
      have Hs := strict_ball_bathtub μ S hS hS1 hB1 f hf hf0 hne iS iB
      change (∫ x, w x ∂τ) < ∫ x, w x ∂σ at Hs
      nlinarith only [H,Hs,sq_nonneg (e-fourMean)]
    · have hc : f (1/3) ≤ f 1 := by
        simpa [max_eq_right hl] using hf.le_max_of_mem_Icc (show (0:ℝ)∈Ici 0 by simp) (show (1:ℝ)∈Ici 0 by simp) (show (1/3:ℝ)∈Icc 0 1 by constructor <;> norm_num)
      have Hp:=wt 0 le_rfl (sub_nonpos.mpr hl) hc
      nlinarith only [H,Hp,sq_pos_of_ne_zero (sub_ne_zero.mpr eb)]
  · have hA : 0 ≤ e/fourThreshold-1 := sub_nonneg.mpr ((one_le_div hTp).mpr (le_of_not_ge lo))
    have hc : f (1/3) ≤ f 1 := by
      dsimp [f]; rw [h1]
      have hbnum : 0 ≤ 9*fourMean/8-691/720 := by linarith [four_bounds.1]
      have hl := mul_le_mul_of_nonneg_right (lt_of_not_ge large).le hbnum
      have hh := mul_le_mul_of_nonneg_left hthird en
      nlinarith only [hl,hh,four_numeric.2.1]
    have Hp := wt (e/fourThreshold-1) hA ed.le hc
    nlinarith only [H,Hp,four_midrange_strict e]

#print axioms four_ball_strict
end DistanceVariance.BallReduction
