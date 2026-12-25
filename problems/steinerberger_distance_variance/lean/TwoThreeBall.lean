module

public import problems.steinerberger_distance_variance.lean.BallReduction

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric
namespace DistanceVariance.BallReduction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma core (μ : Measure E) (S : Set E) (hS : MeasurableSet S)
    (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1)
    (h2 : IntegrableOn (fun x:E=>‖x‖^2) S μ) (hcS : ∫ x in S, x ∂μ = 0)
    (hB2 : IntegrableOn (fun x:E=>‖x‖^2) (ball 0 1) μ) (hcB : ∫ x in ball (0:E) 1, x ∂μ = 0)
    (u : E) (hu : ‖u‖=1) (b T : ℝ) (hb : avgD (μ.restrict (ball (0:E) 1)) (μ.restrict (ball 0 1))=b)
    (G : ℝ→ℝ) (hp : ∀ x:E, G (‖x‖^2)=potential (μ.restrict (ball 0 1)) x)
    (hlo : ∀ e, 0 ≤ e → e ≤ T →
       (∀ t, 0 ≤ t → t<1 → t-2*e*G t ≤ 1-2*e*G 1) ∧
       (∀ t, 1 ≤ t → 1-2*e*G 1 ≤ t-2*e*G t) ∧
       (e=b → ∀ t, 0 ≤ t → t<1 → t-2*e*G t < 1-2*e*G 1))
    (hhi : T < avgD (μ.restrict S) (μ.restrict S) →
       varD (μ.restrict (ball (0:E) 1)) < varD (μ.restrict S))
    (hne : ¬ S =ᵐ[μ] ball (0:E) 1) : varD (μ.restrict (ball (0:E) 1)) < varD (μ.restrict S) := by
  let B:Set E := ball 0 1
  let σ:=μ.restrict S; let τ:=μ.restrict B; let e:=avgD σ σ
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hS1⟩
  have : IsProbabilityMeasure τ := ⟨by simpa [τ,B] using hB1⟩
  have en : 0 ≤ e := integral_nonneg (fun _=>integral_nonneg (fun _=>dist_nonneg))
  by_cases large : T < e
  · exact hhi large
  obtain ⟨hi,ho,hs⟩ := hlo e en (le_of_not_gt large)
  let w := fun x:E => ‖x‖^2-2*e*G (‖x‖^2) - (1-2*e*G 1)
  have Heq : (fun x:E=> ‖x‖^2-2*e*potential τ x-(1-2*e*G 1)) = w := by
    ext x; dsimp [w]; rw [hp x]
  have H := pair_variational_lower σ τ h2 hB2 hcS hcB u hu (1-2*e*G 1)
  change Integrable (fun x:E=>‖x‖^2-2*e*potential τ x-(1-2*e*G 1)) σ ∧
      Integrable (fun x:E=>‖x‖^2-2*e*potential τ x-(1-2*e*G 1)) τ ∧
      (e-avgD τ τ)^2+2*((∫ x, ‖x‖^2-2*e*potential τ x-(1-2*e*G 1) ∂σ)-(∫ x, ‖x‖^2-2*e*potential τ x-(1-2*e*G 1) ∂τ))
          ≤ varD σ-varD τ at H
  rw [Heq,show avgD τ τ = b from hb] at H
  have lo (x:E) (hx:x∈B) : ‖x‖^2<1 := by
    have H : ‖x‖ < 1 := by simpa [B,mem_ball,dist_zero_right] using hx
    nlinarith [sq_lt_sq' (by linarith [norm_nonneg x] : -1 < ‖x‖) H]
  have hi1 (x:E) (hx:x∉B) : 1 ≤ ‖x‖^2 := by
    have H : 1 ≤ ‖x‖ := by simpa [B,mem_ball,dist_zero_right] using hx
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) H]
  obtain ⟨iS,iB,H⟩ := H
  have cmp := sign_bathtub μ S hS hS1 hB1 w (fun x hx=>sub_nonpos.mpr (hi _ (sq_nonneg _) (lo x hx)))
      (fun x hx => sub_nonneg.mpr (ho _ (hi1 x hx))) iS iB
  change (∫ x, w x ∂τ) ≤ (∫ x, w x ∂σ) ∧ _ at cmp
  by_cases eq : e=b
  · have Hlt := cmp.2 (fun x hx=>sub_neg.mpr (hs eq _ (sq_nonneg _) (lo x hx))) hne
    change (∫ x, w x ∂τ) < (∫ x, w x ∂σ) at Hlt
    nlinarith only [H,Hlt,sq_nonneg (e-b)]
  · nlinarith only [H,cmp.1,sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]

private lemma coarse_of_sq (σ : Measure E) [IsProbabilityMeasure σ] (c : ℝ) (hc : 0 < c)
    (h2 : Integrable (fun x:E=>‖x‖^2) σ) (h0 : ∫ x:E, x ∂σ = 0)
    (hm : (avgD σ σ)^2 ≤ c*(∫ x:E, ‖x‖^2 ∂σ)) :
    (2/c-1)*(avgD σ σ)^2 ≤ varD σ := by
  have H := centered_pair_variance σ h2 h0
  change varD σ=2*(∫ x, ‖x‖^2 ∂σ)-(avgD σ σ)^2 at H
  have hi := (div_le_iff₀ hc).mpr (show (avgD σ σ)^2≤(∫ x:E, ‖x‖^2 ∂σ)*c by simpa only [mul_comm] using hm)
  rw [H]; calc (2/c-1)*(avgD σ σ)^2 = 2*((avgD σ σ)^2/c)-(avgD σ σ)^2 := by ring
             _ ≤ _ := by linarith only [hi]

/-- True planar inequality: the sharp scalar Gini bound after averaging circle projections,
the one-dimensional Lipschitz bound of the disk's radial potential, and the ball moment
identities are explicitly left as geometric premises. The resulting comparison is strict. -/
theorem two_ball_strict (μ : Measure E) (S : Set E) (hS : MeasurableSet S)
    (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1)
    (h2 : IntegrableOn (fun x:E=>‖x‖^2) S μ) (hcS : ∫ x in S, x ∂μ = 0)
    (hcB : ∫ x in ball (0:E) 1, x ∂μ = 0) (u : E) (hu : ‖u‖=1)
    (hBmom : (∫ x in ball (0:E) 1, ‖x‖^2 ∂μ)=1/2)
    (hb : avgD (μ.restrict (ball (0:E) 1)) (μ.restrict (ball 0 1))=diskMean)
    (G : ℝ→ℝ) (hp : ∀ x:E, G (‖x‖^2)=potential (μ.restrict (ball 0 1)) x)
    (hG : ∀ s t, 0 ≤ s → s ≤ t → G t-G s ≤ (t-s)/2)
    (hcoarse : (avgD (μ.restrict S) (μ.restrict S))^2 ≤ (Real.pi^2/6)*(∫ x in S, ‖x‖^2 ∂μ))
    (hne : ¬ S =ᵐ[μ] ball (0:E) 1) : varD (μ.restrict (ball (0:E) 1)) < varD (μ.restrict S) := by
  let B:Set E:=ball 0 1; let σ:=μ.restrict S; let τ:=μ.restrict B
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hS1⟩
  have : IsProbabilityMeasure τ := ⟨by simpa [τ,B] using hB1⟩
  have iB : Integrable (fun x:E=>‖x‖^2) τ := Integrable.of_integral_ne_zero (by change (∫ x in ball (0:E) 1, ‖x‖^2 ∂μ) ≠ 0; rw [hBmom]; norm_num)
  refine core μ S hS hS1 hB1 h2 hcS iB hcB u hu diskMean 1 hb G hp ?_ ?_ hne
  · intro e en he
    refine ⟨?_,?_,?_⟩
    · intro t ht ht1
      nlinarith only [mul_le_mul_of_nonneg_left (hG t 1 ht ht1.le) en,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht1.le)]
    · intro t ht1
      nlinarith only [mul_le_mul_of_nonneg_left (hG 1 t zero_le_one ht1) en,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht1)]
    · intro eb t ht ht1
      have Hlt : e<1 := eb.trans_lt diskMean_bounds.2
      nlinarith only [mul_le_mul_of_nonneg_left (hG t 1 ht ht1.le) en,mul_pos (sub_pos.mpr Hlt) (sub_pos.mpr ht1)]
  · intro Hbig
    have V := centered_pair_variance τ iB hcB
    change varD τ=2*(∫ x, ‖x‖^2 ∂τ)-(avgD τ τ)^2 at V
    rw [show (∫ x, ‖x‖^2 ∂τ)=1/2 from hBmom,show avgD τ τ=diskMean from hb] at V
    have Hco := coarse_of_sq σ (Real.pi^2/6) (by positivity) h2 hcS hcoarse
    rw [show 2/(Real.pi^2/6)-1=12/Real.pi^2-1 by ring] at Hco
    exact (show varD τ=1-diskMean^2 by linarith).trans_lt ((disk_coarse_strict _ Hbig).trans_le Hco)

/-- True three-dimensional variance comparison from the squared-radius concavity and
ball/sphere constants, strict except for equality almost everywhere with the unit ball. -/
theorem three_ball_strict (μ : Measure E) (S : Set E) (hS : MeasurableSet S)
    (hS1 : μ S=1) (hB1 : μ (ball (0:E) 1)=1)
    (h2 : IntegrableOn (fun x:E=>‖x‖^2) S μ) (hcS : ∫ x in S, x ∂μ = 0)
    (hcB : ∫ x in ball (0:E) 1, x ∂μ = 0) (u : E) (hu : ‖u‖=1)
    (hBmom : (∫ x in ball (0:E) 1, ‖x‖^2 ∂μ)=3/5)
    (hb : avgD (μ.restrict (ball (0:E) 1)) (μ.restrict (ball 0 1))=36/35)
    (G : ℝ→ℝ) (hp : ∀ x:E, G (‖x‖^2)=potential (μ.restrict (ball 0 1)) x)
    (hG : ConcaveOn ℝ (Ici 0) G) (h0 : G 0=3/4) (h1 : G 1=6/5)
    (hcoarse : (avgD (μ.restrict S) (μ.restrict S))^2 ≤ (16/9)*(∫ x in S, ‖x‖^2 ∂μ))
    (hne : ¬ S =ᵐ[μ] ball (0:E) 1) : varD (μ.restrict (ball (0:E) 1)) < varD (μ.restrict S) := by
  let B:Set E:=ball 0 1; let σ:=μ.restrict S; let τ:=μ.restrict B
  have : IsProbabilityMeasure σ := ⟨by simpa [σ] using hS1⟩
  have : IsProbabilityMeasure τ := ⟨by simpa [τ,B] using hB1⟩
  have iB : Integrable (fun x:E=>‖x‖^2) τ := Integrable.of_integral_ne_zero (by change (∫ x in ball (0:E) 1, ‖x‖^2 ∂μ) ≠ 0; rw [hBmom]; norm_num)
  refine core μ S hS hS1 hB1 h2 hcS iB hcB u hu (36/35) (10/9) hb G hp ?_ ?_ hne
  · intro e en he
    let f := fun t:ℝ=>t-2*e*G t
    have hf : ConvexOn ℝ (Ici 0) f := (convexOn_id (convex_Ici _)).sub (ConcaveOn.smul (by positivity : 0 ≤ 2*e) hG)
    have ed : f 0 - f 1 = 9*e/10 - 1 := by dsimp [f]; rw [h0,h1]; ring
    have hl : f 0 ≤ f 1 := by linarith
    have hin (t:ℝ) (ht:0≤t) (ht1:t≤1) : f t ≤ f 1 := by simpa [max_eq_right hl] using hf.le_max_of_mem_Icc (show (0:ℝ)∈Ici 0 by simp) (show (1:ℝ)∈Ici 0 by simp) (show t∈Icc 0 1 from ⟨ht,ht1⟩)
    have hout := (ConvexPotential.capped_unit_sign hf le_rfl (sub_nonpos.mpr hl) (hin (1/3) (by norm_num) (by norm_num))).2
    refine ⟨fun t ht ht1=>hin t ht ht1.le,hout,?_⟩
    intro eb t ht ht1
    have hlt : f 0<f 1 := by linarith only [ed,eb]
    have H := hf.2 (show (0:ℝ)∈Ici 0 by simp) (show (1:ℝ)∈Ici 0 by simp) (sub_nonneg.mpr ht1.le) ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at H
    change f t < f 1
    nlinarith only [H,mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hlt)]
  · intro Hbig
    have V := centered_pair_variance τ iB hcB
    change varD τ=2*(∫ x, ‖x‖^2 ∂τ)-(avgD τ τ)^2 at V
    rw [show (∫ x, ‖x‖^2 ∂τ)=3/5 from hBmom,show avgD τ τ=36/35 from hb] at V
    have Hco := coarse_of_sq σ (16/9) (by norm_num) h2 hcS hcoarse
    rw [show (2/(16/9:ℝ)-1)=1/8 by norm_num] at Hco
    exact (show varD τ=174/1225 by linarith).trans_lt ((three_coarse_strict _ Hbig).trans_le (by linarith only [Hco]))

#print axioms two_ball_strict
#print axioms three_ball_strict
end DistanceVariance.BallReduction
