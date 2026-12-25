module

public import problems.steinerberger_distance_variance.lean.PublishedInputs

@[expose] public section

noncomputable section
namespace DistanceVariance.Cavity
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Difference of two set integrals is supported on the two exchanged pieces. -/
private lemma swap_integral {X:Type*} [MeasurableSpace X] (μ:Measure X) (A B:Set X)
    (hA:MeasurableSet A) (hB:MeasurableSet B) (f:X→ℝ) (hi:Integrable f μ) :
    (∫ x in A,f x ∂μ)-(∫ x in B,f x ∂μ) =
      (∫ x in A\B,f x ∂μ)-(∫ x in B\A,f x ∂μ) := by
  let C := A∩B
  have ea : A\B=A\C := by ext x; simp [C]
  have eb : B\A=B\C := by ext x; simp [C]
  rw [ea,eb,setIntegral_sdiff (hA.inter hB) hi.integrableOn inter_subset_left,
    setIntegral_sdiff (hA.inter hB) hi.integrableOn inter_subset_right]
  ring

def pot (μ:Measure E) (B:Set E) (x:E) : ℝ := ∫ y in B, dist x y ∂μ

private lemma pair_int (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ:Integrable (fun x:E=>‖x‖) μ) (hν:Integrable (fun x:E=>‖x‖) ν) :
    Integrable (fun z:E×E=>dist z.1 z.2) (μ.prod ν) :=
  ((hμ.comp_fst ν).add (hν.comp_snd μ)).mono' (by fun_prop) (ae_of_all _ fun z => by
    simpa [dist_eq_norm] using norm_sub_le z.1 z.2)

private lemma swap_pair (μ:Measure E) [IsFiniteMeasure μ] (hn:Integrable (fun x:E=>‖x‖) μ)
  (S T:Set E) : pairDistance μ S T=pairDistance μ T S := by
  have H := integral_integral_swap (μ:=μ.restrict S) (ν:=μ.restrict T)
    (f:=fun a b:E=>dist a b) (pair_int _ _ hn.integrableOn hn.integrableOn)
  simpa only [pairDistance,dist_comm] using H

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma pot_diff (μ:Measure E) [IsFiniteMeasure μ] (hn:Integrable (fun x:E=>‖x‖) μ)
    (A B:Set E) (hA:MeasurableSet A) (hB:MeasurableSet B) (x:E) :
    pot μ A x-pot μ B x = pot μ (A\B) x-pot μ (B\A) x := by
  apply swap_integral μ A B hA hB _ (f:=fun z:E=>dist x z)
  exact ((integrable_const ‖x‖).add hn).mono' (by fun_prop) (ae_of_all _ fun z => by
    simpa [dist_eq_norm] using norm_sub_le x z)

private lemma pot_int (μ:Measure E) [IsFiniteMeasure μ] (hn:Integrable (fun x:E=>‖x‖) μ) (T:Set E) :
    Integrable (pot μ T) μ := (pair_int μ (μ.restrict T) hn hn.integrableOn).integral_prod_left

/-- Finite, quantitative perturbation bound. The two exchanged pieces have mass h,
fit in the radius-two ball, and one lies at squared radii ≤R². No shape derivative,
regular boundary or limiting interchange is used. -/
theorem finite_exchange (μ:Measure E) [IsFiniteMeasure μ]
    (hi:Integrable (fun x:E=>‖x‖^2) μ) (hn:Integrable (fun x:E=>‖x‖) μ)
    (A B:Set E) (hA:MeasurableSet A) (hB:MeasurableSet B)
    (ma:μ A=1) (mb:μ B=1) (ca:∫x in A,x ∂μ=0) (cb:∫x in B,x ∂μ=0)
    (h R G g : ℝ) (hH:μ.real (A\B)=h) (hI:μ.real (B\A)=h)
    (boxA:∀ x∈A,‖x‖≤2) (boxB:∀ x∈B,‖x‖≤2)
    (upper:∀ x∈A\B,‖x‖^2≤R^2)
    (pH:∀ x∈A\B,G≤pot μ B x) (pI:∀ x∈B\A,pot μ B x≤g) :
    variance (fun z:E×E=>dist z.1 z.2) ((μ.restrict A).prod (μ.restrict A)) -
      variance (fun z:E×E=>dist z.1 z.2) ((μ.restrict B).prod (μ.restrict B)) ≤
      2*h*(R^2-2*pairDistance μ B B*(G-g-4*h)) := by
  let H := A\B
  let I := B\A
  change μ.real H = h at hH
  change μ.real I = h at hI
  have hHm : MeasurableSet H := hA.diff hB
  have hIm : MeasurableSet I := hB.diff hA
  have hP (S:Set E) := pot_int μ hn S
  have near (x:E) (hx:‖x‖≤2) (T:Set E) (hmeas:MeasurableSet T) (hsub:∀y∈T,‖y‖≤2)
      (hm:μ.real T=h) : 0≤pot μ T x ∧ pot μ T x≤4*h := by
    constructor
    · exact integral_nonneg (fun _=>dist_nonneg)
    · have ii : Integrable (fun z:E=>dist x z) μ :=
        ((integrable_const ‖x‖).add hn).mono' (by fun_prop) (ae_of_all _ fun z => by
          simpa [dist_eq_norm] using norm_sub_le x z)
      have hh := setIntegral_mono_on ii.integrableOn (integrable_const (4:ℝ)).integrableOn hmeas
        (fun y hy => (show dist x y ≤ 4 from by rw [dist_eq_norm]; linarith only [norm_sub_le x y,hx,hsub y hy]))
      simpa only [setIntegral_const,smul_eq_mul,hm,mul_comm h,pot] using hh
  have dpot (x:E) (hx:‖x‖≤2) : -(4*h)≤pot μ A x-pot μ B x ∧ pot μ A x-pot μ B x≤4*h := by
    rw [pot_diff μ hn A B hA hB x]
    obtain ⟨hl,hu⟩ := near x hx H hHm (fun y hy=>boxA y hy.1) hH
    obtain ⟨il,iu⟩ := near x hx I hIm (fun y hy=>boxB y hy.1) hI
    change -(4*h) ≤ pot μ H x-pot μ I x ∧ pot μ H x-pot μ I x ≤ 4*h
    constructor <;> linarith only [hl,hu,il,iu]
  have low (f:E→ℝ) (i:Integrable f μ) (c:ℝ) (hl:∀x∈H,c≤f x) :
      h*c ≤ ∫ x in H,f x ∂μ := by
    simpa only [setIntegral_const,smul_eq_mul,hH] using
      setIntegral_mono_on (integrable_const c).integrableOn i.integrableOn hHm hl
  have high (f:E→ℝ) (i:Integrable f μ) (c:ℝ) (hl:∀x∈I,f x≤c) :
      (∫ x in I,f x ∂μ) ≤ h*c := by
    simpa only [setIntegral_const,smul_eq_mul,hI] using
      setIntegral_mono_on i.integrableOn (integrable_const c).integrableOn hIm hl
  have A1 := low (pot μ A) (hP A) (G-4*h) (fun x hx=>by linarith only [pH x hx,(dpot x (boxA x hx.1)).1])
  have A2 := high (pot μ A) (hP A) (g+4*h) (fun x hx=>by linarith only [pI x hx,(dpot x (boxB x hx.1)).2])
  have B1 := low (pot μ B) (hP B) G pH
  have B2 := high (pot μ B) (hP B) g pI
  have DH (T:Set E) : pairDistance μ A T-pairDistance μ B T =
      (∫ x in H,pot μ T x ∂μ)-(∫ x in I,pot μ T x ∂μ) := swap_integral μ A B hA hB _ (hP T)
  have eDelta : 2*h*(G-g-4*h) ≤ pairDistance μ A A-pairDistance μ B B := by
    have dA := DH A; have dB := DH B
    rw [swap_pair μ hn B A] at dA
    linarith only [A1,A2,B1,B2,dA,dB]
  have mDelta : (∫x in A,‖x‖^2 ∂μ)-(∫x in B,‖x‖^2 ∂μ)≤ h*R^2 := by
    rw [swap_integral μ A B hA hB _ hi]
    have H' := setIntegral_mono_on hi.integrableOn (integrable_const (R^2)).integrableOn hHm upper
    simp only [setIntegral_const,smul_eq_mul,hH] at H'
    exact (sub_le_self _ (integral_nonneg (fun _=>sq_nonneg _))).trans H'
  have : IsProbabilityMeasure (μ.restrict A) := ⟨by simpa using ma⟩
  have : IsProbabilityMeasure (μ.restrict B) := ⟨by simpa using mb⟩
  rw [centered_pair_variance _ hi.integrableOn ca,centered_pair_variance _ hi.integrableOn cb]
  change 2*(∫x in A,‖x‖^2 ∂μ)-(pairDistance μ A A)^2-
    (2*(∫x in B,‖x‖^2 ∂μ)-(pairDistance μ B B)^2)≤_
  have nonneg : 0≤pairDistance μ B B := integral_nonneg (fun _=>integral_nonneg fun _=>dist_nonneg)
  nlinarith only [mul_le_mul_of_nonneg_left eDelta nonneg,mDelta,sq_nonneg (pairDistance μ A A-pairDistance μ B B)]

end DistanceVariance.Cavity
#print axioms DistanceVariance.Cavity.finite_exchange
