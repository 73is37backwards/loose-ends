module

public import problems.maximal_kernel_instability.lean.KernelTransfer

@[expose] public section

set_option warningAsError true

open Filter MeasureTheory Topology
namespace KernelInstability

/-- All operations are insensitive to the single point at zero, so
monotonicity is required on the strictly positive half-line. -/
structure RadialKernel (K : ℝ → ℝ) : Prop where
  integrable : Integrable K
  mass : ∫ y, K y = 1
  nonnegative : ∀ y, 0 ≤ K y
  even : ∀ y, K (-y) = K y
  antitonePos : ∀ x y, 0 < x → x ≤ y → K y ≤ K x

theorem dilate_mass (K : ℝ → ℝ) (S : ℝ) (hS : 0 < S)
    (hK : ∫ y, K y = 1) : ∫ y, Dilate K S y = 1 := by
  unfold Dilate
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hS, hK, smul_eq_mul, mul_one,
    inv_mul_cancel₀ hS.ne']

theorem dilate_radial {K : ℝ → ℝ} (hK : RadialKernel K) (S : ℝ) (hS : 0 < S) :
    RadialKernel (Dilate K S) where
  integrable := integrable_dilate K S hK.integrable hS
  mass := dilate_mass K S hS hK.mass
  nonnegative := fun y => mul_nonneg (inv_nonneg.mpr hS.le) (hK.nonnegative _)
  even := by intro y; simp [Dilate, neg_div, hK.even]
  antitonePos := by
    intro x y hx hxy
    exact mul_le_mul_of_nonneg_left
      (hK.antitonePos _ _ (div_pos hx hS) (div_le_div_of_nonneg_right hxy hS.le))
      (inv_nonneg.mpr hS.le)

theorem mix_radial {ψ K : ℝ → ℝ} (hψ : RadialKernel ψ) (hK : RadialKernel K)
    (η S : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hS : 0 < S) :
    RadialKernel (MixKernel ψ K η S) := by
  have hc : 0 ≤ 1-η := by linarith
  have hD := dilate_radial hK S hS
  refine ⟨(hψ.integrable.const_mul _).add (hD.integrable.const_mul _), ?_, ?_, ?_, ?_⟩
  · unfold MixKernel
    rw [integral_add (hψ.integrable.const_mul _) (hD.integrable.const_mul _),
      integral_const_mul, integral_const_mul, hψ.mass, hD.mass]
    ring
  · intro y
    exact add_nonneg (mul_nonneg hc (hψ.nonnegative y)) (mul_nonneg hη0 (hD.nonnegative y))
  · intro y
    change (1-η)*ψ (-y)+η*Dilate K S (-y) = (1-η)*ψ y+η*Dilate K S y
    rw [hψ.even,hD.even]
  · intro x y hx hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hψ.antitonePos x y hx hxy) hc)
      (mul_le_mul_of_nonneg_left (hD.antitonePos x y hx hxy) hη0)

noncomputable def L1Distance (K H : ℝ → ℝ) : ℝ := ∫ y, ‖K y-H y‖

theorem l1_mix_close {ψ K : ℝ → ℝ} (hψ : RadialKernel ψ) (hK : RadialKernel K)
    (η S : ℝ) (hη0 : 0 ≤ η) (hS : 0 < S) :
    L1Distance (MixKernel ψ K η S) ψ ≤ 2*η := by
  have hD := dilate_radial hK S hS
  have hsub := hD.integrable.sub hψ.integrable
  have heq : (fun y => ‖MixKernel ψ K η S y-ψ y‖) = fun y => η*‖Dilate K S y-ψ y‖ := by
    funext y
    have hh : MixKernel ψ K η S y-ψ y = η*(Dilate K S y-ψ y) := by unfold MixKernel; ring
    rw [hh, norm_mul, Real.norm_eq_abs, abs_of_nonneg hη0]
  have hi := integral_mono hsub.norm (hD.integrable.add hψ.integrable)
    (fun y => by
      change ‖Dilate K S y - ψ y‖ ≤ Dilate K S y + ψ y
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hD.nonnegative y,hψ.nonnegative y])
  have hi' : (∫ y, ‖Dilate K S y-ψ y‖) ≤ 2 := by
    change (∫ y, ‖Dilate K S y-ψ y‖) ≤ ∫ y, Dilate K S y+ψ y at hi
    rw [integral_add hD.integrable hψ.integrable, hD.mass, hψ.mass] at hi
    linarith
  unfold L1Distance
  rw [heq, integral_const_mul]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hi' hη0

theorem avg_lipschitz (K H f : ℝ → ℝ) (x r M : ℝ)
    (hK : Integrable K) (hH : Integrable H)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M) :
    |Avg K f x r-Avg H f x r| ≤ M*L1Distance K H := by
  have hiK := integrable_average_integrand K f x r M hK hf hbound
  have hiH := integrable_average_integrand H f x r M hH hf hbound
  have hi := hiK.sub hiH
  have hboundint : Integrable (fun y => M*‖K y-H y‖) := (hK.sub hH).norm.const_mul M
  have hmon := integral_mono hi.norm hboundint (fun y => by
    change ‖K y*f (x-r*y)-H y*f (x-r*y)‖ ≤ M*‖K y-H y‖
    rw [← sub_mul,norm_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _))
  unfold Avg L1Distance
  rw [← integral_sub hiK hiH, ← Real.norm_eq_abs, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans hmon

theorem maximal_lipschitz {K H : ℝ → ℝ} (hK : RadialKernel K) (hH : RadialKernel H)
    (f : ℝ → ℝ) (x M : ℝ) (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ M)
    (hf0 : ∀ y, 0 ≤ f y) :
    |Maximal K f x-Maximal H f x| ≤ M*L1Distance K H := by
  have hKU : ∀ r>0, Avg K f x r≤M := fun r _ =>
    avg_le K f x r M hK.integrable hK.mass hK.nonnegative hf hbound hf0
  have hHU : ∀ r>0, Avg H f x r≤M := fun r _ =>
    avg_le H f x r M hH.integrable hH.mass hH.nonnegative hf hbound hf0
  have h1 : Maximal K f x ≤ Maximal H f x+M*L1Distance K H := by
    apply posSup_le
    intro r hr
    have h := (abs_le.mp (avg_lipschitz K H f x r M hK.integrable hH.integrable hf hbound)).2
    have hh : Avg H f x r≤Maximal H f x := le_posSup _ _ hHU r hr
    linarith
  have h2 : Maximal H f x ≤ Maximal K f x+M*L1Distance K H := by
    apply posSup_le
    intro r hr
    have h := (abs_le.mp (avg_lipschitz K H f x r M hK.integrable hH.integrable hf hbound)).1
    have hh : Avg K f x r≤Maximal K f x := le_posSup _ _ hKU r hr
    linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩


end KernelInstability
