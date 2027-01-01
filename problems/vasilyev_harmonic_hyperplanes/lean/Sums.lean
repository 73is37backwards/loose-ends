module

public import problems.vasilyev_harmonic_hyperplanes.lean.Waves
public import problems.vasilyev_harmonic_hyperplanes.lean.Geometry

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace VasilyevReflection

def complexFreq {d : ℕ} (a b : E d) (i : Fin d) : ℂ :=
  (a i : ℂ) + Complex.I * (b i : ℂ)

theorem complexFreq_injective {d : ℕ} :
    Function.Injective (fun p : E d × E d => complexFreq p.1 p.2) := by
  intro p q hpq
  apply Prod.ext
  · ext i
    have := congrArg Complex.re (congrFun hpq i)
    simpa [complexFreq, Complex.add_re, Complex.mul_re] using this
  · ext i
    have := congrArg Complex.im (congrFun hpq i)
    simpa [complexFreq, Complex.add_im, Complex.mul_im] using this

lemma phase_complexFreq {d : ℕ} (a b x : E d) :
    phase (complexFreq a b) x = (inner ℝ a x : ℂ) + Complex.I * (inner ℝ b x : ℂ) := by
  simp only [phase, complexFreq, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Complex.ofReal_sum, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma complexFreq_isotropic {d : ℕ} (a b : E d) (hn : ‖a‖ = ‖b‖)
    (ho : inner ℝ a b = 0) : ∑ i, complexFreq a b i ^ 2 = 0 := by
  have H (i : Fin d) : complexFreq a b i ^ 2 =
      ((a i * a i : ℝ) : ℂ) - ((b i * b i : ℝ) : ℂ) +
        Complex.I * ((2 * (a i * b i) : ℝ) : ℂ) := by
    simp only [complexFreq, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination ((b i : ℂ)^2) * Complex.I_sq
  simp_rw [H, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Finset.mul_sum]
  have Ha : ∑ i : Fin d, a i * a i = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [pow_two]
  have Hb : ∑ i : Fin d, b i * b i = ‖b‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [pow_two]
  have Hab : ∑ i : Fin d, a i * b i = 0 := by
    rw [← ho, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [RCLike.inner_apply, mul_comm]
  rw [Ha, Hb, hn, Hab]
  simp

lemma wave_realPair {d : ℕ} (a b : E d) (g : EuclideanIso d) (x : E d) :
    wave (complexFreq a b) (g x) =
      wave (complexFreq a b) (g 0) *
        wave (complexFreq (g.linearIsometryEquiv.symm a) (g.linearIsometryEquiv.symm b)) x := by
  have hg : g x = g.linearIsometryEquiv x + g 0 := by
    simpa using g.map_vadd 0 x
  have H (u : E d) : inner ℝ u (g.linearIsometryEquiv x) =
      inner ℝ (g.linearIsometryEquiv.symm u) x := by
    rw [← g.linearIsometryEquiv.inner_map_map (g.linearIsometryEquiv.symm u) x]
    simp
  rw [hg, wave_add, mul_comm]
  unfold wave
  simp only [phase_complexFreq, H]

variable {d : ℕ} {ι : Type*} [Fintype ι]

def waveSum (z : ι → Fin d → ℂ) (c : ι → ℂ) (x : E d) : ℂ :=
  ∑ i, c i * wave (z i) x

lemma waveSum_contDiff (z : ι → Fin d → ℂ) (c : ι → ℂ) :
    ContDiff ℝ 2 (waveSum z c) := by
  unfold waveSum
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (wave_contDiff (z i))

lemma waveSum_harmonic (z : ι → Fin d → ℂ) (c : ι → ℂ)
    (hz : ∀ i, ∑ k, z i k ^ 2 = 0) :
    EntireHarmonic (waveSum z c) := by
  refine ⟨waveSum_contDiff z c, ?_⟩
  intro x
  change (∑ k : Fin d, iteratedDeriv 2
    (fun t : ℝ => ∑ i : ι, c i * wave (z i) (x+t • basisVec k)) 0) = 0
  have H (k : Fin d) (i : ι) :
      ContDiffAt ℝ 2 (fun t : ℝ => c i * wave (z i) (x+t • basisVec k)) 0 := by
    exact (contDiff_const.mul ((wave_contDiff (z i)).comp
      (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => x+t • basisVec k)))).contDiffAt
  simp_rw [iteratedDeriv_fun_sum (fun i _ => H _ i), iteratedDeriv_const_mul_field]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [(harmonic_wave (z i) (hz i)).2 x, mul_zero]

lemma waveSum_ne_zero [Nonempty ι] (z : ι → Fin d → ℂ) (c : ι → ℂ)
    (hz : Function.Injective z) (hc : ∀ i, c i ≠ 0) :
    waveSum z c ≠ 0 := by
  intro h
  have heq : ∑ i, c i • (wave (z i) : E d → ℂ) = 0 := by
    ext x
    simpa [waveSum] using congrFun h x
  let i : ι := Classical.choice inferInstance
  exact hc i ((linearIndependent_iff'.mp (wave_linearIndependent z hz))
    Finset.univ c heq i (Finset.mem_univ _))

lemma iteratedDeriv_clm {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G] (L : F →L[ℝ] G) (f : ℝ → F)
    (h : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun t => L (f t)) 0 = L (iteratedDeriv 2 f 0) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [show (fun t => L (f t)) = L ∘ f by rfl,
    L.iteratedFDeriv_comp_left h le_rfl]
  rfl

theorem harmonic_clm {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : E d → F) (hf : EntireHarmonic f) :
    EntireHarmonic (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp hf.1, ?_⟩
  intro x
  have H (i : Fin d) : ContDiffAt ℝ 2 (fun t : ℝ => f (x+t • basisVec i)) 0 :=
    (hf.1.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => x+t • basisVec i))).contDiffAt
  simp_rw [iteratedDeriv_clm L _ (H _), ← map_sum, hf.2 x, map_zero]

/-- At least one real component of a nonzero complex harmonic function is nonzero.
Any common zero constraint on the complex function descends to that component. -/
theorem real_harmonic_of_complex (f : E d → ℂ) (hf : EntireHarmonic f)
    (hne : f ≠ 0) (S : Set (E d)) (hzero : ∀ x ∈ S, f x = 0) :
    ∃ g : E d → ℝ, EntireHarmonic g ∧ g ≠ 0 ∧ ∀ x ∈ S, g x = 0 := by
  by_cases hr : (fun x => (f x).re) = 0
  · have hi : (fun x => (f x).im) ≠ 0 := by
      intro hi
      apply hne
      funext x
      apply Complex.ext
      · exact congrFun hr x
      · exact congrFun hi x
    refine ⟨_, harmonic_clm Complex.imCLM f hf, hi, ?_⟩
    intro x hx
    simp [hzero x hx]
  · refine ⟨_, harmonic_clm Complex.reCLM f hf, hr, ?_⟩
    intro x hx
    simp [hzero x hx]

end VasilyevReflection
