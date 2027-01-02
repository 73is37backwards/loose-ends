module

public import problems.vasilyev_harmonic_hyperplanes.lean.Sums
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace VasilyevReflection

abbrev OrthogonalGroup (d : ℕ) := E d ≃ₗᵢ[ℝ] E d

def linearPart {d : ℕ} : EuclideanIso d →* OrthogonalGroup d where
  toFun g := g.linearIsometryEquiv
  map_one' := rfl
  map_mul' _g _h := rfl

def PointGroup {d : ℕ} (G : Subgroup (EuclideanIso d)) : Subgroup (OrthogonalGroup d) :=
  G.map linearPart

def detSign {d : ℕ} (k : OrthogonalGroup d) : ℝ :=
  LinearMap.det k.toLinearMap

lemma detSign_mul {d : ℕ} (k l : OrthogonalGroup d) :
    detSign (k*l) = detSign k * detSign l := by
  exact map_mul (LinearMap.det : (E d →ₗ[ℝ] E d) →* ℝ) k.toLinearMap l.toLinearMap

lemma detSign_ne_zero {d : ℕ} (k : OrthogonalGroup d) :
    detSign k ≠ 0 := by
  rw [detSign, ← LinearEquiv.coe_det k.toLinearEquiv]
  exact Units.ne_zero (LinearEquiv.det k.toLinearEquiv)

lemma detSign_mirror {d : ℕ} (H : NormalPlane d) :
    detSign (linearPart H.mirror) = -1 := by
  change LinearMap.det (ℝ ∙ H.normal)ᗮ.reflection.toLinearMap = -1
  have hn : H.normal ≠ 0 := by
    intro hz
    have := H.unit_normal
    rw [hz, norm_zero] at this
    norm_num at this
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hn, pow_one]

lemma affine_linear_add_zero {d : ℕ} (g : EuclideanIso d) (x : E d) :
    g x = linearPart g x + g 0 := by
  change g x = g.linearIsometryEquiv x + g 0
  simpa using g.map_vadd 0 x

lemma wave_translation_period {d : ℕ} (a b v : E d)
    (ha : inner ℝ a v = 0)
    (hb : ∃ n : ℤ, inner ℝ b v = n * (2 * Real.pi)) :
    wave (complexFreq a b) v = 1 := by
  obtain ⟨n, hn⟩ := hb
  rw [wave, phase_complexFreq, ha, hn]
  push_cast
  rw [zero_add]
  convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

def pointPart {d : ℕ} {G : Subgroup (EuclideanIso d)} (g : G) : PointGroup G :=
  ⟨linearPart g.1, ⟨g.1, g.2, rfl⟩⟩

def representative {d : ℕ} {G : Subgroup (EuclideanIso d)} (k : PointGroup G) : G :=
  ⟨Classical.choose k.2, (Classical.choose_spec k.2).1⟩

@[simp] lemma representative_part {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (k : PointGroup G) :
    linearPart (representative k).1 = k.1 :=
  (Classical.choose_spec k.2).2

lemma wave_representative_independent {d : ℕ} {G : Subgroup (EuclideanIso d)}
    (a b : E d) (hper : ∀ v ∈ translationVectors G, wave (complexFreq a b) v = 1)
    (g h : G) (heq : linearPart g.1 = linearPart h.1) (x : E d) :
    wave (complexFreq a b) (g.1 x) = wave (complexFreq a b) (h.1 x) := by
  let t : EuclideanIso d := g.1 * (h.1)⁻¹
  have ht : t ∈ G := G.mul_mem g.2 (G.inv_mem h.2)
  have hl : linearPart t = 1 := by
    simp [t, heq]
  have hv : t 0 ∈ translationVectors G := by
    refine ⟨t, ht, ?_⟩
    intro y
    rw [affine_linear_add_zero, hl]
    rfl
  have hg : g.1 x = t (h.1 x) := by
    simp [t, AffineIsometryEquiv.coe_mul]
  rw [hg, affine_linear_add_zero t, hl]
  change wave (complexFreq a b) (h.1 x + t 0) = _
  rw [wave_add, hper _ hv, mul_one]

/-- The finite signed orbit sum; arbitrary affine offsets are retained. -/
def alternatingWave {d : ℕ} (G : Subgroup (EuclideanIso d)) [Fintype (PointGroup G)]
    (a b : E d) (x : E d) : ℂ :=
  ∑ k : PointGroup G, (detSign k.1 : ℂ) * wave (complexFreq a b) ((representative k).1 x)

lemma alternatingWave_transform {d : ℕ} (G : Subgroup (EuclideanIso d)) [Fintype (PointGroup G)]
    (a b : E d) (hper : ∀ v ∈ translationVectors G, wave (complexFreq a b) v = 1)
    (x : E d) (g : G) :
    (detSign (linearPart g.1) : ℂ) * alternatingWave G a b (g.1 x) =
      alternatingWave G a b x := by
  let l := pointPart g
  unfold alternatingWave
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight l)
  intro k
  change (detSign (linearPart g.1) : ℂ) *
    ((detSign k.1 : ℂ) * wave (complexFreq a b) ((representative k).1 (g.1 x))) =
      (detSign (k*l).1 : ℂ) * wave (complexFreq a b) ((representative (k*l)).1 x)
  have hr : linearPart (representative k * g).1 = linearPart (representative (k*l)).1 := by
    simp [l, pointPart]
  have hw := wave_representative_independent a b hper (representative k * g)
    (representative (k*l)) hr x
  change wave (complexFreq a b) ((representative k).1 (g.1 x)) = _ at hw
  rw [hw]
  change _ = (detSign (k.1 * linearPart g.1) : ℂ) * _
  rw [detSign_mul, Complex.ofReal_mul]
  ring

lemma alternatingWave_eq_sum {d : ℕ} (G : Subgroup (EuclideanIso d)) [Fintype (PointGroup G)]
    (a b : E d) :
    alternatingWave G a b =
      waveSum (fun k : PointGroup G => complexFreq (k.1.symm a) (k.1.symm b))
        (fun k => (detSign k.1 : ℂ) * wave (complexFreq a b) ((representative k).1 0)) := by
  funext x
  unfold alternatingWave waveSum
  apply Finset.sum_congr rfl
  intro k _
  rw [wave_realPair]
  have hk : (representative k).1.linearIsometryEquiv = k.1 := representative_part k
  rw [hk]
  ring

lemma alternatingWave_harmonic {d : ℕ} (G : Subgroup (EuclideanIso d)) [Fintype (PointGroup G)]
    (a b : E d) (hn : ‖a‖ = ‖b‖) (ho : inner ℝ a b = 0) :
    EntireHarmonic (alternatingWave G a b) := by
  rw [alternatingWave_eq_sum]
  apply waveSum_harmonic
  intro k
  apply complexFreq_isotropic
  · simpa only [LinearIsometryEquiv.norm_map] using hn
  · simpa only [LinearIsometryEquiv.inner_map_map] using ho

/-- A pair of real vectors with trivial joint stabilizer is a regular isotropic frequency. -/
def RegularPair {d : ℕ} (K : Subgroup (OrthogonalGroup d)) (a b : E d) : Prop :=
  ∀ k : K, k.1 a = a → k.1 b = b → k = 1

lemma alternatingWave_ne_zero {d : ℕ} (G : Subgroup (EuclideanIso d)) [Fintype (PointGroup G)]
    (a b : E d) (hreg : RegularPair (PointGroup G) a b) :
    alternatingWave G a b ≠ 0 := by
  rw [alternatingWave_eq_sum]
  apply waveSum_ne_zero
  · intro k l heq
    have hp : (k.1.symm a, k.1.symm b) = (l.1.symm a, l.1.symm b) :=
      @complexFreq_injective d _ _ (show
        complexFreq (k.1.symm a) (k.1.symm b) =
          complexFreq (l.1.symm a) (l.1.symm b) from heq)
    have ha : k.1.symm a = l.1.symm a := congrArg Prod.fst hp
    have hb : k.1.symm b = l.1.symm b := congrArg Prod.snd hp
    have hkl : k*l⁻¹ = 1 := by
      apply hreg
      · change k.1 (l.1.symm a) = a
        rw [← ha]
        simp
      · change k.1 (l.1.symm b) = b
        rw [← hb]
        simp
    calc
      k = k*l⁻¹*l := by group
      _ = l := by rw [hkl, one_mul]
  · intro k
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (detSign_ne_zero k.1))
      (Complex.exp_ne_zero _)

/-- Finite point group and a regular periodic isotropic frequency produce the desired global
harmonic function. No chamber or choice of a fundamental region is needed. -/
theorem exists_harmonic_of_regular_pair {d m : ℕ} (H : Fin m → NormalPlane d)
    [Fintype (PointGroup (reflectionGroup H))]
    (a b : E d) (hn : ‖a‖ = ‖b‖) (ho : inner ℝ a b = 0)
    (hreg : RegularPair (PointGroup (reflectionGroup H)) a b)
    (hper : ∀ v ∈ translationVectors (reflectionGroup H),
      inner ℝ a v = 0 ∧ ∃ n : ℤ, inner ℝ b v = n * (2 * Real.pi)) :
    ∃ f : E d → ℝ, EntireHarmonic f ∧ f ≠ 0 ∧
      ∀ i x, x ∈ (H i).points → f x = 0 := by
  have hp (v) (hv : v ∈ translationVectors (reflectionGroup H)) :
      wave (complexFreq a b) v = 1 :=
    wave_translation_period a b v (hper v hv).1 (hper v hv).2
  let f := alternatingWave (reflectionGroup H) a b
  have hzero : ∀ i x, x ∈ (H i).points → f x = 0 := by
    intro i x hx
    let g : reflectionGroup H := ⟨(H i).mirror,
      Subgroup.subset_closure ⟨i, rfl⟩⟩
    have ht := alternatingWave_transform (reflectionGroup H) a b hp x g
    change (detSign (linearPart (H i).mirror) : ℂ) * f ((H i).mirror x) = f x at ht
    rw [(H i).mirror_fixed_iff x |>.mpr hx, detSign_mirror] at ht
    push_cast at ht
    linear_combination - (1/2 : ℂ) * ht
  obtain ⟨u, hu, hne, hzu⟩ := real_harmonic_of_complex f
    (alternatingWave_harmonic _ a b hn ho) (alternatingWave_ne_zero _ a b hreg)
    {x | ∃ i, x ∈ (H i).points}
    (by rintro x ⟨i, hi⟩; exact hzero i x hi)
  exact ⟨u, hu, hne, fun i x hx => hzu x ⟨i, hx⟩⟩

end VasilyevReflection
