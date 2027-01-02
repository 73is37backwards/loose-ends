module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace VasilyevReflection

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def basisVec {d : ℕ} (i : Fin d) : E d := PiLp.single 2 i 1

/-- Coordinate expression of harmonicity, equivalent to the usual Euclidean Laplacian. -/
def EntireHarmonic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} (f : E d → F) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ x, ∑ i : Fin d,
    iteratedDeriv 2 (fun t : ℝ => f (x + t • basisVec i)) 0 = 0

def phase {d : ℕ} (z : Fin d → ℂ) (x : E d) : ℂ :=
  ∑ i, z i * (x i : ℂ)

def wave {d : ℕ} (z : Fin d → ℂ) (x : E d) : ℂ :=
  Complex.exp (phase z x)

@[simp] lemma phase_zero {d : ℕ} (z : Fin d → ℂ) : phase z 0 = 0 := by
  simp [phase]

lemma phase_add {d : ℕ} (z : Fin d → ℂ) (x y : E d) :
    phase z (x+y) = phase z x + phase z y := by
  simp [phase, mul_add, Finset.sum_add_distrib]

lemma phase_smul {d : ℕ} (z : Fin d → ℂ) (t : ℝ) (x : E d) :
    phase z (t • x) = (t : ℂ) * phase z x := by
  simp only [phase, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] lemma phase_basisVec {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    phase z (basisVec i) = z i := by
  rw [phase]
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp) |>.trans ?_
  · simp [basisVec, hj]
  · simp [basisVec]

@[simp] lemma wave_zero {d : ℕ} (z : Fin d → ℂ) : wave z 0 = 1 := by simp [wave]

lemma wave_add {d : ℕ} (z : Fin d → ℂ) (x y : E d) :
    wave z (x+y) = wave z x * wave z y := by simp [wave, phase_add, Complex.exp_add]

/-- Every exponential wave is an additive character with values in the multiplicative complex field. -/
def waveCharacter {d : ℕ} (z : Fin d → ℂ) : Multiplicative (E d) →* ℂ where
  toFun x := wave z (Multiplicative.toAdd x)
  map_one' := wave_zero z
  map_mul' _x _y := wave_add z _ _

lemma hasDerivAt_waveLine (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (a + (s : ℂ) * b))
      (Complex.exp (a + (t : ℂ) * b) * b) t := by
  have H : HasDerivAt (fun s : ℂ => Complex.exp (a + s * b))
      (Complex.exp (a + (t : ℂ) * b) * b) (t : ℂ) := by
    simpa using (((hasDerivAt_id (t : ℂ)).mul_const b).const_add a).cexp
  exact H.comp_ofReal

lemma waveCharacter_injective {d : ℕ} :
    Function.Injective (waveCharacter (d := d)) := by
  intro z w heq
  funext i
  have h : (fun t : ℝ => Complex.exp ((t : ℂ) * z i)) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * w i)) := by
    funext t
    have H := congrArg (fun c : Multiplicative (E d) →* ℂ =>
      c (Multiplicative.ofAdd (t • basisVec i))) heq
    simpa [waveCharacter, wave, phase_smul] using H
  have hz := hasDerivAt_waveLine 0 (z i) 0
  have hw := hasDerivAt_waveLine 0 (w i) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero, one_mul, zero_add] at hz hw
  rw [h] at hz
  exact hz.unique hw

/-- Distinct complex frequencies yield a linearly independent collection of global waves. -/
theorem wave_linearIndependent {d : ℕ} {ι : Type*} (z : ι → Fin d → ℂ)
    (hz : Function.Injective z) : LinearIndependent ℂ
      (fun i => (wave (z i) : E d → ℂ)) := by
  have H := (linearIndependent_monoidHom (Multiplicative (E d)) ℂ).comp
    (waveCharacter ∘ z) (waveCharacter_injective.comp hz)
  exact H.map' (LinearEquiv.funCongrLeft ℂ ℂ Multiplicative.ofAdd).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ Multiplicative.ofAdd).ker

lemma wave_line {d : ℕ} (z : Fin d → ℂ) (x : E d) (i : Fin d) :
    (fun t : ℝ => wave z (x + t • basisVec i)) =
      fun t : ℝ => Complex.exp (phase z x + (t : ℂ) * z i) := by
  funext t; simp [wave, phase_add, phase_smul]

lemma wave_second (a b : ℂ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => Complex.exp (a + (s : ℂ) * b)) t =
      Complex.exp (a + (t : ℂ) * b) * b^2 := by
  rw [show (2 : ℕ)=1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h : deriv (fun s : ℝ => Complex.exp (a + (s : ℂ) * b)) =
      fun s : ℝ => Complex.exp (a + (s : ℂ) * b) * b := by
    funext s; exact (hasDerivAt_waveLine a b s).deriv
  rw [h, ((hasDerivAt_waveLine a b t).mul_const b).deriv]
  ring

lemma wave_contDiff {d : ℕ} (z : Fin d → ℂ) : ContDiff ℝ 2 (wave z) := by
  unfold wave phase
  change ContDiff ℝ 2 (fun x : E d => Complex.exp (∑ i, z i *
    (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin d => ℝ) i)) x))
  apply ContDiff.cexp
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (ContinuousLinearMap.contDiff _)

theorem harmonic_wave {d : ℕ} (z : Fin d → ℂ) (hz : ∑ i, z i ^ 2 = 0) :
    EntireHarmonic (wave z) := by
  refine ⟨wave_contDiff z, ?_⟩
  intro x
  simp_rw [wave_line z x, wave_second, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Finset.mul_sum, hz, mul_zero]

end VasilyevReflection
