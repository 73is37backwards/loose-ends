module

public import problems.vasilyev_harmonic_hyperplanes.lean.Necessity
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace VasilyevReflection

/-- A nonzero normal derivative at one point of a hyperplane of zeros gives a patch where
there are no other zeros. Proved via Rolle along the normal segment, without assuming
implicit-function or analytic-factorization machinery. -/
theorem local_patch_of_normal_derivative {d : ℕ} (H : NormalPlane d)
    (f : Point d → ℝ) (hf : ContDiff ℝ 1 f) (hvan : VanishesOn f H)
    {p : Point d} (hp : p ∈ H.points)
    (hreg : fderiv ℝ f p H.normal ≠ 0) : LocalZeroPatch f H := by
  have hc : Continuous (fun x => fderiv ℝ f x H.normal) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hn : {x : Point d | fderiv ℝ f x H.normal ≠ 0} ∈ nhds p :=
    hc.continuousAt.eventually_ne hreg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨p, hp, δ / 3, by positivity, ?_⟩
  intro x hx hzero
  by_contra hnot
  let t : ℝ := inner ℝ H.normal x - H.offset
  have ht : t ≠ 0 := by
    intro ht0
    apply hnot
    exact sub_eq_zero.mp ht0
  let q := x - t • H.normal
  have hq : q ∈ H.points := by
    change inner ℝ H.normal (x - t • H.normal) = H.offset
    rw [inner_sub_right, real_inner_smul_right, H.normal_self, mul_one]
    dsimp [t]
    ring
  have hp0 : inner ℝ H.normal p = H.offset := hp
  have htbound : |t| ≤ ‖x - p‖ := by
    have hh := abs_real_inner_le_norm H.normal (x - p)
    rw [inner_sub_right, hp0, H.unit_normal, one_mul] at hh
    exact hh
  let L : ℝ → Point d := fun s => q + s • (t • H.normal)
  have hcL : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have hL0 : L 0 = q := by simp [L]
  have hL1 : L 1 = x := by simp [L, q]
  obtain ⟨s, hs, hder⟩ := exists_deriv_eq_zero (f := f ∘ L)
    (a := 0) (b := 1) (by norm_num) (hf.continuous.comp hcL).continuousOn
    (by simpa [Function.comp_apply, hL0, hL1, hzero] using hvan q hq)
  have hdL : HasDerivAt L (t • H.normal) s := by
    simpa [L] using ((hasDerivAt_id s).smul_const (t • H.normal)).const_add q
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hh := ((hdiff (L s)).hasFDerivAt.comp_hasDerivAt s hdL).deriv
  rw [hder, map_smul] at hh
  have hz : fderiv ℝ f (L s) H.normal = 0 := by
    rw [smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ht
  have hst : |s * t - t| ≤ |t| := by
    rw [← sub_one_mul, abs_mul, abs_of_nonpos (by linarith [hs.2])]
    have hb : -(s - 1) ≤ 1 := by linarith [hs.1]
    simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg t)
  have hdist : dist (L s) p < δ := by
    rw [dist_eq_norm]
    have he : L s - p = (x - p) + (s * t - t) • H.normal := by
      dsimp [L, q]
      rw [← mul_smul s t H.normal, sub_smul (s * t) t H.normal]
      abel
    rw [he]
    calc
      _ ≤ ‖x - p‖ + ‖(s * t - t) • H.normal‖ := norm_add_le _ _
      _ = ‖x - p‖ + |s * t - t| := by rw [norm_smul, Real.norm_eq_abs, H.unit_normal, mul_one]
      _ ≤ ‖x - p‖ + |t| := by linarith
      _ < δ := by
        rw [dist_eq_norm] at hx
        linarith
  exact (hball hdist) hz

end VasilyevReflection
