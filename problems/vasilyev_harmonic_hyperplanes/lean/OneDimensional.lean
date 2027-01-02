module

public import problems.vasilyev_harmonic_hyperplanes.lean.Lattice
public import problems.vasilyev_harmonic_hyperplanes.lean.HarmonicNecessity

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace VasilyevReflection

namespace NormalPlane

lemma coordinate_sq (H : NormalPlane 1) : (H.normal 0)^2 = 1 := by
  have hn := H.normal_self
  rw [PiLp.inner_apply, Fin.sum_univ_one] at hn
  simpa [RCLike.inner_apply, pow_two] using hn

lemma point_coordinate (H : NormalPlane 1) {x : E 1} (hx : x ∈ H.points) :
    x 0 = H.offset * H.normal 0 := by
  change inner ℝ H.normal x = H.offset at hx
  have h : H.normal 0 * x 0 = H.offset := by
    simpa [PiLp.inner_apply, mul_comm] using hx
  calc
    x 0 = (H.normal 0)^2 * x 0 := by rw [H.coordinate_sq, one_mul]
    _ = (H.normal 0 * x 0) * H.normal 0 := by ring
    _ = H.offset * H.normal 0 := by rw [h]

lemma mirror_coordinate (H : NormalPlane 1) (x : E 1) :
    (H.mirror x) 0 = 2 * H.offset * H.normal 0 - x 0 := by
  rw [H.mirror_apply]
  have h : inner ℝ H.normal x = H.normal 0 * x 0 := by
    simp [PiLp.inner_apply, mul_comm]
  rw [h]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    x 0 - 2 * (H.normal 0 * x 0 - H.offset) * H.normal 0 =
      x 0 - 2 * x 0 * (H.normal 0)^2 + 2 * H.offset * H.normal 0 := by ring
    _ = _ := by rw [H.coordinate_sq]; ring

end NormalPlane

lemma eq_zero_of_translation_span_ne_top {G : Subgroup (EuclideanIso 1)}
    (h : translationSpan G ≠ ⊤) (v : E 1) (hvG : v ∈ translationVectors G) : v = 0 := by
  by_contra hv
  have he : (ℝ ∙ v) = (⊤ : Submodule ℝ (E 1)) := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv]
    simp
  have hs : (ℝ ∙ v) ≤ translationSpan G := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Submodule.subset_span hvG
  rw [he] at hs
  exact h (top_le_iff.mp hs)

lemma plane_coordinates_equal {m : ℕ} (H : Fin m → NormalPlane 1)
    (ht : translationSpan (reflectionGroup H) ≠ ⊤) (i j : Fin m) :
    (H i).offset * (H i).normal 0 = (H j).offset * (H j).normal 0 := by
  let g := (H i).mirror * (H j).mirror
  have hg : g ∈ reflectionGroup H :=
    (reflectionGroup H).mul_mem
      (Subgroup.subset_closure ⟨i,rfl⟩) (Subgroup.subset_closure ⟨j,rfl⟩)
  have hc (x : E 1) : (g x) 0 =
      x 0 + 2*((H i).offset * (H i).normal 0 - (H j).offset * (H j).normal 0) := by
    change ((H i).mirror ((H j).mirror x)) 0 = _
    rw [NormalPlane.mirror_coordinate, NormalPlane.mirror_coordinate]
    ring
  have hv : g 0 ∈ translationVectors (reflectionGroup H) := by
    refine ⟨g,hg,?_⟩
    intro x
    ext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rw [PiLp.add_apply, hc, hc]
    simp
  have hz := eq_zero_of_translation_span_ne_top ht (g 0) hv
  have hz' := congrArg (fun x : E 1 => x 0) hz
  rw [hc] at hz'
  simp at hz'
  linarith

lemma harmonic_coordinate_affine (c : ℝ) :
    EntireHarmonic (fun x : E 1 => x 0 - c) := by
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ 2 (fun x : E 1 => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0) x - c)
    exact (ContinuousLinearMap.contDiff _).sub contDiff_const
  intro x
  rw [Fin.sum_univ_one]
  have h : (fun t : ℝ => (x + t • basisVec (0 : Fin 1)) 0 - c) =
      fun t => (x 0 - c) + t := by
    funext t
    simp [basisVec]
    ring
  rw [h, iteratedDeriv_const_add (f := fun t : ℝ => t) (by norm_num) (x 0 - c)]
  norm_num [iteratedDeriv_fun_id]

lemma coordinate_affine_ne_zero (c : ℝ) : (fun x : E 1 => x 0 - c) ≠ 0 := by
  intro h
  have H := congrFun h ((c+1) • basisVec (0 : Fin 1))
  simp [basisVec] at H

/-- In dimension one, harmonic functions are affine. If the actual translations do not span
the line, all the specified reflection points are the same, and a nonzero affine function
vanishes on them. -/
theorem one_dimensional_sufficiency {m : ℕ} (H : Fin m → NormalPlane 1)
    (ht : translationSpan (reflectionGroup H) ≠ ⊤) :
    AdmitsHarmonic H := by
  classical
  by_cases hm : m = 0
  · subst m
    exact ⟨_, harmonic_coordinate_affine 0, coordinate_affine_ne_zero 0,
      fun i => Fin.elim0 i⟩
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let c := (H i).offset * (H i).normal 0
  refine ⟨_, harmonic_coordinate_affine c, coordinate_affine_ne_zero c, ?_⟩
  intro j x hx
  change x 0 - c = 0
  rw [(H j).point_coordinate hx, plane_coordinates_equal H ht j i, sub_self]

end VasilyevReflection
