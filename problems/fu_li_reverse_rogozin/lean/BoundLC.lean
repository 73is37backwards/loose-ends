module

public import problems.fu_li_reverse_rogozin.lean.Closure
public import problems.fu_li_reverse_rogozin.lean.LCTruncate

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Metric
open scoped ENNReal Topology

theorem lc_interval_mass_bound {f:ℝ→ℝ} (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1)
    {a b C:ℝ} (hab:a≤b) (hC:∀ x∈Icc a b,C≤f x) : C*(b-a)≤1 := by
  have H := intervalIntegral.integral_mono_on (μ:=volume) hab
    (intervalIntegrable_const (c:=C)) hi.intervalIntegrable hC
  rw [intervalIntegral.integral_const,intervalIntegral.integral_of_le hab,smul_eq_mul,mul_comm (b-a) C] at H
  exact H.trans (h1 ▸ setIntegral_le_integral (s:=Ioc a b) hi (ae_of_all _ hn))

theorem lc_two_positive {f:ℝ→ℝ} (hn:∀x,0≤f x) (h1:∫x,f x=1) :
    ∃ x y:ℝ, x≠y ∧ 0<f x ∧ 0<f y := by
  obtain ⟨x,hx⟩ : ∃ t,0<f t := by
    by_contra! h
    have H:f=0:=funext (fun z=>le_antisymm (h z) (hn z))
    rw [H] at h1; simp at h1
  obtain ⟨y,hyx,hy⟩ : ∃ y:ℝ, y≠x ∧ 0<f y := by
    by_contra! H
    have H0 : f =ᵐ[(volume:Measure ℝ)] fun _=>0 := by
      have Hne : ∀ᵐ y ∂(volume:Measure ℝ), y≠x := by rw [ae_iff]; simp
      filter_upwards [Hne] with y hy
      exact le_antisymm (H y hy) (hn y)
    rw [integral_congr_ae H0,integral_zero] at h1
    norm_num at h1
  exact ⟨x,y,hyx.symm,hx,hy⟩

/-- Every nonnegative normalized log-concave density is pointwise bounded, even
if the chosen representative omits its support endpoints. -/
theorem lc_density_bounded {f:ℝ→ℝ} (hn:∀x,0≤f x) (hi:Integrable f) (h1:∫x,f x=1)
    (hLC:LogConcave f) : ∃ B:ℝ, 0<B ∧ ∀ x,f x≤B := by
  obtain ⟨x₀,x₁,hne,h₀,h₁⟩:=lc_two_positive hn h1
  let A:=min (f x₀) (f x₁)
  let δ:=dist x₀ x₁/4
  have hA:0<A:=lt_min h₀ h₁
  have hδ:0<δ:=div_pos (dist_pos.mpr hne) (by norm_num)
  let B:=max (f x₀) (max (f x₁) (1/(δ^2*A)))
  refine ⟨B,h₀.trans_le (le_max_left _ _),?_⟩
  intro x
  by_contra! hx
  obtain ⟨y,hy,hfar,hfy⟩ : ∃ y:ℝ, A≤f y ∧ 2*δ≤dist x y ∧ f y≤B := by
    by_cases h:2*δ≤dist x x₀
    · exact ⟨x₀,min_le_left _ _,h,le_max_left _ _⟩
    · refine ⟨x₁,min_le_right _ _,?_,(le_max_left _ _).trans (le_max_right _ _)⟩
      have H:=dist_triangle x₀ x x₁
      rw [dist_comm x₀ x] at H
      dsimp [δ] at h ⊢
      linarith
  have hy0:0<f y:=hA.trans_le hy
  have hxy:f y≤f x:=hfy.trans hx.le
  have hx0:0<f x:=hy0.trans_le hxy
  let z:ℝ:=(x+y)/2
  let C:=Real.sqrt (f x*f y)
  have hC:0≤C:=Real.sqrt_nonneg _
  have hCsq:C^2=f x*f y:=Real.sq_sqrt (mul_nonneg hx0.le hy0.le)
  have hcfx:C≤f x:=by apply (sq_le_sq₀ hC hx0.le).mp; rw [hCsq]; nlinarith [mul_le_mul_of_nonneg_left hxy hx0.le]
  have hcz:C≤f z := by
    have H:=hLC x y (1/2:ℝ) (by norm_num) (by norm_num)
    rw [show (1:ℝ)-1/2=1/2 by norm_num,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow,←Real.sqrt_mul hx0.le] at H
    change C≤f ((1/2)*x+(1/2)*y) at H
    rw [show (1/2:ℝ)*x+(1/2:ℝ)*y=z by dsimp [z];ring] at H
    exact H
  let a:=min x z
  let b:=max x z
  have hab:a≤b:=min_le_max
  have hbound : ∀ t∈Icc a b,C≤f t := by
    intro t ht
    have H:=lc_quasiconcave hn hLC ht.1 ht.2
    apply le_trans _ H
    rcases le_total x z with hxz|hzx
    · simpa [a,b,min_eq_left hxz,max_eq_right hxz] using le_min hcfx hcz
    · simpa [a,b,min_eq_right hzx,max_eq_left hzx] using le_min hcz hcfx
  have H:=lc_interval_mass_bound hn hi h1 hab hbound
  have hlen:b-a≥δ := by
    have he:b-a=dist x y/2 := by
      dsimp [a,b,z]
      rw [max_sub_min_eq_abs, Real.dist_eq]
      have E:x-(x+y)/2=(x-y)/2:=by ring
      rw [abs_sub_comm ((x+y)/2) x,E,abs_div,abs_of_pos (by norm_num: (0:ℝ)<2)]
    rw [he]; linarith
  have hcδ : C*δ≤1 := (mul_le_mul_of_nonneg_left hlen hC).trans H
  have hsq : C^2*δ^2≤1 := by
    have K:=pow_le_pow_left₀ (mul_nonneg hC hδ.le) hcδ 2
    simpa [mul_pow] using K
  rw [hCsq] at hsq
  have hB : 1/(δ^2*A) < f x := ((le_max_right (f x₁) (1/(δ^2*A))).trans (le_max_right (f x₀) _)).trans_lt hx
  -- above hB uses inner maximum; rewrite explicitly
  have H' : 1<f x*(δ^2*A) := (div_lt_iff₀ (by positivity)).mp hB
  have hmono : f x*(δ^2*A)≤f x*f y*δ^2 := by
    have :=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (sq_nonneg δ)) hx0.le
    nlinarith only [this]
  exact (not_lt_of_ge hsq) (H'.trans_le hmono)

end ReverseRogozin
#print axioms ReverseRogozin.lc_density_bounded
