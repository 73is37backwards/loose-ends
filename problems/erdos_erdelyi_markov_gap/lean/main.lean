module
public import problems.erdos_erdelyi_markov_gap.lean.Coefficients
public import problems.erdos_erdelyi_markov_gap.lean.RootDefect
public import problems.erdos_erdelyi_markov_gap.lean.Geometry
public import problems.erdos_erdelyi_markov_gap.lean.Blaschke
public import problems.erdos_erdelyi_markov_gap.lean.Tail
public import problems.erdos_erdelyi_markov_gap.lean.Homogeneous

@[expose] public section
namespace MarkovGap
open Polynomial Finset Filter Topology
open scoped BigOperators
noncomputable section

/-- The factorization defect near either imaginary point propagates to a
uniform gap in Markov's inequality at every point of the real interval. -/
theorem one_sign_gap (hM:ClassicalMarkov) {r:ℝ} (hr:0<r) (hr1:r<1)
    {z0:ℂ}(hz0:z0=((r*r/4:ℝ):ℂ)*Complex.I ∨ z0=-(((r*r/4:ℝ):ℂ)*Complex.I)) :
    ∃ c:ℝ,0<c∧c<1∧∀ᶠ n:ℕ in atTop,
      ∀ p:ℂ[X], p.natDegree≤n → Bounded p →
        (∀ z:ℂ,‖p.eval z‖≤Real.exp ((n:ℝ)*(r*r/4/8+2*‖z-z0‖/r))) →
        ∀ x:ℝ,x∈Set.Icc (-1) 1→‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2 := by
  let y:ℝ := r*r/4
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y<1 := by dsimp [y]; nlinarith
  have hz0' : z0=(y:ℂ)*Complex.I ∨ z0=-(y:ℂ)*Complex.I := by
    simpa [y,neg_mul] using hz0
  obtain ⟨w0,d,hd,hd1,hcircle⟩ := center_circle hy hy1 hr hz0'
  obtain ⟨a,q,lam,ha0,ha1,hq0,hq1,hlam,hdamp⟩ :=
    blaschke_damping (by linarith : ‖w0‖<1) hd hd1 (show 0<y/8 by positivity)
  obtain ⟨c,hc0,hc1,hC⟩ := eventual_markov_gap_from_coefficients hM cheb_bounded ha0 ha1 hq0 hq1 hlam
  refine ⟨c,hc0,hc1,?_⟩
  filter_upwards [hC] with n hn
  intro p hdeg hb hp x hx
  have hinner : ∀w:ℂ,‖w-w0‖=d→‖(liftPoly n p).eval w‖≤Real.exp (-(y/8*(n:ℝ))) := by
    intro w hw
    obtain ⟨hw0,hwn,hwJ⟩ := hcircle w hw
    have hbnd : y/8+2*‖joukowski w-z0‖/r≤y/8+y/16 := by
      have hh := (div_le_div_iff_of_pos_right hr).mpr (mul_le_mul_of_nonneg_left hwJ (by norm_num : (0:ℝ)≤2))
      have he : 2*(r*y/32)/r=y/16 := by field_simp [ne_of_gt hr]; ring
      linarith
    calc
      ‖(liftPoly n p).eval w‖ = ‖w‖^n*‖p.eval (joukowski w)‖ := lift_norm_eval hdeg hw0
      _ ≤ (Real.exp (-3*y/8))^n*Real.exp ((n:ℝ)*(y/8+y/16)) := by
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwn n) _ (norm_nonneg _) (by positivity)
        exact (hp _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg _)))
      _ ≤ _ := by
        rw [←Real.exp_nat_mul,←Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hy.le (Nat.cast_nonneg n : (0:ℝ)≤n)])
  have houter := hdamp (liftPoly n p) n (lift_unit_bound hdeg hb) hinner
  obtain ⟨coeff,ha⟩ := exists_cheb_expansion n p hdeg
  exact hn p coeff hb ha (fun j hj hjn=>cheb_coeff_bound hdeg ha ha0 (by positivity) houter (by omega) hjn) x hx

/-- Erdős's strict asymptotic Markov gap for polynomials having no zero in
an open disc of any fixed radius 0<r<1; complex coefficients are allowed. -/
theorem normalized_gap (hM:ClassicalMarkov) {r:ℝ}(hr:0<r)(hr1:r<1) :
    ∃ c:ℝ,0<c∧c<1∧∀ᶠ n:ℕ in atTop,
      ∀p:ℂ[X], p.natDegree≤n→Bounded p→ZeroFree p r→
        ∀x:ℝ,x∈Set.Icc (-1) 1→‖p.derivative.eval (x:ℂ)‖≤c*(n:ℝ)^2 := by
  obtain ⟨cp,hcp0,hcp1,hp⟩ := one_sign_gap hM hr hr1 (Or.inl rfl)
  obtain ⟨cm,hcm0,hcm1,hm⟩ := one_sign_gap hM hr hr1 (Or.inr rfl)
  let c := max cp cm
  refine ⟨c,hcp0.trans_le (le_max_left _ _),max_lt hcp1 hcm1,?_⟩
  filter_upwards [hp,hm] with n hnp hnm
  intro p hdeg hb hf x hx
  obtain ⟨z0,hz0,h⟩ := root_neighborhood_defect p n hr hr1 hdeg hb hf
  rcases hz0 with he|he
  · rw [he] at h
    exact (hnp p hdeg hb h x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [he] at h
    exact (hnm p hdeg hb h x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Literal supremum norm conclusion, uniformly in all degrees up to n. -/
theorem erdos_markov_gap (hM:ClassicalMarkov) {r:ℝ}(hr:0<r)(hr1:r<1) :
    ∃ c:ℝ,0<c∧c<1∧∀ᶠ n:ℕ in atTop,
      ∀ p:ℂ[X], p.natDegree≤n→ZeroFree p r→
        intervalNorm p.derivative≤c*(n:ℝ)^2*intervalNorm p := by
  obtain ⟨c,hc0,hc1,hg⟩ := normalized_gap hM hr hr1
  refine ⟨c,hc0,hc1,?_⟩
  filter_upwards [hg] with n hn
  exact fun p hd hf=>homogeneous_norm_gap_of_normalized hr hn p hd hf

end
end MarkovGap
