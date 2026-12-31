module
public import problems.ornstein_uhlenbeck_torsion.lean.PlanarPolynomialBarrier

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set Metric

/-- Literal positive classical planar OU torsion with zero Dirichlet boundary data. -/
structure PlanarPositiveTorsion (Ω : Set PlanarPoint) (u : PlanarPoint → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 u Ω
  continuous : ContinuousOn u (closure Ω)
  equation : ∀ p ∈ Ω, planarOU u p = 1
  positive : ∀ p ∈ Ω, 0 < u p
  zero_boundary : ∀ p ∈ frontier Ω, u p = 0

/-- The classical bounded convex domain Dirichlet existence, regularity, positivity
and elliptic comparison theorems (GT83, §§3, 6), as used in the original problem. -/
structure PlanarClassicalInputs : Prop where
  exists_torsion : ∀ Ω : Set PlanarPoint, IsOpen Ω → Convex ℝ Ω →
    Bornology.IsBounded Ω → Ω.Nonempty → ∃ u, PlanarPositiveTorsion Ω u
  comparison : ∀ (Ω : Set PlanarPoint), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
    ∀ f g : PlanarPoint → ℝ, ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 g Ω →
    ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
    (∀ p ∈ Ω, planarOU f p ≤ planarOU g p) →
    (∀ p ∈ frontier Ω, f p ≤ g p) → ∀ p ∈ Ω, f p ≤ g p

private theorem planar_boundary (u : PlanarPoint → ℝ)
    (hu : PlanarPositiveTorsion planarDomain u) {p : PlanarPoint} (hp : p ∈ frontier planarDomain) :
    planarW p-planarError p ≤ u p ∧ u p ≤ planarW p+planarError p := by
  rw [hu.zero_boundary p hp]
  have hc := planarClosure_subset (frontier_subset_closure hp)
  have hw := planarW_closed hc
  have he := planarError_nonneg hc
  rcases planar_frontier hp with h|h|h|h
  · have := planarError_cap hc (Or.inl h)
    constructor <;> linarith
  · have := planarError_cap hc (Or.inr h)
    constructor <;> linarith
  · rw [planarW_slant (Or.inl h)]
    constructor <;> linarith
  · rw [planarW_slant (Or.inr h)]
    constructor <;> linarith

theorem planar_comparison_error (H : PlanarClassicalInputs) (u : PlanarPoint → ℝ)
    (hu : PlanarPositiveTorsion planarDomain u) {p : PlanarPoint} (hp : p ∈ planarDomain) :
    |u p-planarW p| ≤ planarError p := by
  have hl := H.comparison planarDomain planarDomain_open planarDomain_convex planarDomain_bounded
    (fun p => planarW p-planarError p) u
    (planarW_smooth.sub planarError_smooth).contDiffOn hu.smooth
    (planarW_smooth.sub planarError_smooth).continuous.continuousOn hu.continuous
    (by
      intro q hq
      rw [planarOU_sub planarW_smooth planarError_smooth,hu.equation q hq]
      have hc := planarClosure_subset (subset_closure hq)
      have hr := (abs_le.mp (planarW_residual hc)).2
      have he := planarError_OU_lower hc
      linarith)
    (fun q hq => (planar_boundary u hu hq).1) p hp
  have hh := H.comparison planarDomain planarDomain_open planarDomain_convex planarDomain_bounded
    u (fun p => planarW p+planarError p) hu.smooth
    (planarW_smooth.add planarError_smooth).contDiffOn hu.continuous
    (planarW_smooth.add planarError_smooth).continuous.continuousOn
    (by
      intro q hq
      rw [planarOU_add planarW_smooth planarError_smooth,hu.equation q hq]
      have hc := planarClosure_subset (subset_closure hq)
      have hr := (abs_le.mp (planarW_residual hc)).1
      have he := planarError_OU_lower hc
      linarith)
    (fun q hq => (planar_boundary u hu hq).2) p hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem planar_exp_tail :
    10*planarH^2*Real.exp (-(3/(8*planarH))) ≤ planarH^6 := by
  let z : ℝ := 3/(8*planarH)
  have hz : 0 ≤ z := by dsimp [z]; positivity [planarH_pos]
  have he := Real.sum_le_exp_of_nonneg hz 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hb : z^5/120 ≤ Real.exp z := by
    nlinarith [pow_nonneg hz 2,pow_nonneg hz 3,pow_nonneg hz 4]
  have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg planarH_pos.le 6)
  have hc : 10*planarH^2 ≤ planarH^6*(z^5/120) := by norm_num [z,planarH]
  change 10*planarH^2*Real.exp (-z) ≤ planarH^6
  rw [Real.exp_neg]
  have hp := Real.exp_pos z
  exact (mul_inv_le_iff₀ hp).mpr (hc.trans hm)

theorem planarError_inner {p : PlanarPoint} (hp : p ∈ planarClosed)
    (hx : |p.1| ≤ 1) : planarError p ≤ 421*planarH^6 := by
  have hsq : p.1^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at h
    simpa only [one_pow] using h
  have hphi := planarPhi_bounds hp
  have hex : planarExp p ≤ Real.exp (-(3/(8*planarH))) := by
    unfold planarExp
    apply Real.exp_le_exp.mpr
    rw [← neg_div]
    apply (div_le_div_iff_of_pos_right (show 0<8*planarH by positivity [planarH_pos])).mpr
    linarith
  have hcap : 5*planarH^2*planarCap p ≤ 10*planarH^2*Real.exp (-(3/(8*planarH))) := by
    unfold planarCap
    calc
      _ ≤ 5*planarH^2*(Real.exp (-(3/(8*planarH)))*2) := by
        gcongr <;> linarith [hphi.1,hphi.2]
      _ = _ := by ring
  have hcap' := hcap.trans planar_exp_tail
  have hbase := mul_le_mul_of_nonneg_left hphi.2
    (show 0 ≤ 210*planarH^6 by positivity)
  unfold planarError
  linarith

theorem planarW_sqrt_test {s : ℝ} (hs : |s| ≤ 1) :
    Real.sqrt (planarW (planarTest s)) =
      planarH*Real.sqrt (3/8)*planarRay planarH s := by
  have hw : 0 ≤ 1+planarH*s := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 planarH_pos.le
    linarith [planarH_small]
  have hp := planarP_bounds planarH_pos.le planarH_small (hs.trans (by norm_num))
    (show |-(1+planarH*s)/2| ≤ 2 by
      obtain ⟨_,ht,_⟩ := planarClosed_bounds (planarClosure_subset (subset_closure (planarTest_mem hs)))
      simpa using ht.trans (by norm_num))
  have hr : 0 ≤ planarRay planarH s := by
    unfold planarRay
    exact mul_nonneg hw (by linarith [hp.1])
  have he : planarW (planarTest s) =
      (planarH*Real.sqrt (3/8)*planarRay planarH s)^2 := by
    have hsqrt := Real.sq_sqrt (show (0:ℝ)≤3/8 by norm_num)
    unfold planarW planarU planarD planarRay
    rw [planarTest_fst,planarTest_T]
    calc
      _ = planarH^2*(3/8)*(1+planarH*s)^2*planarP planarH s (-(1+planarH*s)/2)^2 := by ring
      _ = _ := by rw [mul_pow,mul_pow,mul_pow,hsqrt]; ring
  rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity [planarH_pos])]

theorem planarW_sqrt_lower {s : ℝ} (hs : |s| ≤ 1) :
    planarH/4 ≤ Real.sqrt (planarW (planarTest s)) := by
  rw [planarW_sqrt_test hs]
  have hw : 7/8 ≤ 1+planarH*s := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 planarH_pos.le
    linarith [planarH_small]
  have hp := planarP_bounds planarH_pos.le planarH_small (hs.trans (by norm_num))
    (show |-(1+planarH*s)/2| ≤ 2 by
      obtain ⟨_,ht,_⟩ := planarClosed_bounds (planarClosure_subset (subset_closure (planarTest_mem hs)))
      simpa using ht.trans (by norm_num))
  have hsqrt : (1/2:ℝ) ≤ Real.sqrt (3/8) := by
    have h := Real.sq_sqrt (show (0:ℝ)≤3/8 by norm_num)
    nlinarith [Real.sqrt_nonneg (3/8)]
  unfold planarRay
  calc
    _ ≤ planarH*(1/2)*((7/8)*(3/4)) := by linarith [planarH_pos]
    _ ≤ _ := by
      gcongr <;> first | positivity [planarH_pos] | linarith [hp.1,planarH_pos]

theorem planarW_sqrt_gap :
    planarH^4/24 ≤ Real.sqrt (planarW (planarTest (-1)))+
      Real.sqrt (planarW (planarTest 1))-2*Real.sqrt (planarW (planarTest 0)) := by
  rw [planarW_sqrt_test (by norm_num : |(-1:ℝ)|≤1),
    planarW_sqrt_test (by norm_num : |(1:ℝ)|≤1),
    planarW_sqrt_test (by norm_num : |(0:ℝ)|≤1)]
  have hsqrt : (1/2:ℝ) ≤ Real.sqrt (3/8) := by
    have h := Real.sq_sqrt (show (0:ℝ)≤3/8 by norm_num)
    nlinarith [Real.sqrt_nonneg (3/8)]
  have hg := planarRay_gap_lower planarH_pos.le planarH_small
  calc
    _ = planarH*(1/2)*(planarH^3/12) := by ring
    _ ≤ planarH*Real.sqrt (3/8)*(planarRay planarH (-1)+planarRay planarH 1-
      2*planarRay planarH 0) := by gcongr <;> positivity [planarH_pos]
    _ = _ := by ring

theorem planar_sqrt_error (H : PlanarClassicalInputs) (u : PlanarPoint → ℝ)
    (hu : PlanarPositiveTorsion planarDomain u) {s : ℝ} (hs : |s| ≤ 1) :
    |Real.sqrt (u (planarTest s))-Real.sqrt (planarW (planarTest s))| ≤ 1684*planarH^5 := by
  have hp := planarTest_mem hs
  have hc := planarClosure_subset (subset_closure hp)
  have he := (planar_comparison_error H u hu hp).trans
    (planarError_inner hc (by simpa using hs))
  have hw := planarW_sqrt_lower hs
  have hu0 := (hu.positive _ hp).le
  have hw0 := (planarW_closed hc).1
  have hden : planarH/4 ≤ Real.sqrt (u (planarTest s))+Real.sqrt (planarW (planarTest s)) := by
    linarith [Real.sqrt_nonneg (u (planarTest s))]
  have hden0 : 0 ≤ Real.sqrt (u (planarTest s))+Real.sqrt (planarW (planarTest s)) := by positivity
  have hid : (Real.sqrt (u (planarTest s))-Real.sqrt (planarW (planarTest s)))*
      (Real.sqrt (u (planarTest s))+Real.sqrt (planarW (planarTest s))) =
      u (planarTest s)-planarW (planarTest s) := by
    calc
      _ = Real.sqrt (u (planarTest s))^2-Real.sqrt (planarW (planarTest s))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hu0,Real.sq_sqrt hw0]
  have hmul := mul_le_mul_of_nonneg_left hden
    (abs_nonneg (Real.sqrt (u (planarTest s))-Real.sqrt (planarW (planarTest s))))
  have hprod : |Real.sqrt (u (planarTest s))-Real.sqrt (planarW (planarTest s))| *
      (Real.sqrt (u (planarTest s))+Real.sqrt (planarW (planarTest s))) ≤ 421*planarH^6 := by
    rw [← abs_of_nonneg hden0,← abs_mul,hid]
    exact he
  have hh := hmul.trans hprod
  have hh' : |Real.sqrt (u (planarTest s))-Real.sqrt (planarW (planarTest s))| *(planarH/4) ≤
      (1684*planarH^5)*(planarH/4) := by
    convert hh using 1
    ring
  exact le_of_mul_le_mul_right hh' (by positivity [planarH_pos])

/-- The three explicit collinear points strictly violate midpoint concavity for
the square root of every positive torsion on the specified trapezoid. -/
theorem planar_sqrt_midpoint_gap (H : PlanarClassicalInputs) (u : PlanarPoint → ℝ)
    (hu : PlanarPositiveTorsion planarDomain u) :
    2*Real.sqrt (u (planarTest 0)) <
      Real.sqrt (u (planarTest (-1)))+Real.sqrt (u (planarTest 1)) := by
  have hleft := abs_le.mp (planar_sqrt_error H u hu (by norm_num : |(-1:ℝ)|≤1))
  have hright := abs_le.mp (planar_sqrt_error H u hu (by norm_num : |(1:ℝ)|≤1))
  have hcenter := abs_le.mp (planar_sqrt_error H u hu (by norm_num : |(0:ℝ)|≤1))
  have hgap := planarW_sqrt_gap
  have hstrict : 6736*planarH^5 < planarH^4/24 := by norm_num [planarH]
  linarith [hleft.1,hright.1,hcenter.2]

theorem planar_sqrt_not_concave (H : PlanarClassicalInputs) (u : PlanarPoint → ℝ)
    (hu : PlanarPositiveTorsion planarDomain u) :
    ¬ ConcaveOn ℝ planarDomain (fun p => Real.sqrt (u p)) := by
  intro hc
  have hmid := hc.2 (planarTest_mem (by norm_num : |(-1:ℝ)|≤1))
    (planarTest_mem (by norm_num : |(1:ℝ)|≤1))
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num)
  rw [planarTest_midpoint] at hmid
  simp only [smul_eq_mul] at hmid
  linarith [planar_sqrt_midpoint_gap H u hu]

/-- An explicit bounded convex planar trapezoid has nonconcave square-root OU torsion. -/
theorem planar_sqrt_counterexample (H : PlanarClassicalInputs) :
    ∃ (Ω : Set PlanarPoint) (u : PlanarPoint → ℝ), IsOpen Ω ∧ Convex ℝ Ω ∧
      Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ PlanarPositiveTorsion Ω u ∧
      ¬ ConcaveOn ℝ Ω (fun p => Real.sqrt (u p)) := by
  obtain ⟨u,hu⟩ := H.exists_torsion planarDomain planarDomain_open planarDomain_convex
    planarDomain_bounded planarDomain_nonempty
  exact ⟨planarDomain,u,planarDomain_open,planarDomain_convex,planarDomain_bounded,
    planarDomain_nonempty,hu,planar_sqrt_not_concave H u hu⟩

end OrnsteinUhlenbeckTorsion
