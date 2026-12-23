module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

set_option warningAsError true
@[expose] public section
open Real Set Function
namespace KahligMatkowskiComparison

/-- The quasi-arithmetic generator `log t - t` evaluated at the harmonic mean
is strictly below the average generator value, for distinct positive arguments
with sum at most one. -/
theorem phi_harmonic_lt_avg (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) (hs : x + y ≤ 1) :
    Real.log (2 * x * y / (x + y)) - 2 * x * y / (x + y) <
      ((Real.log x - x) + (Real.log y - y)) / 2 := by
  let h : ℝ := 2 * x * y / (x + y)
  let z : ℝ := 4 * x * y / (x + y) ^ 2
  change Real.log h - h < _
  have hspos : 0 < x + y := by positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hzlt : z < 1 := by
    dsimp [z]
    apply (div_lt_iff₀ (by positivity : 0 < (x + y) ^ 2)).2
    have hsquare : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith
  have hratio : z = h ^ 2 / (x * y) := by
    dsimp [h, z]
    field_simp
    ring
  have hlog : Real.log z = 2 * Real.log h - (Real.log x + Real.log y) := by
    rw [hratio, Real.log_div (pow_ne_zero _ hh.ne') (mul_ne_zero hx.ne' hy.ne'),
      Real.log_pow, Real.log_mul hx.ne' hy.ne']
    norm_num
  have hlinear : x + y - 2 * h = (x + y) * (1 - z) := by
    dsimp [h, z]
    field_simp
    ring
  have hlogbound : Real.log z < z - 1 := Real.log_lt_sub_one_of_pos hz hzlt.ne
  have hmult : (x + y) * (1 - z) ≤ 1 - z := by
    calc
      (x + y) * (1 - z) ≤ 1 * (1 - z) := mul_le_mul_of_nonneg_right hs (by linarith)
      _ = 1 - z := one_mul _
  linarith

/-- The precise interval in the Kahlig--Matkowski counterexample. -/
theorem phi_harmonic_lt_avg_on_I (x y : ℝ)
    (hx : x ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2))
    (hy : y ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2)) (hne : x ≠ y) :
    Real.log (2 * x * y / (x + y)) - 2 * x * y / (x + y) <
      ((Real.log x - x) + (Real.log y - y)) / 2 := by
  exact phi_harmonic_lt_avg x y (by linarith [hx.1]) (by linarith [hy.1]) hne
    (by linarith [hx.2, hy.2])

end KahligMatkowskiComparison


namespace HarmonicSymmetry

/-- The nontrivial open interval on which all the hypotheses in Kahlig–Matkowski
(2020), Theorem 1(ii), hold. -/
noncomputable def I : Set ℝ := Ioo (1/3) (1/2)
noncomputable def phi (x : ℝ) : ℝ := log x-x
noncomputable def f (x : ℝ) : ℝ := phi x/2+1
noncomputable def g (x : ℝ) : ℝ := x*exp (-x)
noncomputable def Af (x y : ℝ) : ℝ := f x+y-f y
noncomputable def Gg (x y : ℝ) : ℝ := g x/g y*y
noncomputable def rhs (x y : ℝ) : ℝ := g (Af x y)/Af x y*Gg x y
/-- The inverse of g is restricted to the interval in the original problem. -/
noncomputable def Hfg (x y : ℝ) : ℝ := invFunOn g I (rhs x y)
noncomputable def Ar (x y : ℝ) : ℝ := (x+y)/2
noncomputable def Ge (x y : ℝ) : ℝ := sqrt (x*y)
noncomputable def Ha (x y : ℝ) : ℝ := 2*x*y/(x+y)

lemma pos_of_mem {x : ℝ} (hx : x∈I) : 0<x := by
  have hh := hx.1
  linarith

lemma mono_of_deriv {h h' : ℝ→ℝ}
    (hd : ∀ x∈I, HasDerivAt h (h' x) x) (hp : ∀ x∈I, 0<h' x) :
    StrictMonoOn h I := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)

lemma anti_of_deriv {h h' : ℝ→ℝ}
    (hd : ∀ x∈I, HasDerivAt h (h' x) x) (hp : ∀ x∈I, h' x<0) :
    StrictAntiOn h I := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hp x (interior_subset hx)

theorem phi_deriv (x : ℝ) (hx : x∈I) : HasDerivAt phi (x⁻¹-1) x :=
  (Real.hasDerivAt_log (pos_of_mem hx).ne').sub (hasDerivAt_id x)

theorem f_deriv (x : ℝ) (hx : x∈I) : HasDerivAt f ((x⁻¹-1)/2) x :=
  ((phi_deriv x hx).div_const 2).add_const 1

lemma inv_bounds (x : ℝ) (hx : x∈I) : 2<x⁻¹ ∧ x⁻¹<3 := by
  have h0 := pos_of_mem hx
  have hlow : (1:ℝ)/3<x := hx.1
  have hhi : x<(1:ℝ)/2 := hx.2
  rw [←one_div]
  constructor
  · exact (lt_div_iff₀ h0).mpr (by linarith)
  · exact (div_lt_iff₀ h0).mpr (by linarith)

theorem phi_mono : StrictMonoOn phi I :=
  mono_of_deriv phi_deriv (fun x hx=>by linarith [(inv_bounds x hx).1])

theorem f_mono : StrictMonoOn f I :=
  mono_of_deriv f_deriv (fun x hx=>by linarith [(inv_bounds x hx).1])

theorem id_sub_f_mono : StrictMonoOn (fun x=>x-f x) I :=
  mono_of_deriv (fun x hx=>(hasDerivAt_id x).sub (f_deriv x hx))
    (fun x hx=>by linarith [(inv_bounds x hx).2])

theorem f_sub_half_mono : StrictMonoOn (fun x=>f x-x/2) I :=
  mono_of_deriv (fun x hx=>(f_deriv x hx).sub ((hasDerivAt_id x).div_const 2))
    (fun x hx=>by linarith [(inv_bounds x hx).1])

theorem f_positive {x : ℝ} (hx : x∈I) : 0<f x := by
  have h0 := pos_of_mem hx
  have h1 : log 3 < (3:ℝ)/2 := by
    have h2 := Real.log_lt_sub_one_of_pos (by norm_num : 0<(2:ℝ)) (by norm_num : (2:ℝ)≠1)
    have h3 := Real.log_lt_sub_one_of_pos (by norm_num : 0<(3:ℝ)/2) (by norm_num : (3:ℝ)/2≠1)
    rw [show (3:ℝ)=2*(3/2) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h2 : log ((1:ℝ)/3)<log x := Real.strictMonoOn_log (by norm_num : (1:ℝ)/3∈Ioi 0) h0 hx.1
  rw [one_div,Real.log_inv] at h2
  have hhi : x<(1:ℝ)/2 := hx.2
  unfold f phi
  linarith

theorem g_positive {x : ℝ} (hx : x∈I) : 0<g x :=
  mul_pos (pos_of_mem hx) (exp_pos _)

theorem g_eq_exp_phi {x : ℝ} (hx : x∈I) : g x=exp (phi x) := by
  rw [phi,sub_eq_add_neg,Real.exp_add]
  simp [g,Real.exp_log (pos_of_mem hx)]

theorem g_mono : StrictMonoOn g I := by
  intro x hx y hy hxy
  rw [g_eq_exp_phi hx,g_eq_exp_phi hy]
  exact Real.exp_lt_exp.mpr (phi_mono hx hy hxy)

theorem g_continuous : Continuous g := by
  unfold g
  fun_prop

theorem x_div_g {x : ℝ} (hx : x∈I) : x/g x=exp x := by
  unfold g
  rw [Real.exp_neg]
  field_simp [(pos_of_mem hx).ne',Real.exp_ne_zero]

theorem x_div_g_mono : StrictMonoOn (fun x=>x/g x) I := by
  intro x hx y hy hxy
  change x/g x<y/g y
  rw [x_div_g hx,x_div_g hy]
  exact Real.exp_lt_exp.mpr hxy

theorem x_div_g_sq {x : ℝ} (hx : x∈I) : x/g x^2=exp (2*x-log x) := by
  calc
    _ = exp (log x)/g x^2 := by rw [Real.exp_log (pos_of_mem hx)]
    _ = exp (log x-2*phi x) := by
      rw [g_eq_exp_phi hx,←Real.exp_nat_mul,←Real.exp_sub]
      norm_num
    _ = _ := by congr 1; unfold phi; ring

theorem x_div_g_sq_anti : StrictAntiOn (fun x=>x/g x^2) I := by
  have hanti : StrictAntiOn (fun x:ℝ => 2*x-log x) I :=
    anti_of_deriv (fun x hx => ((hasDerivAt_id x).const_mul 2).sub (Real.hasDerivAt_log (pos_of_mem hx).ne'))
      (fun x hx=>by linarith [(inv_bounds x hx).1])
  intro x hx y hy hxy
  change y/g y^2<x/g x^2
  rw [x_div_g_sq hx,x_div_g_sq hy]
  exact Real.exp_lt_exp.mpr (hanti hx hy hxy)

lemma Af_between_of_lt {x y : ℝ} (hx : x∈I) (hy : y∈I) (hxy : x<y) :
    x<Af x y ∧ Af x y<y := by
  have h1:=f_mono hx hy hxy
  have h2:=id_sub_f_mono hx hy hxy
  unfold Af
  constructor <;> linarith

lemma Af_mem {x y : ℝ} (hx : x∈I) (hy : y∈I) : Af x y∈I := by
  by_cases h : x<y
  · obtain ⟨hl,hr⟩:=Af_between_of_lt hx hy h
    exact ⟨hx.1.trans hl,hr.trans hy.2⟩
  · by_cases h' : y<x
    · obtain ⟨hl,hr⟩:=Af_between_of_lt hy hx h'
      have hsum : Af x y+Af y x=x+y := by unfold Af; ring
      exact ⟨by linarith [hy.1],by linarith [hx.2]⟩
    · have he : x=y := by linarith
      subst y
      simpa [Af] using hx

theorem Gg_eq {x y : ℝ} (hy : y∈I) : Gg x y=x*exp (y-x) := by
  unfold Gg g
  rw [show y-x=(-x)-(-y) by ring,Real.exp_sub]
  field_simp [(pos_of_mem hy).ne',Real.exp_ne_zero]

theorem rhs_identity {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    rhs x y = exp ((phi x+phi y)/2) := by
  have ha:=pos_of_mem (Af_mem hx hy)
  have hA : g (Af x y)/Af x y=exp (-Af x y) := by
    unfold g
    field_simp [ha.ne']
  rw [rhs,hA,Gg_eq hy]
  calc
    _ = exp (-Af x y)*exp (log x)*exp (y-x) := by
      rw [Real.exp_log (pos_of_mem hx)]
      ring
    _ = exp ((-Af x y+log x)+(y-x)) := by rw [Real.exp_add,Real.exp_add]
    _ = _ := by congr 1; unfold Af f phi; ring

theorem rhs_mem {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    ∃ z∈I, g z=rhs x y := by
  have hd : rhs x y ∈ Icc (min (g x) (g y)) (max (g x) (g y)) := by
    rw [rhs_identity hx hy,g_eq_exp_phi hx,g_eq_exp_phi hy]
    by_cases h : phi x≤phi y
    · rw [min_eq_left (Real.exp_le_exp.mpr h),max_eq_right (Real.exp_le_exp.mpr h)]
      exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
    · have hh : phi y≤phi x := by linarith
      rw [min_eq_right (Real.exp_le_exp.mpr hh),max_eq_left (Real.exp_le_exp.mpr hh)]
      exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
  have hI : Icc (min x y) (max x y) ⊆ I := by
    intro z hz
    exact ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1,lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩
  have hmin : g (min x y) = min (g x) (g y) := by
    rcases le_total x y with h|h
    · simp [min_eq_left h,min_eq_left (g_mono.monotoneOn hx hy h)]
    · simp [min_eq_right h,min_eq_right (g_mono.monotoneOn hy hx h)]
  have hmax : g (max x y) = max (g x) (g y) := by
    rcases le_total x y with h|h
    · simp [max_eq_right h,max_eq_right (g_mono.monotoneOn hx hy h)]
    · simp [max_eq_left h,max_eq_left (g_mono.monotoneOn hy hx h)]
  rw [← hmin,←hmax] at hd
  obtain ⟨z,hz,hgz⟩:=intermediate_value_Icc min_le_max g_continuous.continuousOn hd
  exact ⟨z,hI hz,hgz⟩

theorem Hfg_mem {x y : ℝ} (hx : x∈I) (hy : y∈I) : Hfg x y∈I :=
  invFunOn_mem (rhs_mem hx hy)

theorem Hfg_eq {x y : ℝ} (hx : x∈I) (hy : y∈I) : g (Hfg x y)=rhs x y :=
  invFunOn_eq (rhs_mem hx hy)

theorem Hfg_phi {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    phi (Hfg x y)=(phi x+phi y)/2 := by
  have h:=Hfg_eq hx hy
  rw [g_eq_exp_phi (Hfg_mem hx hy),rhs_identity hx hy] at h
  exact Real.exp_injective h

theorem Hfg_symm {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    Hfg x y=Hfg y x := by
  apply g_mono.injOn (Hfg_mem hx hy) (Hfg_mem hy hx)
  rw [Hfg_eq hx hy,Hfg_eq hy hx,rhs_identity hx hy,rhs_identity hy hx,add_comm]

theorem Hfg_diag {x : ℝ} (hx : x∈I) : Hfg x x=x := by
  apply phi_mono.injOn (Hfg_mem hx hx) hx
  rw [Hfg_phi hx hx]
  ring

theorem Hfg_strict_of_lt {x y : ℝ} (hx : x∈I) (hy : y∈I) (hxy : x<y) :
    x < Hfg x y ∧ Hfg x y<y := by
  have hlt := phi_mono hx hy hxy
  have hh := Hfg_mem hx hy
  have he := Hfg_phi hx hy
  constructor
  · by_contra! h
    have hh' := phi_mono.monotoneOn hh hx h
    linarith
  · by_contra! h
    have hh' := phi_mono.monotoneOn hy hh h
    linarith

theorem Hfg_strict_mean {x y : ℝ} (hx : x∈I) (hy : y∈I) :
    min x y ≤ Hfg x y ∧ Hfg x y ≤ max x y ∧
      (x≠y → min x y<Hfg x y ∧ Hfg x y<max x y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨hl,hr⟩:=Hfg_strict_of_lt hx hy h
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨hl.le,hr.le,fun _=>⟨hl,hr⟩⟩
  · subst y
    simp [Hfg_diag hx]
  · obtain ⟨hl,hr⟩:=Hfg_strict_of_lt hy hx h
    rw [←Hfg_symm hx hy] at hl hr
    rw [min_eq_right h.le,max_eq_left h.le]
    exact ⟨hl.le,hr.le,fun _=>⟨hl,hr⟩⟩

theorem Af_not_ar {x y : ℝ} (hx : x∈I) (hy : y∈I) (hne : x≠y) : Af x y≠Ar x y := by
  intro hh
  have h : f x-x/2=f y-y/2 := by unfold Af Ar at hh; linarith
  exact hne (f_sub_half_mono.injOn hx hy h)

theorem eta_mono : StrictMonoOn (fun x:ℝ=>log x-2*x) I :=
  mono_of_deriv (fun x hx=>(Real.hasDerivAt_log (pos_of_mem hx).ne').sub ((hasDerivAt_id x).const_mul 2))
    (fun x hx=>by linarith [(inv_bounds x hx).1])

theorem Gg_not_ge {x y : ℝ} (hx : x∈I) (hy : y∈I) (hne : x≠y) : Gg x y≠Ge x y := by
  intro h
  have hs : (Gg x y)^2=x*y := by
    rw [h,Ge,Real.sq_sqrt (mul_pos (pos_of_mem hx) (pos_of_mem hy)).le]
  have hl := congrArg log hs
  rw [Gg_eq hy,Real.log_pow,Real.log_mul (pos_of_mem hx).ne' (Real.exp_ne_zero _),
    Real.log_exp,Real.log_mul (pos_of_mem hx).ne' (pos_of_mem hy).ne'] at hl
  have he : log x-2*x=log y-2*y := by norm_num at hl; linarith
  exact hne (eta_mono.injOn hx hy he)

theorem Ha_mem {x y : ℝ} (hx : x∈I) (hy : y∈I) : Ha x y∈I := by
  have h0 := add_pos (pos_of_mem hx) (pos_of_mem hy)
  refine ⟨?_,?_⟩
  · apply (lt_div_iff₀ h0).mpr
    have h1 : (1:ℝ)/3<x := hx.1
    have h2 : (1:ℝ)/3<y := hy.1
    nlinarith [mul_pos (pos_of_mem hx) (by linarith : 0<y-1/3),
      mul_pos (pos_of_mem hy) (by linarith : 0<x-1/3)]
  · apply (div_lt_iff₀ h0).mpr
    have h1 : x<(1:ℝ)/2 := hx.2
    have h2 : y<(1:ℝ)/2 := hy.2
    nlinarith [mul_pos (pos_of_mem hx) (by linarith : 0<1/2-y),
      mul_pos (pos_of_mem hy) (by linarith : 0<1/2-x)]

theorem Hfg_gt_harmonic {x y : ℝ} (hx : x∈I) (hy : y∈I) (hne : x≠y) : Ha x y<Hfg x y := by
  have h := KahligMatkowskiComparison.phi_harmonic_lt_avg_on_I x y hx hy hne
  change phi (Ha x y)<(phi x+phi y)/2 at h
  rw [←Hfg_phi hx hy] at h
  by_contra! hle
  exact (not_le_of_gt h) (phi_mono.monotoneOn (Hfg_mem hx hy) (Ha_mem hx hy) hle)

theorem exact_witness : (3:ℝ)/8∈I ∧ (5:ℝ)/12∈I ∧ Af (3/8) (5/12) ≠ Ar (3/8) (5/12) := by
  refine ⟨by norm_num [I],by norm_num [I],Af_not_ar (by norm_num [I]) (by norm_num [I]) (by norm_num)⟩

/-- Verified counterexample to Problem 1 of Kahlig–Matkowski (2020).
All original monotonicity hypotheses, including the additional condition
of Theorem 1(ii), hold on the nontrivial interval I. The generalized mean
is symmetric, and none of the three classical equalities holds off diagonal. -/
theorem problem_one_counterexample :
    StrictMonoOn f I ∧ StrictMonoOn (fun x=>x-f x) I ∧ StrictMonoOn g I ∧
    StrictMonoOn (fun x=>x/g x) I ∧ StrictAntiOn (fun x=>x/g x^2) I ∧
    (∀ x∈I, 0<f x ∧ 0<g x) ∧
    (∀ x∈I, ∀ y∈I, Hfg x y∈I ∧ g (Hfg x y)=rhs x y ∧
      Hfg x y=Hfg y x ∧ min x y≤Hfg x y ∧ Hfg x y≤max x y ∧
      (x≠y → min x y<Hfg x y ∧ Hfg x y<max x y ∧
        Af x y≠Ar x y ∧ Gg x y≠Ge x y ∧ Ha x y<Hfg x y)) := by
  refine ⟨f_mono,id_sub_f_mono,g_mono,x_div_g_mono,x_div_g_sq_anti,
    fun x hx=>⟨f_positive hx,g_positive hx⟩,?_⟩
  intro x hx y hy
  obtain ⟨hl,hr,hs⟩:=Hfg_strict_mean hx hy
  refine ⟨Hfg_mem hx hy,Hfg_eq hx hy,Hfg_symm hx hy,hl,hr,?_⟩
  intro hne
  exact ⟨(hs hne).1,(hs hne).2,Af_not_ar hx hy hne,Gg_not_ge hx hy hne,Hfg_gt_harmonic hx hy hne⟩


end HarmonicSymmetry
