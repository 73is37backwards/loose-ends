module

public import problems.fu_li_reverse_rogozin.lean.MassExponential

@[expose] public section


noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace ReverseRogozin

structure ModeDensity where
  f : ℝ → ℝ
  integrable : Integrable f
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  normalized : ∫ x, f x = 1
  lc : LogConcave f
  m : ℝ
  mode : ∀ x, f x ≤ f m

namespace ModeDensity
variable (d : ModeDensity)

def F (x : ℝ) : ℝ := leftMass d.f x
def M : ℝ := d.f d.m
def p : ℝ := d.F d.m
def q : ℝ := 1-d.p

theorem M_pos : 0 < d.M := by
  by_contra! h
  have he : d.f = 0 := by
    funext x
    have H := d.mode x
    change d.f x ≤ d.M at H
    exact le_antisymm (H.trans h) (d.nonneg x)
  have := d.normalized
  rw [he] at this
  simp at this

theorem prob : IsProbabilityMeasure (densityMeasure d.f) := density_probability d.integrable d.nonneg d.normalized

theorem F_cdf (x : ℝ) : d.F x = cdf (densityMeasure d.f) x := (cdf_density d.integrable d.nonneg d.normalized x).symm

theorem F_cont : Continuous d.F := leftMass_continuous d.integrable d.nonneg d.M_pos.le d.mode

theorem F_mono : Monotone d.F := leftMass_mono d.integrable d.nonneg

theorem F_nonneg (x : ℝ) : 0 ≤ d.F x := leftMass_nonneg d.nonneg x

theorem F_le_one (x : ℝ) : d.F x ≤ 1 := by rw [d.F_cdf]; exact cdf_le_one _ _

theorem p_nonneg : 0 ≤ d.p := d.F_nonneg d.m

theorem p_le_one : d.p ≤ 1 := d.F_le_one d.m

theorem q_nonneg : 0 ≤ d.q := sub_nonneg.mpr d.p_le_one

theorem p_add_q : d.p + d.q = 1 := by unfold q; ring

theorem right_mass (x : ℝ) : rightMass d.f x = 1-d.F x := by
  change rightMass d.f x = 1-leftMass d.f x
  linarith [left_add_right_mass d.integrable x, d.normalized]

theorem F_growth_left {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ d.m) (hp : 0 < d.p) :
    d.F x * Real.exp (d.M/d.p*(y-x)) ≤ d.F y :=
  leftMass_growth d.integrable d.nonneg d.lc hxy hy hp

theorem F_growth_right {x y : ℝ} (hxy : x ≤ y) (hx : d.m ≤ x) (hq : 0 < d.q) :
    (1-d.F y)*Real.exp (d.M/d.q*(y-x)) ≤ 1-d.F x := by
  have H := rightMass_growth d.integrable d.nonneg d.lc hxy hx (show 0<rightMass d.f d.m by rw [d.right_mass]; exact hq)
  rwa [d.right_mass, d.right_mass, d.right_mass] at H

theorem F_lt_of_left {x y : ℝ} (hxy : x < y) (hy : y ≤ d.m) (h : 0 < d.F x) : d.F x < d.F y := by
  have hp := h.trans_le (d.F_mono (hxy.le.trans hy))
  have H := d.F_growth_left hxy.le hy hp
  have he : 1 < Real.exp (d.M/d.p*(y-x)) := Real.one_lt_exp_iff.2 (mul_pos (div_pos d.M_pos hp) (sub_pos.mpr hxy))
  nlinarith [mul_lt_mul_of_pos_left he h]

theorem F_lt_of_right {x y : ℝ} (hxy : x < y) (hx : d.m ≤ x) (h : d.F y < 1) : d.F x < d.F y := by
  have hq : 0 < d.q := by unfold q p; linarith [d.F_mono (hx.trans hxy.le)]
  have H := d.F_growth_right hxy.le hx hq
  have he : 1 < Real.exp (d.M/d.q*(y-x)) := Real.one_lt_exp_iff.2 (mul_pos (div_pos d.M_pos hq) (sub_pos.mpr hxy))
  nlinarith [mul_lt_mul_of_pos_left he (sub_pos.mpr h)]

theorem F_strict_interior {x y : ℝ} (hxy : x < y) (hx : 0 < d.F x) (hy : d.F y < 1) : d.F x < d.F y := by
  by_cases h : y ≤ d.m
  · exact d.F_lt_of_left hxy h hx
  by_cases h' : d.m ≤ x
  · exact d.F_lt_of_right hxy h' hy
  exact (d.F_lt_of_left (lt_of_not_ge h') le_rfl hx).trans_le (d.F_mono (le_of_not_ge h))

theorem F_eq_unique {x y : ℝ} (he : d.F x=d.F y) (hx : 0 < d.F x) (hy : d.F x<1) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((d.F_strict_interior h hx (he ▸ hy)).ne he)
  · exact h
  · exact False.elim ((d.F_strict_interior h (he ▸ hx) hy).ne he.symm)

theorem F_surjective_interior {u : ℝ} (hu : 0<u∧u<1) : ∃ x, d.F x=u := by
  have h0 : Tendsto d.F atBot (𝓝 0) := (tendsto_cdf_atBot (densityMeasure d.f)).congr (fun x => (d.F_cdf x).symm)
  have h1 : Tendsto d.F atTop (𝓝 1) := (tendsto_cdf_atTop (densityMeasure d.f)).congr (fun x => (d.F_cdf x).symm)
  obtain ⟨x,hx⟩ := (h0.eventually_lt_const hu.1).exists
  obtain ⟨y,hy⟩ := (h1.eventually_const_lt hu.2).exists
  have hxy : x ≤ y := by by_contra! hn; linarith [d.F_mono hn.le]
  have hIV := intermediate_value_Icc hxy d.F_cont.continuousOn (show u∈Icc (d.F x) (d.F y) from ⟨hx.le,hy.le⟩)
  obtain ⟨t,_,ht⟩ := hIV
  exact ⟨t,ht⟩

/-- Inverse CDF on the nontrivial probability interval. The mode value at the
    two endpoint probabilities is only used on inactive source half-lines. -/
def quantile (u : ℝ) : ℝ := if h : 0<u∧u<1 then Classical.choose (d.F_surjective_interior h) else d.m

theorem quantile_spec {u : ℝ} (hu : 0<u∧u<1) : d.F (d.quantile u)=u := by
  rw [quantile, dite_eq_left hu]
  exact Classical.choose_spec (d.F_surjective_interior hu)

theorem quantile_p : d.quantile d.p=d.m := by
  by_cases hp : 0<d.p∧d.p<1
  · have H := d.quantile_spec hp
    exact d.F_eq_unique (y:=d.m) H (H.symm ▸ hp.1) (H.symm ▸ hp.2)
  · simp [quantile,hp]

/-- CDF of the asymmetric Laplace of peak M and mode-zero left mass p. -/
def G (x : ℝ) : ℝ := if x≤0 then d.p*Real.exp (d.M*x/d.p)
  else 1-d.q*Real.exp (-d.M*x/d.q)

theorem G_left {x : ℝ} (hx : x≤0) : d.G x=d.p*Real.exp (d.M*x/d.p) := by simp [G,hx]

theorem G_right {x : ℝ} (hx : 0≤x) : d.G x=1-d.q*Real.exp (-d.M*x/d.q) := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [G,q]
  · simp [G,not_le.mpr h]

@[simp] theorem G_zero : d.G 0=d.p := by simp [G]

theorem G_range (x : ℝ) : 0≤d.G x ∧ d.G x≤1 := by
  rcases le_total x 0 with hx|hx
  · rw [d.G_left hx]
    have he : Real.exp (d.M*x/d.p)≤1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos d.M_pos.le hx) d.p_nonneg
    exact ⟨mul_nonneg d.p_nonneg (Real.exp_pos _).le, (mul_le_of_le_one_right d.p_nonneg he).trans d.p_le_one⟩
  · rw [d.G_right hx]
    have he : Real.exp (-d.M*x/d.q)≤1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.M_pos.le) hx) d.q_nonneg
    have H := mul_le_of_le_one_right d.q_nonneg he
    have K := mul_nonneg d.q_nonneg (Real.exp_pos (-d.M*x/d.q)).le
    exact ⟨by linarith [d.p_add_q,d.p_nonneg], by linarith⟩

theorem G_lt_left {x y : ℝ} (hxy : x<y) (hy:y≤0) (hp:0<d.p) : d.G x<d.G y := by
  rw [d.G_left (hxy.le.trans hy),d.G_left hy]
  apply mul_lt_mul_of_pos_left _ hp
  rw [Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy d.M_pos) hp

theorem G_lt_right {x y : ℝ} (hxy : x<y) (hx:0≤x) (hq:0<d.q) : d.G x<d.G y := by
  rw [d.G_right hx,d.G_right (hx.trans hxy.le)]
  have H : Real.exp (-d.M*y/d.q) < Real.exp (-d.M*x/d.q) := by
    rw [Real.exp_lt_exp]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos d.M_pos)) hq
  linarith [mul_lt_mul_of_pos_left H hq]

theorem G_eq_zero {x : ℝ} : d.G x=0 ↔ d.p=0∧x≤0 := by
  constructor
  · intro h
    by_cases hx : x≤0
    · rw [d.G_left hx] at h
      exact ⟨(mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne',hx⟩
    · have hq : 0<d.q := by
        by_contra! hq; have hq0 : d.q=0 := le_antisymm hq d.q_nonneg
        simp [d.G_right (le_of_not_ge hx),hq0] at h
      have H := d.G_lt_right (lt_of_not_ge hx) le_rfl hq
      simp only [G_zero] at H
      linarith [d.p_nonneg]
  · rintro ⟨h,hx⟩; rw [d.G_left hx,h,zero_mul]

theorem G_eq_one {x : ℝ} : d.G x=1 ↔ d.q=0∧0≤x := by
  constructor
  · intro h
    by_cases hx : 0≤x
    · rw [d.G_right hx] at h
      have H : d.q * Real.exp (-d.M*x/d.q)=0 := by linarith
      exact ⟨(mul_eq_zero.mp H).resolve_right (Real.exp_pos _).ne',hx⟩
    · have hp : 0<d.p := by
        by_contra! hp; have hp0 : d.p=0 := le_antisymm hp d.p_nonneg
        simp [d.G_left (le_of_not_ge hx),hp0] at h
      have H := d.G_lt_left (lt_of_not_ge hx) le_rfl hp
      simp only [G_zero] at H
      linarith [d.p_le_one]
  · rintro ⟨h,hx⟩; rw [d.G_right hx,h,zero_mul,sub_zero]

def T (x : ℝ) : ℝ := d.quantile (d.G x)

theorem F_T (x : ℝ) : d.F (d.T x)=d.G x := by
  by_cases h : 0<d.G x ∧ d.G x<1
  · exact d.quantile_spec h
  · have H := d.G_range x
    have he : d.G x=0 ∨ d.G x=1 := by
      rcases le_or_gt (d.G x) 0 with hn|hn
      · exact Or.inl (le_antisymm hn H.1)
      · exact Or.inr (le_antisymm H.2 (le_of_not_gt (fun hlt => h ⟨hn,hlt⟩)))
    rw [T,quantile,dite_eq_right h]
    rcases he with hz|ho
    · rw [hz]; exact (d.G_eq_zero.mp hz).1
    · rw [ho]; have := (d.G_eq_one.mp ho).1; unfold q at this; change d.p=1; linarith

@[simp] theorem T_zero : d.T 0=d.m := by simp [T,d.quantile_p]

theorem T_left {x : ℝ} (hx : x≤0) : d.T x≤d.m := by
  rcases hx.eq_or_lt with h|h
  · simp [h]
  by_cases hp : d.p=0
  · have hz := d.G_eq_zero.mpr ⟨hp,h.le⟩
    simp [T,quantile,hz]
  · have hp' := lt_of_le_of_ne d.p_nonneg (Ne.symm hp)
    have H := d.G_lt_left h le_rfl hp'
    rw [d.G_zero,← d.F_T] at H
    by_contra! hn
    have K := d.F_mono hn.le
    change d.p ≤ d.F (d.T x) at K
    linarith

theorem T_right {x : ℝ} (hx : 0≤x) : d.m≤d.T x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  by_cases hq : d.q=0
  · have ho := d.G_eq_one.mpr ⟨hq,h.le⟩
    simp [T,quantile,ho]
  · have hq' := lt_of_le_of_ne d.q_nonneg (Ne.symm hq)
    have H := d.G_lt_right h le_rfl hq'
    rw [d.G_zero,← d.F_T] at H
    by_contra! hn
    have K := d.F_mono hn.le
    change d.F (d.T x) ≤ d.p at K
    linarith

theorem T_contraction_left {x y : ℝ} (hxy : x≤y) (hy : y≤0) :
    0≤d.T y-d.T x ∧ d.T y-d.T x≤y-x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  by_cases hp : d.p=0
  · have hx := d.G_eq_zero.mpr ⟨hp,h.le.trans hy⟩
    have hy' := d.G_eq_zero.mpr ⟨hp,hy⟩
    simp [T,quantile,hx,hy',sub_nonneg.mpr h.le]
  have hp' := lt_of_le_of_ne d.p_nonneg (Ne.symm hp)
  have H := d.G_lt_left h hy hp'
  rw [← d.F_T x,← d.F_T y] at H
  have hT : d.T x≤d.T y := by by_contra! hT; linarith [d.F_mono hT.le]
  refine ⟨sub_nonneg.mpr hT,?_⟩
  have K := d.F_growth_left hT (d.T_left hy) hp'
  rw [d.F_T,d.F_T,d.G_left (h.le.trans hy),d.G_left hy,mul_assoc,← Real.exp_add] at K
  have K' := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hp').mp K)
  have K'' : d.M/d.p*(x+(d.T y-d.T x))≤d.M/d.p*y := by convert K' using 1 <;> ring
  linarith [(mul_le_mul_iff_right₀ (div_pos d.M_pos hp')).mp K'']

theorem T_contraction_right {x y : ℝ} (hxy : x≤y) (hx : 0≤x) :
    0≤d.T y-d.T x ∧ d.T y-d.T x≤y-x := by
  rcases hxy.eq_or_lt with h|h
  · simp [h]
  by_cases hq : d.q=0
  · have hx' := d.G_eq_one.mpr ⟨hq,hx⟩
    have hy := d.G_eq_one.mpr ⟨hq,hx.trans h.le⟩
    simp [T,quantile,hx',hy,sub_nonneg.mpr h.le]
  have hq' := lt_of_le_of_ne d.q_nonneg (Ne.symm hq)
  have H := d.G_lt_right h hx hq'
  rw [← d.F_T x,← d.F_T y] at H
  have hT : d.T x≤d.T y := by by_contra! hT; linarith [d.F_mono hT.le]
  refine ⟨sub_nonneg.mpr hT,?_⟩
  have K := d.F_growth_right hT (d.T_right hx) hq'
  rw [d.F_T,d.F_T,d.G_right hx,d.G_right (hx.trans h.le),sub_sub_cancel,sub_sub_cancel,mul_assoc,← Real.exp_add] at K
  have K' := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hq').mp K)
  have K'' : d.M/d.q*(-y+(d.T y-d.T x))≤d.M/d.q*(-x) := by convert K' using 1 <;> ring
  linarith [(mul_le_mul_iff_right₀ (div_pos d.M_pos hq')).mp K'']

theorem T_contraction : OrderedContraction d.T := by
  intro x y hxy
  by_cases hy : y≤0
  · exact d.T_contraction_left hxy hy
  by_cases hx : 0≤x
  · exact d.T_contraction_right hxy hx
  have L := d.T_contraction_left (x:=x) (y:=0) (le_of_not_ge hx) le_rfl
  have R := d.T_contraction_right (x:=0) (y:=y) (le_of_not_ge hy) le_rfl
  exact ⟨by linarith [L.1,R.1],by linarith [L.2,R.2]⟩

theorem T_measurable : Measurable d.T := ordered_contraction_measurable d.T_contraction

theorem T_mono : Monotone d.T := fun x y hxy => sub_nonneg.mp (d.T_contraction x y hxy).1

theorem G_mono : Monotone d.G := by
  intro x y hxy
  rw [← d.F_T x,← d.F_T y]
  exact d.F_mono (d.T_mono hxy)

theorem G_strict_from_interior {x y : ℝ} (hxy : x<y) (h : 0<d.G x ∧ d.G x<1) : d.G x<d.G y := by
  by_cases hy : y≤0
  · have hp : 0<d.p := by
      by_contra! hp
      have H := d.G_eq_zero.mpr ⟨le_antisymm hp d.p_nonneg,hxy.le.trans hy⟩
      linarith [h.1]
    exact d.G_lt_left hxy hy hp
  by_cases hx : 0≤x
  · have hq : 0<d.q := by
      by_contra! hq
      have H := d.G_eq_one.mpr ⟨le_antisymm hq d.q_nonneg,hx⟩
      linarith [h.2]
    exact d.G_lt_right hxy hx hq
  have hp : 0<d.p := by
    by_contra! hp
    have H := d.G_eq_zero.mpr ⟨le_antisymm hp d.p_nonneg,le_of_not_ge hx⟩
    linarith [h.1]
  exact (d.G_lt_left (lt_of_not_ge hx) le_rfl hp).trans_le (d.G_mono (le_of_not_ge hy))

theorem G_surj_interior {u : ℝ} (hu : 0<u∧u<1) : ∃ x, d.G x=u := by
  by_cases hp : u≤d.p
  · have hp' := hu.1.trans_le hp
    refine ⟨d.p/d.M*Real.log (u/d.p),?_⟩
    have hx : d.p/d.M*Real.log (u/d.p)≤0 := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hp'.le d.M_pos.le) (Real.log_nonpos (div_nonneg hu.1.le hp'.le) ((div_le_one hp').2 hp))
    rw [d.G_left hx]
    have H : d.M*(d.p/d.M*Real.log (u/d.p))/d.p=Real.log (u/d.p) := by field_simp [d.M_pos.ne',hp'.ne']
    rw [H,Real.exp_log (div_pos hu.1 hp')]
    field_simp [hp'.ne']
  · have hq : 0<d.q := by unfold q; linarith [hu.2]
    let x := -(d.q/d.M*Real.log ((1-u)/d.q))
    have hx : 0≤x := by
      dsimp [x]
      apply neg_nonneg.mpr
      apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq.le d.M_pos.le)
      apply Real.log_nonpos (div_nonneg (sub_nonneg.mpr hu.2.le) hq.le) ((div_le_one hq).2 ?_)
      unfold q; linarith
    refine ⟨x,?_⟩
    rw [d.G_right hx]
    have H : -d.M*x/d.q=Real.log ((1-u)/d.q) := by dsimp [x]; field_simp [d.M_pos.ne',hq.ne']
    rw [H,Real.exp_log (div_pos (sub_pos.mpr hu.2) hq)]
    field_simp [hq.ne']; ring

theorem G_le_iff {z u : ℝ} (hu : 0<d.G u ∧ d.G u<1) : d.G z≤d.G u ↔ z≤u := by
  refine ⟨fun h => ?_,fun h => d.G_mono h⟩
  by_contra! hn
  linarith [d.G_strict_from_interior hn hu]

theorem T_le_iff_F {z t : ℝ} (ht : 0<d.F t∧d.F t<1) :
    d.T z≤t ↔ d.G z≤d.F t := by
  rw [← d.F_T z]
  refine ⟨fun h => d.F_mono h,fun h => ?_⟩
  by_contra! hn
  have he := le_antisymm h (d.F_mono hn.le)
  have hEq := d.F_eq_unique he (he.symm ▸ ht.1) (he.symm ▸ ht.2)
  linarith

/-- The selected inverse-CDF map sends the actual asymmetric Laplace law to
    the given density. NullSingletonClass holds for every density w.r.t. volume. -/
theorem T_map (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν : ∀ x, cdf ν x=d.G x) : ν.map d.T=densityMeasure d.f := by
  have := d.prob
  have hμ : ∀x, ν (Iic x)=ENNReal.ofReal (d.G x) := fun x => by rw [← hν,ofReal_cdf]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply d.T_measurable measurableSet_Iic,← ofReal_cdf,← d.F_cdf]
  by_cases ht : 0<d.F t ∧ d.F t<1
  · obtain ⟨u,hu⟩ := d.G_surj_interior ht
    have hu' : 0<d.G u∧d.G u<1 := by rw [hu]; exact ht
    have he : d.T ⁻¹' Iic t = Iic u := by
      ext z
      change d.T z≤t ↔ z≤u
      rw [d.T_le_iff_F ht,← hu,d.G_le_iff hu']
    rw [he,hμ,hu]
  · have he : d.F t=0∨d.F t=1 := by
      rcases le_or_gt (d.F t) 0 with hz|hz
      · exact Or.inl (le_antisymm hz (d.F_nonneg t))
      · exact Or.inr (le_antisymm (d.F_le_one t) (le_of_not_gt (fun hl => ht ⟨hz,hl⟩)))
    rcases he with hz|ho
    · have hsub : d.T ⁻¹' Iic t ⊆ {z | d.G z=0} := by
        intro z h
        have H := d.F_mono (show d.T z≤t from h)
        rw [d.F_T,hz] at H
        exact le_antisymm H (d.G_range z).1
      have hzero : ν {z | d.G z=0}=0 := by
        by_cases hp : d.p=0
        · have hs : {z | d.G z=0}=Iic (0:ℝ) := by ext z; simp [d.G_eq_zero,hp]
          rw [hs,hμ,d.G_zero,hp,ENNReal.ofReal_zero]
        · have hs : {z | d.G z=0}=∅ := by ext z; simp [d.G_eq_zero,hp]
          rw [hs,measure_empty]
      rw [hz,ENNReal.ofReal_zero]
      exact le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
    · have hsub : (d.T ⁻¹' Iic t)ᶜ ⊆ {z | d.G z=1} := by
        intro z h
        have hz : t≤d.T z := by simpa using (le_of_lt (not_le.mp h))
        have H := d.F_mono hz
        rw [d.F_T,ho] at H
        exact le_antisymm (d.G_range z).2 H
      have hzero : ν {z | d.G z=1}=0 := by
        by_cases hq : d.q=0
        · have hs : {z | d.G z=1}=Ici (0:ℝ) := by ext z; simp [d.G_eq_one,hq]
          have hp : d.p=1 := by linarith [d.p_add_q]
          have hi : ν (Iic 0)=1 := by rw [hμ,d.G_zero,hp,ENNReal.ofReal_one]
          have hcom := measure_compl (μ:=ν) (s:=Iic (0:ℝ)) measurableSet_Iic (by rw [hi]; simp)
          rw [compl_Iic,hi,measure_univ,tsub_self] at hcom
          rw [hs,← measure_congr Ioi_ae_eq_Ici]
          exact hcom
        · have hs : {z | d.G z=1}=∅ := by ext z; simp [d.G_eq_one,hq]
          rw [hs,measure_empty]
      have hn : ν (d.T ⁻¹' Iic t)ᶜ=0 := le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
      rw [measure_of_measure_compl_eq_zero hn,measure_univ,ho,ENNReal.ofReal_one]

end ModeDensity
end ReverseRogozin

#print axioms ReverseRogozin.ModeDensity.T_contraction
#print axioms ReverseRogozin.ModeDensity.T_map
