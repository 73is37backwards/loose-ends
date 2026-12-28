module
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic
public import problems.avkhadiev_hardy_problem8.lean.HardySphereNormals

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
namespace HardyDiskArea
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def radius (q : ℝ) : ℝ := Real.sqrt (1-q^2)
def annulus (a b : ℝ) : Set Plane :=
  closedBall 0 (radius a) \ closedBall 0 (radius b)

theorem radius_sq (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    radius q ^ 2 = 1-q^2 := by
  unfold radius
  rw [Real.sq_sqrt]
  nlinarith

theorem radius_antitone {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    radius b≤radius a := by
  unfold radius
  apply Real.sqrt_le_sqrt
  nlinarith

theorem annulus_measurable (a b : ℝ) : MeasurableSet (annulus a b) :=
  measurableSet_closedBall.diff measurableSet_closedBall

theorem annulus_subset {a b u v : ℝ} (ha : 0≤a) (hau : a≤u)
    (hvb : v≤b) (hv : 0≤v) :
    annulus u v ⊆ annulus a b := by
  intro x hx
  exact ⟨closedBall_subset_closedBall (radius_antitone ha hau) hx.1,
    fun h => hx.2 (closedBall_subset_closedBall (radius_antitone hv hvb) h)⟩

theorem closedBall_real_volume (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    volume.real (closedBall (0:Plane) (radius q)) = Real.pi*(1-q^2) := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0≤radius q from Real.sqrt_nonneg _),ENNReal.toReal_ofReal Real.pi_pos.le,radius_sq q hq hq']
  ring

theorem annulus_volume {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    volume.real (annulus a b) = Real.pi*(b^2-a^2) := by
  unfold annulus
  rw [measureReal_sdiff (closedBall_subset_closedBall (radius_antitone ha hab))
    measurableSet_closedBall (by rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness),
    closedBall_real_volume a ha (hab.trans hb),closedBall_real_volume b (ha.trans hab) hb]
  ring

/-- The polar-height parameter is bracketed by the two annular levels. -/
theorem annulus_bracket {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    {x : Plane} (hx : x∈annulus a b) :
    a≤Real.sqrt (1-‖x‖^2) ∧ Real.sqrt (1-‖x‖^2)≤b := by
  have hx1 : ‖x‖≤radius a := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
  have hx2 : radius b<‖x‖ := by
    have := hx.2
    simpa [Metric.mem_closedBall,dist_zero_right,not_le] using this
  have hx3 : ‖x‖^2≤1-a^2 := by
    rw [← radius_sq a ha (hab.trans hb)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have hx4 : 1-b^2≤‖x‖^2 := by
    rw [← radius_sq b (ha.trans hab) hb]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx2.le 2
  have hnn : 0≤1-‖x‖^2 := by nlinarith
  constructor
  · apply (sq_le_sq₀ ha (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnn]
    linarith
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (ha.trans hab)).mp
    rw [Real.sq_sqrt hnn]
    linarith

set_option maxHeartbeats 1000000 in
/-- Explicit safe bound on a facet normal and inverse area factor from radial
closeness to the sphere. -/
theorem area_factor_bound (ρ r q q₀ qn η : ℝ)
    (hη : η=(2:ℝ)^(-22:ℤ)) (_hρ : 0≤ρ) (_hρ' : ρ≤4/5)
    (hr : 1≤r) (hr' : r≤1+η^2)
    (hq : 3/5≤q) (hq' : q^2=1-ρ^2/r^2)
    (hq₀ : 3/5≤q₀) (hq₀' : q₀^2=1-ρ^2)
    (hn : 3/5≤qn) (hn' : qn≤q+η) :
    qn≤q₀+4*η ∧ 1/q₀-12*η≤1/qn := by
  subst η
  have hrp : 0<r := by linarith
  have hnum : ρ^2≤1 := by nlinarith
  have hsq : 0≤r^2-1 := by nlinarith
  have hquot : ρ^2/r^2≤ρ^2 := div_le_self (sq_nonneg _) (by nlinarith)
  have heq : q^2-q₀^2=ρ^2*(r^2-1)/r^2 := by
    rw [hq',hq₀']
    field_simp [hrp.ne']
    ring
  have hdiff : q^2-q₀^2≤r^2-1 := by
    rw [heq]
    apply (div_le_iff₀ (by positivity : 0<r^2)).2
    nlinarith [mul_nonneg hsq (show 0≤r^2-ρ^2 by linarith)]
  have hr2 : r^2≤(1+((2:ℝ)^(-22:ℤ))^2)^2 :=
    pow_le_pow_left₀ (by linarith) hr' 2
  have hqdiff : q≤q₀+3*(2:ℝ)^(-22:ℤ) := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (show 0<q+q₀+3*(2:ℝ)^(-22:ℤ) by positivity)
    norm_num at hp hdiff hr2
    nlinarith
  have hqn : qn≤q₀+4*(2:ℝ)^(-22:ℤ) := by linarith
  refine ⟨hqn,?_⟩
  have hpos : 0<qn := by linarith
  have hpos' : 0<q₀ := by linarith
  have hden : 9/25≤qn*q₀ := by nlinarith
  have hlim : qn-q₀≤12*(2:ℝ)^(-22:ℤ)*(qn*q₀) := by
    norm_num at hqn hden ⊢
    linarith
  apply (le_div_iff₀ hpos).2
  apply (le_of_mul_le_mul_right ?_ hpos')
  rw [show (1/q₀-12*(2:ℝ)^(-22:ℤ))*qn*q₀ = qn-12*(2:ℝ)^(-22:ℤ)*(qn*q₀) by
    field_simp [hpos'.ne']]
  linarith

/-- Single-bin lower sum for the area factor, retaining the exact annulus volume. -/
theorem annulus_bin (a b δ : ℝ) (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (f : Plane → ℝ) (hf : IntegrableOn f (annulus a b))
    (hfactor : ∀ x∈annulus a b, 1/Real.sqrt (1-‖x‖^2)-δ≤f x) :
    (1/b-δ)*Real.pi*(b^2-a^2)≤∫ x in annulus a b, f x := by
  have hfin : volume (annulus a b) ≠ ∞ := by
    apply measure_ne_top_of_subset (show annulus a b⊆closedBall (0:Plane) (radius a) from sdiff_subset)
    rw [EuclideanSpace.volume_closedBall_fin_two]
    finiteness
  have hm := setIntegral_mono_on (integrableOn_const (C := 1/b-δ) hfin) hf
    (annulus_measurable a b) (fun x hx => by
      have h := annulus_bracket ha.le hab hb hx
      have hpos : 0<Real.sqrt (1-‖x‖^2) := ha.trans_le h.1
      have hi := one_div_le_one_div_of_le hpos h.2
      linarith [hfactor x hx])
  rw [setIntegral_const,smul_eq_mul,annulus_volume ha.le hab hb] at hm
  linarith

/-- Uniform arithmetic lower bound for each bin of width h. -/
theorem bin_arithmetic (a u v h δ : ℝ) (ha : 0<a) (hau : a≤u)
    (hδ : 0≤δ) (hh : 0≤h) (hv : v≤1) (heq : v=u+h) :
    Real.pi*(2*h-h^2/a-2*h*δ)≤(1/v-δ)*Real.pi*(v^2-u^2) := by
  have hu : 0<u := ha.trans_le hau
  have hvp : 0<v := by linarith
  have h1 : h^2/v≤h^2/a := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) ha
    linarith
  have h2 : v^2-u^2≤2*h := by
    nlinarith [mul_nonneg hh (show 0≤2-u-v by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h2 hδ
  have hidentity : (1/v-δ)*(v^2-u^2)=2*h-h^2/v-δ*(v^2-u^2) := by
    field_simp [hvp.ne']
    rw [heq]
    ring
  calc
    _ ≤ Real.pi*((1/v-δ)*(v^2-u^2)) := by
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [hidentity]
      linarith
    _ = _ := by ring

/-- Finite annuli form a genuinely disjoint lower Riemann sum. No surface-area
formula or convergence premise is needed. -/
theorem finite_annulus_lower (a b δ : ℝ) (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hδ : 0≤δ) (N : ℕ) (hN : 0<N)
    (f : Plane → ℝ) (hf : IntegrableOn f (annulus a b))
    (hf0 : ∀ x∈annulus a b, 0≤f x)
    (hfactor : ∀ x∈annulus a b, 1/Real.sqrt (1-‖x‖^2)-δ≤f x) :
    Real.pi*(2*(b-a)-(b-a)^2/(a*N)-2*(b-a)*δ)≤
      ∫ x in annulus a b, f x := by
  let h : ℝ := (b-a)/(N:ℝ)
  let q : ℕ → ℝ := fun i => a+h*i
  let S : ℕ → Set Plane := fun i => annulus (q i) (q (i+1))
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hh : 0≤h := div_nonneg (sub_nonneg.mpr hab) hNp.le
  have hhN : h*N=b-a := div_mul_cancel₀ _ hNp.ne'
  have hqmono : Monotone q := fun i j hij => by
    dsimp [q]
    gcongr
  have hq0 : q 0=a := by simp [q]
  have hqN : q N=b := by dsimp [q]; linarith
  have hqs : ∀ i, q (i+1)=q i+h := by intro i; simp [q,Nat.cast_add]; ring
  have hqlo : ∀ i, a≤q i := by intro i; rw [← hq0]; exact hqmono (Nat.zero_le i)
  have hqhi : ∀ i<N, q (i+1)≤b := by
    intro i hi
    rw [← hqN]
    exact hqmono (Nat.succ_le_of_lt hi)
  have hsub : ∀ i∈Finset.range N, S i⊆annulus a b := by
    intro i hi
    exact annulus_subset ha.le (hqlo i) (hqhi i (Finset.mem_range.mp hi))
      (ha.le.trans (hqlo (i+1)))
  have hdis_lt : ∀ i j : ℕ, i<j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hrad := radius_antitone (ha.le.trans (hqlo (i+1))) (hqmono (Nat.succ_le_of_lt hij))
    exact hxi.2 (closedBall_subset_closedBall hrad hxj.1)
  have hdis : Set.Pairwise (↑(Finset.range N) : Set ℕ) (fun i j => Disjoint (S i) (S j)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdis_lt i j h
    · exact (hdis_lt j i h).symm
  have hSmeas : ∀ i∈Finset.range N, MeasurableSet (S i) := fun i _ => annulus_measurable _ _
  have hSi : ∀ i∈Finset.range N, IntegrableOn f (S i) := fun i hi => hf.mono_set (hsub i hi)
  have hsum : ∑ i ∈ Finset.range N, (∫ x in S i, f x) ≤ ∫ x in annulus a b, f x := by
    rw [← integral_biUnion_finset (Finset.range N) hSmeas hdis hSi]
    apply setIntegral_mono_set hf
    · change ∀ᵐ x ∂volume.restrict (annulus a b), 0≤f x
      rw [ae_restrict_iff' (annulus_measurable a b)]
      exact ae_of_all _ hf0
    · exact Filter.Eventually.of_forall (fun x hx => by
        obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp hx
        exact hsub i hi hx')
  have hterm : ∀ i∈Finset.range N, Real.pi*(2*h-h^2/a-2*h*δ)≤
      ∫ x in S i, f x := by
    intro i hi
    have hqlo' := hqlo i
    have hqhi' := hqhi i (Finset.mem_range.mp hi)
    exact (bin_arithmetic a (q i) (q (i+1)) h δ ha hqlo' hδ hh (hqhi'.trans hb) (hqs i)).trans
      (annulus_bin (q i) (q (i+1)) δ (ha.trans_le hqlo') (hqmono (Nat.le_succ i))
        (hqhi'.trans hb) f (hSi i hi) (fun x hx => hfactor x (hsub i hi hx)))
  have htot := (Finset.sum_le_sum hterm).trans hsum
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at htot
  have heq : (N:ℝ)*(Real.pi*(2*h-h^2/a-2*h*δ)) =
      Real.pi*(2*(b-a)-(b-a)^2/(a*N)-2*(b-a)*δ) := by
    dsimp [h]
    field_simp [ha.ne',hNp.ne']
  rwa [heq] at htot

/-- Numerical cap lower bound with explicit finite grid of 2^18 annuli. -/
theorem cap_area_lower (f : Plane → ℝ)
    (hf : IntegrableOn f (annulus (3/5) 1))
    (hf0 : ∀ x∈annulus (3/5) 1, 0≤f x)
    (hfactor : ∀ x∈annulus (3/5) 1,
      1/Real.sqrt (1-‖x‖^2)-12*(2:ℝ)^(-22:ℤ)≤f x) :
    (4/5)*Real.pi-(2:ℝ)^(-15:ℤ)≤∫ x in annulus (3/5) 1, f x := by
  have h := finite_annulus_lower (3/5) 1 (12*(2:ℝ)^(-22:ℤ))
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (2^18) (by norm_num) f hf hf0 hfactor
  have hπ := Real.pi_le_four
  norm_num at h ⊢
  linarith

/-- The good outer annulus maintains its area lower bound under the same loss. -/
theorem good_area_lower (f : Plane → ℝ)
    (hf : IntegrableOn f (annulus (3/5) (3/4)))
    (hf0 : ∀ x∈annulus (3/5) (3/4), 0≤f x)
    (hfactor : ∀ x∈annulus (3/5) (3/4),
      1/Real.sqrt (1-‖x‖^2)-12*(2:ℝ)^(-22:ℤ)≤f x) :
    (3/10)*Real.pi-(2:ℝ)^(-15:ℤ)≤∫ x in annulus (3/5) (3/4), f x := by
  have h := finite_annulus_lower (3/5) (3/4) (12*(2:ℝ)^(-22:ℤ))
    (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (2^18) (by norm_num) f hf hf0 hfactor
  have hπ := Real.pi_le_four
  norm_num at h ⊢
  linarith

#print axioms cap_area_lower
#print axioms good_area_lower
#print axioms annulus_bin
#print axioms bin_arithmetic
#print axioms finite_annulus_lower
#print axioms annulus_volume
#print axioms annulus_bracket
#print axioms area_factor_bound
end
end HardyDiskArea

end AvkhadievHardyProblem8
