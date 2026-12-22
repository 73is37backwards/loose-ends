module
public import problems.tenenbaum_occupancy_linear_upper.lean.EnergyDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators
namespace OccupancyLinearUpper
noncomputable section

def pulse (a:ℝ) : ℝ→ℝ := Set.indicator (Ico a (a+1)) (fun _=>1)

def pulseSum {ι:Type*} [Fintype ι] (a:ι→ℝ) (x:ℝ) : ℝ :=
  ∑ i,pulse (a i) x

theorem pulse_nonneg (a x:ℝ) : 0≤pulse a x := by unfold pulse;by_cases hx:x∈Ico a (a+1) <;> simp [hx]

theorem pulse_memLp (a:ℝ) : MemLp (pulse a) 2 volume := by
  unfold pulse
  exact memLp_indicator_const 2 (measurableSet_Ico.nullMeasurableSet : NullMeasurableSet (Ico a (a+1)) volume) 1 (Or.inr (by simp [Real.volume_Ico]))

theorem pulseSum_memLp {ι:Type*} [Fintype ι] (a:ι→ℝ) : MemLp (pulseSum a) 2 volume := by
  unfold pulseSum
  rw [show (fun x=>∑ i,pulse (a i) x) = ∑ i,pulse (a i) by ext x; exact (Finset.sum_apply x _ _).symm]
  exact memLp_finsetSum' _ (fun i _=>pulse_memLp (a i))

theorem pulse_integrable (a:ℝ) : Integrable (pulse a) := by
  unfold pulse
  exact IntegrableOn.integrable_indicator (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico

theorem pulse_integral (a:ℝ) : ∫ x,pulse a x=1 := by
  unfold pulse
  rw [show (fun _ : ℝ => (1:ℝ)) = 1 by rfl,integral_indicator_one measurableSet_Ico]
  simp [Measure.real,Real.volume_Ico]

theorem pulse_mul_eq (a b x:ℝ) :
    pulse a x*pulse b x = (Ico (max a b) (min (a+1) (b+1))).indicator (fun _=>1) x := by
  unfold pulse
  by_cases ha:x∈Ico a (a+1) <;> by_cases hb:x∈Ico b (b+1)
  all_goals simp [ha,hb]
  · symm;apply Set.indicator_of_mem; exact ⟨max_le ha.1 hb.1,lt_min ha.2 hb.2⟩
  · symm;apply Set.indicator_of_notMem;intro hx; exact hb ⟨(le_max_right _ _).trans hx.1,hx.2.trans_le (min_le_right _ _)⟩
  · symm;apply Set.indicator_of_notMem;intro hx; exact ha ⟨(le_max_left _ _).trans hx.1,hx.2.trans_le (min_le_left _ _)⟩
  · symm;apply Set.indicator_of_notMem;intro hx; exact ha ⟨(le_max_left _ _).trans hx.1,hx.2.trans_le (min_le_left _ _)⟩

theorem pulse_mul_integrable (a b:ℝ) : Integrable (fun x=>pulse a x*pulse b x) := by
  simp_rw [pulse_mul_eq]
  exact IntegrableOn.integrable_indicator (integrableOn_const (by simp [Real.volume_Ico])) measurableSet_Ico

theorem pulse_mul_integral (a b:ℝ) : ∫ x,pulse a x*pulse b x=tri (b-a) := by
  simp_rw [pulse_mul_eq]
  rw [show (fun _ : ℝ => (1:ℝ)) = 1 by rfl,integral_indicator_one measurableSet_Ico]
  unfold tri
  simp only [Measure.real,Real.volume_Ico,ENNReal.toReal_ofReal']
  rcases le_total a b with h|h
  · rw [max_eq_right h,min_eq_left (by linarith : a+1≤b+1),abs_of_nonneg (by linarith : 0≤b-a)]
    rw [show (a+1-b)=1-(b-a) by ring]
    exact max_comm _ _
  · rw [max_eq_left h,min_eq_right (by linarith : b+1≤a+1),abs_of_nonpos (by linarith : b-a≤0)]
    rw [show (b+1-a)=1-(-(b-a)) by ring]
    exact max_comm _ _

theorem pulseSum_integral {ι:Type*} [Fintype ι] (a:ι→ℝ) : ∫ x,pulseSum a x=(Fintype.card ι:ℝ) := by
  unfold pulseSum
  rw [integral_finsetSum _ (fun i _=>pulse_integrable (a i))]
  simp [pulse_integral]

theorem pulseSum_mul_integral {ι:Type*} [Fintype ι] (a b:ι→ℝ) :
    ∫ x,pulseSum a x*pulseSum b x=∑i,∑j,tri (b j-a i) := by
  simp only [pulseSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _=>pulse_mul_integrable (a j) (b i))]
    simp only [pulse_mul_integral]
  · intro i _
    exact integrable_finsetSum _ (fun j _=>pulse_mul_integrable (a j) (b i))

theorem pulseSum_nonneg {ι:Type*} [Fintype ι] (a:ι→ℝ) (x:ℝ) : 0≤pulseSum a x :=
  sum_nonneg (fun i _=>pulse_nonneg (a i) x)


theorem integral_sq_pulseSum {ι:Type*} [Fintype ι] (a:ι→ℝ) :
    ∫ x,pulseSum a x ^ 2 = ∑i,∑j,tri (a j-a i) := by
  simpa only [pow_two] using pulseSum_mul_integral a a

theorem pulseSum_shift (a:ℝ) (u x:ℝ) : pulse (a+u) x=pulse a (x-u) := by
  unfold pulse
  have H : x∈Ico (a+u) (a+u+1) ↔ x-u∈Ico a (a+1) := by
    constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
  by_cases hx:x∈Ico (a+u) (a+u+1)
  · simp [hx,H.mp hx]
  · have hy : x-u∉Ico a (a+1) := fun hy=>hx (H.mpr hy)
    simp [hx,hy]

theorem corr_le_energy {ι:Type*} [Fintype ι] (a:ι→ℝ) (u:ℝ) : corr a u≤energy a := by
  let b : ι→ℝ := fun i=>a i+u
  have hB : ∫ x,pulseSum b x^2 = ∫ x,pulseSum a x^2 := by
    rw [integral_sq_pulseSum,integral_sq_pulseSum]
    congr 1; ext i; congr 1; ext j
    dsimp [b]; rw [show a j+u-(a i+u)=a j-a i by ring]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ (pulseSum_nonneg a)) (ae_of_all _ (pulseSum_nonneg b))
    (by simpa using pulseSum_memLp a) (by simpa using pulseSum_memLp b)
  simp only [Real.rpow_two] at h
  norm_num at h
  rw [hB] at h
  simp only [←Real.sqrt_eq_rpow] at h
  rw [Real.mul_self_sqrt (integral_nonneg (fun _=>sq_nonneg _))] at h
  rw [pulseSum_mul_integral,integral_sq_pulseSum] at h
  unfold corr energy
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [zero_add]
  simpa only [b,add_comm u] using h


theorem pulseSum_support_Cauchy {ι:Type*} [Fintype ι] (a:ι→ℝ) :
    (Fintype.card ι:ℝ)^2 ≤
      Occupancy.length 1 (Finset.univ.image a) * (∑i,∑j,tri (a j-a i)) := by
  let U:=Occupancy.cover 1 (Finset.univ.image a)
  let g : ℝ→ℝ := U.indicator (fun _=>1)
  have hU : MeasurableSet U := Occupancy.cover_measurable _ _
  have gLp : MemLp g 2 volume :=
    memLp_indicator_const 2 hU.nullMeasurableSet 1 (Or.inr (Occupancy.cover_finite _ _))
  have hg : ∀x,0≤g x := by intro x; by_cases hx:x∈U <;> simp [g,hx]
  have hmul : (fun x=>g x*pulseSum a x)=pulseSum a := by
    funext x
    by_cases hx:x∈U
    · simp [g,hx]
    · have hzero : pulseSum a x=0 := by
        unfold pulseSum
        apply Finset.sum_eq_zero
        intro i _
        have hn : x∉Ico (a i) (a i+1) := by
          intro H
          exact hx (Occupancy.cover_mem.mpr ⟨a i,Finset.mem_image_of_mem a (Finset.mem_univ _),H.1,H.2⟩)
        simp [pulse,hn]
      simp [hzero]
  have hsq : (fun x=>g x^2)=g := by
    funext x
    by_cases hx:x∈U <;> simp [g,hx]
  have hG : ∫ x,g x^2=Occupancy.length 1 (Finset.univ.image a) := by
    rw [hsq]
    change (∫ x, U.indicator (fun _=>1) x)=_
    rw [show (fun _ : ℝ => (1:ℝ))=1 by rfl,integral_indicator_one hU]
    rfl
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ hg) (ae_of_all _ (pulseSum_nonneg a)) (by simpa using gLp) (by simpa using pulseSum_memLp a)
  simp only [Real.rpow_two] at H
  norm_num at H
  rw [hmul,pulseSum_integral,hG,integral_sq_pulseSum] at H
  simp only [←Real.sqrt_eq_rpow] at H
  have hnon : 0≤(∑i,∑j,tri (a j-a i)) := sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>tri_nonneg _))
  have hlen : 0≤Occupancy.length 1 (Finset.univ.image a) := ENNReal.toReal_nonneg
  have hsq' := mul_le_mul H H (by positivity) (by positivity)
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hlen,Real.mul_self_sqrt hnon] at hsq'
  simpa only [pow_two] using hsq'

theorem reciprocal_energy_le_normalized_length {ι:Type*} [Fintype ι] [Nonempty ι] (a:ι→ℝ) :
    1/energy a ≤ Occupancy.length 1 (Finset.univ.image a)/(Fintype.card ι:ℝ) := by
  have hn : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := pulseSum_support_Cauchy a
  have hs : 0<(∑i,∑j,tri (a j-a i)) := by
    have H := pow_pos hn 2
    have hlen : 0≤Occupancy.length 1 (Finset.univ.image a) := ENNReal.toReal_nonneg
    by_contra! hbad
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hlen hbad)) (H.trans_le h)
  unfold energy corr
  simp only [zero_add]
  rw [div_div_eq_mul_div]
  exact (div_le_div_iff₀ hs hn).2 (by simpa only [one_mul,pow_two] using h)

end
end OccupancyLinearUpper

