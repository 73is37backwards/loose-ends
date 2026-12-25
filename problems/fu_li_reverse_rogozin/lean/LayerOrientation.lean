module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def band (c w : ℝ) : Set ℝ := Icc (c-w/2) (c+w/2)

/-- A positive-side level-interval model, with the interval midpoint indexed
by its length. Endpoints of level intervals are immaterial for Lebesgue measure. -/
structure LevelModel (f : ℝ → ℝ) where
  center : ℝ → ℝ
  mono : MonotoneOn center (Ici 0)
  cont : ContinuousOn center (Ici 0)
  lower : ∀ t≥0, t/2 ≤ center t
  lip : ∀ s≥0, ∀ t≥0, |center s-center t| ≤ |s-t|/2
  levels : ∀ u>0, ∃ t≥0, {x | u<f x} =ᵐ[(volume : Measure ℝ)] band (center t) t

theorem band_overlap (c d s t : ℝ) :
    volume (band c s ∩ band d t) =
       ENNReal.ofReal (min (min s t) ((s+t)/2-|c-d|)) := by
  have he : band c s ∩ band d t = Icc (max (c-s/2) (d-t/2)) (min (c+s/2) (d+t/2)) := by
    ext x; simp [band,max_le_iff,le_min_iff]; tauto
  rw [he,Real.volume_Icc]
  congr 1
  simp only [min_def,max_def,abs_eq_max_neg]
  split_ifs <;> linarith

theorem band_overlap_dist_mono {c d c' d' s t : ℝ}
    (h : |c'-d'| ≤ |c-d|) :
    volume (band c s ∩ band d t) ≤ volume (band c' s ∩ band d' t) := by
  simp only [band_overlap]
  exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (sub_le_sub_left h _))

private theorem abs_sub_le_abs_add_of_same_sign {x y : ℝ} (h : 0 ≤ x*y) :
    |x-y| ≤ |x+y| := by
  by_contra! hh
  have sq := sq_lt_sq' (by linarith [abs_nonneg (x-y),abs_nonneg (x+y)]) hh
  rw [sq_abs,sq_abs] at sq
  nlinarith

theorem overlap_aligned {f g : ℝ→ℝ} (F : LevelModel f) (G : LevelModel g)
    {s t a : ℝ} (hs : 0≤s) (ht : 0≤t) (ha : 0≤a) :
    volume (band (F.center a+G.center a-F.center s) s ∩ band (G.center t) t) ≤
      volume (band (F.center s-(F.center a-G.center a)) s ∩ band (G.center t) t) := by
  let x := F.center s-F.center a
  let y := G.center t-G.center a
  have h1 : F.center a+G.center a-F.center s-G.center t = -(x+y) := by dsimp [x,y]; ring
  have h2 : F.center s-(F.center a-G.center a)-G.center t = x-y := by dsimp [x,y]; ring
  by_cases hsame : 0≤x*y
  · apply band_overlap_dist_mono
    rw [h1,h2,abs_neg]
    exact abs_sub_le_abs_add_of_same_sign hsame
  have hsa : s≤a ∨ a≤s := le_total _ _
  have hta : t≤a ∨ a≤t := le_total _ _
  have hsub : |x-y|≤|x|+|y| := abs_sub _ _
  have hadd : |x+y|≤|x|+|y| := abs_add_le _ _
  have hx := F.lip s hs a ha
  have hy := G.lip t ht a ha
  change |x|≤|s-a|/2 at hx
  change |y|≤|t-a|/2 at hy
  rcases hsa with hsa|hsa <;> rcases hta with hta|hta
  · exfalso
    exact hsame (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (F.mono hs ha hsa)) (sub_nonpos.mpr (G.mono ht ha hta)))
  · rw [band_overlap,band_overlap,h1,h2,abs_neg]
    rw [abs_of_nonpos (sub_nonpos.mpr hsa)] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hta)] at hy
    have H₁ : s ≤ (s+t)/2-|x+y| := by linarith
    have H₂ : s ≤ (s+t)/2-|x-y| := by linarith
    rw [min_eq_left (hsa.trans hta),min_eq_left H₁,min_eq_left H₂]
  · rw [band_overlap,band_overlap,h1,h2,abs_neg]
    rw [abs_of_nonneg (sub_nonneg.mpr hsa)] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hta)] at hy
    have H₁ : t ≤ (s+t)/2-|x+y| := by linarith
    have H₂ : t ≤ (s+t)/2-|x-y| := by linarith
    rw [min_eq_right (hta.trans hsa),min_eq_left H₁,min_eq_left H₂]
  · exfalso
    exact hsame (mul_nonneg (sub_nonneg.mpr (F.mono ha hs hsa)) (sub_nonneg.mpr (G.mono ha ht hta)))

/-- For every sum location, one common choice of difference location
dominates the overlap of every pair of level intervals. -/
theorem orientation_anchor {f g : ℝ→ℝ} (F : LevelModel f) (G : LevelModel g) (z : ℝ) :
    ∃ y : ℝ, ∀ s t : ℝ, 0≤s → 0≤t →
      volume (band (z-F.center s) s ∩ band (G.center t) t) ≤
        volume (band (F.center s-y) s ∩ band (G.center t) t) := by
  let c := fun a => F.center a+G.center a
  by_cases hz : c 0 ≤ z
  · let b := max 0 z+1
    have hb : 0≤b := by dsimp [b]; positivity
    have hcb : z ≤ c b := by
      have hF := F.lower b hb
      have hG := G.lower b hb
      dsimp [c]
      linarith [le_max_right (0:ℝ) z]
    have hc : ContinuousOn c (Icc 0 b) :=
      (F.cont.add G.cont).mono Icc_subset_Ici_self
    obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb hc (show z∈Icc (c 0) (c b) from ⟨hz,hcb⟩)
    refine ⟨F.center a-G.center a,?_⟩
    intro s t hs ht
    rw [← he]
    exact overlap_aligned F G hs ht ha.1
  · refine ⟨F.center 0-G.center 0,?_⟩
    intro s t hs ht
    apply le_trans _ (overlap_aligned F G hs ht (le_refl 0))
    apply band_overlap_dist_mono
    have hF := F.mono (show (0:ℝ)∈Ici 0 by simp) hs hs
    have hG := G.mono (show (0:ℝ)∈Ici 0 by simp) ht ht
    have h₁ : F.center 0+G.center 0-F.center s-G.center t≤0 := by linarith
    have h₂ : z-F.center s-G.center t≤0 := by dsimp [c] at hz; linarith
    rw [abs_of_nonpos h₁,abs_of_nonpos h₂]
    dsimp [c] at hz; linarith

/-- Two successive applications of layer cake, on actual Lebesgue measure. -/
theorem double_layer (f g T : ℝ→ℝ) (hf:Measurable f) (hg:Measurable g) (hT:Measurable T)
    (hf0:∀ x,0≤f x) (hg0:∀ x,0≤g x) :
    (∫⁻ y, ENNReal.ofReal (f (T y)*g y)) =
      ∫⁻ s in Ioi 0, ∫⁻ t in Ioi 0, volume ({y|s < f (T y)}∩{y|t<g y}) := by
  let μ : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (g y))
  have he : (∫⁻ y, ENNReal.ofReal (f (T y)*g y)) =
      ∫⁻ y, ENNReal.ofReal (f (T y)) ∂μ := by
    unfold μ
    have hm : Measurable (fun y=>ENNReal.ofReal (f (T y))) := (hf.comp hT).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ (hg.ennreal_ofReal) hm]
    congr 1
    funext y
    rw [ENNReal.ofReal_mul (hf0 _),Pi.mul_apply,mul_comm]
  have hm : Measurable (fun y=> f (T y)) := hf.comp hT
  rw [he,lintegral_eq_lintegral_meas_lt μ (ae_of_all _ (fun y=>hf0 (T y))) hm.aemeasurable]
  congr 1
  funext s
  have hm : MeasurableSet {y|s < f (T y)} := measurableSet_lt measurable_const (hf.comp hT)
  rw [withDensity_apply _ hm,lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hg.aemeasurable]
  congr 1
  funext t
  rw [Measure.restrict_apply (measurableSet_lt measurable_const hg),inter_comm]

private theorem preserving_sub (z : ℝ) : MeasurePreserving (fun y : ℝ => z-y) volume volume := by
  convert (measurePreserving_add_left (volume:Measure ℝ) z).comp (Measure.measurePreserving_neg (volume:Measure ℝ)) using 1
  funext y; simp [sub_eq_add_neg]

private theorem level_overlap_sum {f g : ℝ→ℝ} (F : LevelModel f) (G : LevelModel g) (z s t : ℝ)
    (hs : 0<s) (ht : 0<t) :
    ∃ a b : ℝ, 0≤a ∧ 0≤b ∧
      {u|s<f u} =ᵐ[(volume:Measure ℝ)] band (F.center a) a ∧
      {u|t<g u} =ᵐ[(volume:Measure ℝ)] band (G.center b) b ∧
      volume ({u|s<f (z-u)}∩{u|t<g u}) = volume (band (z-F.center a) a∩band (G.center b) b) := by
  obtain ⟨a,ha,hA⟩ := F.levels s hs
  obtain ⟨b,hb,hB⟩ := G.levels t ht
  refine ⟨a,b,ha,hb,hA,hB,?_⟩
  have hpre := (preserving_sub z).quasiMeasurePreserving.preimage_ae_eq hA
  have he : (fun y : ℝ=>z-y) ⁻¹' band (F.center a) a = band (z-F.center a) a := by
    ext y; simp only [band,mem_preimage,mem_Icc]; constructor <;> intro H <;> exact ⟨by linarith [H.1,H.2],by linarith [H.1,H.2]⟩
  rw [he] at hpre
  exact measure_congr (hpre.inter hB)

/-- Actual signed and positive convolution comparison: given arbitrary input
location z, there is a location y at which the reflected convolution is no
smaller. No existence of a maximizing point is needed. -/
theorem layer_orientation {f g : ℝ→ℝ} (F : LevelModel f) (G : LevelModel g)
    (hf:Measurable f) (hg:Measurable g) (hf0:∀ x,0≤f x) (hg0:∀ x,0≤g x) (z : ℝ) :
    ∃ y : ℝ,
      (∫⁻ u, ENNReal.ofReal (f (z-u)*g u)) ≤ (∫⁻ u, ENNReal.ofReal (f (y+u)*g u)) := by
  obtain ⟨y,hy⟩ := orientation_anchor F G z
  refine ⟨y,?_⟩
  rw [double_layer f g _ hf hg (by fun_prop) hf0 hg0,
    double_layer f g _ hf hg (by fun_prop) hf0 hg0]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with s hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with t ht
  obtain ⟨a,b,ha,hb,hA,hB,hEq⟩ := level_overlap_sum F G z s t hs ht
  rw [hEq]
  have hpre := (measurePreserving_add_left (volume:Measure ℝ) y).quasiMeasurePreserving.preimage_ae_eq hA
  have he : (fun u:ℝ=>y+u) ⁻¹' band (F.center a) a = band (F.center a-y) a := by
    ext u; simp only [band,mem_preimage,mem_Icc]; constructor <;> intro H <;> exact ⟨by linarith [H.1,H.2],by linarith [H.1,H.2]⟩
  rw [he] at hpre
  have hEq' : volume ({u|s < f (y+u)}∩{u|t<g u}) =
      volume (band (F.center a-y) a∩band (G.center b) b) :=
    measure_congr (hpre.inter hB)
  rw [hEq']
  exact hy a b ha hb


/-- Real-integral form for bounded nonnegative densities. -/
theorem layer_orientation_real {f g : ℝ→ℝ} (F : LevelModel f) (G : LevelModel g)
    (hf:Measurable f) (hg:Measurable g) (hf0:∀ x,0≤f x) (hg0:∀ x,0≤g x)
    (hgI:Integrable g volume) (K:ℝ) (hK:∀x,f x≤K) (z : ℝ) :
    ∃ y:ℝ, (∫ u, f (z-u)*g u) ≤ ∫ u, f (y+u)*g u := by
  obtain ⟨y,hy⟩ := layer_orientation F G hf hg hf0 hg0 z
  refine ⟨y,?_⟩
  have int (T:ℝ→ℝ) (hT:Measurable T) : Integrable (fun u=>f (T u)*g u) volume := by
    apply (hgI.const_mul K).mono' ((hf.comp hT).mul hg).aestronglyMeasurable
    exact ae_of_all _ fun u=> by
      change ‖f (T u)*g u‖≤K*g u
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hf0 _) (hg0 _))]
      exact mul_le_mul_of_nonneg_right (hK _) (hg0 _)
  have int1 := int (fun u=>z-u) (by fun_prop)
  have int2 := int (fun u=>y+u) (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun u=>mul_nonneg (hf0 _) (hg0 _))) int1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun u=>mul_nonneg (hf0 _) (hg0 _))) int2.aestronglyMeasurable]
  exact ENNReal.toReal_mono int2.lintegral_lt_top.ne hy

/-- Level models do not depend on modifications at Lebesgue-null sets. -/
def LevelModel.congr {f g : ℝ→ℝ} (F : LevelModel f) (h : f =ᵐ[(volume:Measure ℝ)] g) : LevelModel g where
  center := F.center
  mono := F.mono
  cont := F.cont
  lower := F.lower
  lip := F.lip
  levels := by
    intro u hu
    obtain ⟨t,ht,hF⟩ := F.levels u hu
    refine ⟨t,ht,?_⟩
    filter_upwards [h,hF] with x hx hFx
    rw [←hx]
    exact hFx


end ReverseRogozin.Heterogeneous

#print axioms ReverseRogozin.Heterogeneous.layer_orientation

#print axioms ReverseRogozin.Heterogeneous.layer_orientation_real
