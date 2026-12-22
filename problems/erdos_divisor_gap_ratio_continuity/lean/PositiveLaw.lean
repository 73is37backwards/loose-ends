module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Main

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
namespace GapRatio
noncomputable section
open Occupancy

theorem dyadic_bin_length_bound (T:Finset ℝ) (hT:∀ a∈T,0≤a) :
    ((phaseBins T 0).card:ℝ)≤2*length 1 T := by
  classical
  let B:=phaseBins T 0
  let f : ℕ→Set ℝ := fun i=>Ico (i:ℝ) ((i:ℝ)+1)
  have hdis : PairwiseDisjoint (B:Set ℕ) f := by
    intro i hi j hj hij
    change Disjoint (Ico (i:ℝ) ((i:ℝ)+1)) (Ico (j:ℝ) ((j:ℝ)+1))
    rw [Set.disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast h
      linarith [hx.2,hy.1]
    · have h' : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast h
      linarith [hy.2,hx.1]
  have hmeasure : volume.real (⋃ i∈B,f i)=(B.card:ℝ) := by
    rw [measureReal_biUnion_finset hdis (fun _ _=>measurableSet_Ico)
      (fun i _=>by dsimp [f]; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
    have hi (i:ℕ) : volume.real (f i)=1 := by
      dsimp [f]
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    simp [hi]
  have hsub : (⋃ i∈B,f i)⊆cover 1 T ∪ shift (cover 1 T) (-1) := by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨hiB,hxi⟩:=mem_iUnion.mp hi
    obtain ⟨a,ha,hai⟩:=mem_image.mp hiB
    simp only [add_zero] at hai
    obtain ⟨hal,hau⟩:=(Nat.floor_eq_iff (hT a ha)).mp hai
    change (i:ℝ)≤x ∧ x<(i:ℝ)+1 at hxi
    by_cases h : a≤x
    · exact Or.inl (cover_mem.mpr ⟨a,ha,h,by linarith [hxi.2]⟩)
    · apply Or.inr
      change x-(-1)∈cover 1 T
      exact cover_mem.mpr ⟨a,ha,by linarith [hxi.1,hau],by linarith⟩
  have hb : volume (shift (cover 1 T) (-1))≠⊤ := by
    rw [show shift (cover 1 T) (-1)=cover 1 (T.image (fun a=>a+(-1))) from (cover_image_shift 1 (-1) T).symm]
    exact cover_finite _ _
  have hfin : volume (cover 1 T ∪ shift (cover 1 T) (-1))≠⊤ :=
    (measure_union_lt_top (lt_top_iff_ne_top.mpr (cover_finite _ _)) (lt_top_iff_ne_top.mpr hb)).ne
  calc
    _ = volume.real (⋃ i∈B,f i) := hmeasure.symm
    _ ≤ volume.real (cover 1 T ∪ shift (cover 1 T) (-1)) := measureReal_mono hsub hfin
    _ ≤ volume.real (cover 1 T)+volume.real (shift (cover 1 T) (-1)) := measureReal_union_le _ _
    _ = _ := by rw [shift_length]; unfold length; ring

theorem upperDyadic_le_occupancy (n:ℕ) :
    upperDyadicRatio n≤2*occupancy n := by
  have HT : ∀ a∈divisorCenters n,0≤a := by
    intro a ha
    obtain ⟨d,hd,rfl⟩:=mem_image.mp ha
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_mem_divisors hd)
  have H:=dyadic_bin_length_bound (divisorCenters n) HT
  unfold upperDyadicRatio occupancy
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right H (by positivity)

/-- The old Hall–Tenenbaum small-ratio estimate directly excludes zero
for any limiting law whose arithmetic statistic dominates a positive
constant times the dyadic count. No shifted-ratio theorem is required. -/
theorem cdf_zero_of_dyadic_lower (Q:ℕ→ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hLaw:BoundedLipLaw Q μ) (c:ℝ) (hc:0<c)
    (hCompare:∀ n:ℕ,0<n → c*upperDyadicRatio n≤Q n)
    (hSmall:SmallRatioBound upperDyadicRatio) :
    cdf μ 0=0 := by
  obtain ⟨C,hC,hSmall⟩:=hSmall
  have hbound : ∀ ε:ℝ,0<ε→ε≤1→cdf μ 0≤C*ε*Real.log (2/ε) := by
    intro ε hε hε1
    have hcε : 0<c*ε := mul_pos hc hε
    have hlow : cdf μ 0≤∫ x,ramp (c*ε) (c*ε) x ∂μ := by
      simpa only [sub_self] using ramp_integral_lower μ (c*ε) hcε
    have hconv := hLaw (ramp (c*ε) (c*ε)) (c*ε)⁻¹ 1 (inv_nonneg.mpr hcε.le) (by norm_num)
      (ramp_Lip hcε _) (ramp_abs_bound _ _)
    have H : ∀ δ:ℝ,0<δ→(∫ x,ramp (c*ε) (c*ε) x ∂μ)≤C*ε*Real.log (2/ε)+δ := by
      intro δ hδ
      apply le_of_tendsto hconv
      filter_upwards [hSmall ε hε hε1 δ hδ] with N hN
      refine ( ?_ : naturalAverage (ramp (c*ε) (c*ε)∘Q) N≤distributionCount upperDyadicRatio ε N).trans hN
      rw [←naturalAverage_indicator]
      unfold naturalAverage
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro n hn
      have hn' : 0<n := by have :=(mem_Icc.mp hn).1;omega
      change ramp (c*ε) (c*ε) (Q n) ≤ cdfIndicator ε (upperDyadicRatio n)
      by_cases h:upperDyadicRatio n≤ε
      · simpa [cdfIndicator,h] using ramp_le_one (c*ε) (c*ε) (Q n)
      · have hb : c*ε≤Q n := (mul_le_mul_of_nonneg_left (le_of_not_ge h) hc.le).trans (hCompare n hn')
        simp [cdfIndicator,h,ramp_eq_zero hcε hb]
    exact hlow.trans (le_of_forall_pos_le_add H)
  let ε (n:ℕ) : ℝ := 1/((n:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n=>C*ε n*Real.log (2/ε n)) atTop (𝓝 0) := by
    have H : Continuous (fun x:ℝ=>C*(x*Real.log 2-x*Real.log x)) := by
      exact continuous_const.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)
    have HH := H.continuousAt.tendsto.comp he
    simp only [zero_mul,sub_self,mul_zero] at HH
    apply HH.congr'
    exact Eventually.of_forall (fun n=>by
      have hεn : 0<ε n := by dsimp [ε];positivity
      change C*(ε n*Real.log 2-ε n*Real.log (ε n))=C*ε n*Real.log (2/ε n)
      rw [Real.log_div (by norm_num) hεn.ne']
      ring)
  have hn : cdf μ 0≤0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds hl (fun n=>hbound (ε n) (by dsimp [ε];positivity)
      (by dsimp [ε];apply (div_le_one (by positivity)).mpr;linarith))
  exact le_antisymm hn (cdf_nonneg μ 0)

end
end GapRatio

#print axioms GapRatio.upperDyadic_le_occupancy
#print axioms GapRatio.cdf_zero_of_dyadic_lower

