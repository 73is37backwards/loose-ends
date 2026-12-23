module
public import problems.erdos_prime_occupation.lean.NormalizedTruncation
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def truncatedCDF (X N:ℕ) (t:ℝ) : ℝ :=
  (((Icc 1 X).filter (fun n=>(partialOccupation n.primeFactors N:ℝ)/Real.sqrt N≤t)).card:ℝ)/X

theorem truncatedCDF_model_bound (hTV:KubiliusMaskTV) :
  ∃ C>0, ∀ X N:ℕ,2≤modelCutoff N → modelCutoff N≤X→∀ t:ℝ,
    |truncatedCDF X N t-modelOccupationCDF N t|≤
      C*Real.exp (-(Real.log X)/(5*Real.log (modelCutoff N))) := by
  obtain ⟨C,hC,h⟩:=hTV
  refine ⟨C,hC,fun X N hy hYX t=>?_⟩
  let E:Set (Finset ℕ):={A | (partialOccupation A N:ℝ)/Real.sqrt N≤t}
  have HH := h X (modelCutoff N) hy hYX E
  have hr (n:ℕ) : partialOccupation (n.primeFactors∩(modelCutoff N).primesLE) N = partialOccupation n.primeFactors N := modelPrimes_enough n N
  simp only [E, Set.mem_ofPred_eq, hr] at HH
  unfold truncatedCDF modelOccupationCDF modelOccupation modelPrimes
  convert HH using 1

theorem card_count_error (X B:ℕ) (f g:ℕ→ℝ) (eps t:ℝ)
    (h:∀ n∈Icc 1 X, B≤n→|f n-g n|≤eps) :
    (((Icc 1 X).filter (fun n=>g n≤t-eps)).card:ℝ)/X-(B:ℝ)/X
    ≤ (((Icc 1 X).filter (fun n=>f n≤t)).card:ℝ)/X ∧
    (((Icc 1 X).filter (fun n=>f n≤t)).card:ℝ)/X
    ≤ (((Icc 1 X).filter (fun n=>g n≤t+eps)).card:ℝ)/X+(B:ℝ)/X := by
  let A:= (Icc 1 X).filter (fun n=>g n≤t-eps)
  let F:= (Icc 1 X).filter (fun n=>f n≤t)
  let G:= (Icc 1 X).filter (fun n=>g n≤t+eps)
  have hAF : A⊆F∪range B := by
    intro n hn
    obtain ⟨hn,hg⟩:=mem_filter.mp hn
    by_cases hB:B≤n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,by
        have hh:=(abs_le.mp (h n hn hB)).2
        linarith⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have hFG : F⊆G∪range B := by
    intro n hn
    obtain ⟨hn,hf⟩:=mem_filter.mp hn
    by_cases hB:B≤n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,by
        have hh:=(abs_le.mp (h n hn hB)).1
        linarith⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have h1 : A.card≤F.card+B := (card_le_card hAF).trans (by simpa using card_union_le F (range B))
  have h2 : F.card≤G.card+B := (card_le_card hFG).trans (by simpa using card_union_le G (range B))
  have h1' : (A.card:ℝ)≤F.card+B := by exact_mod_cast h1
  have h2' : (F.card:ℝ)≤G.card+B := by exact_mod_cast h2
  change _≤(F.card:ℝ)/X ∧ (F.card:ℝ)/X≤_
  constructor
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right h2' (Nat.cast_nonneg _)

-- General squeeze where two empirical quantities have small deterministic discrepancy outside o(X) integers.
theorem transfer_cdf (N B:ℕ→ℕ)
    (hN:Tendsto N atTop atTop)
    (hB:Tendsto (fun X:ℕ=>(B X:ℝ)/X) atTop (𝓝 0))
    (hClose:∀ eps:ℝ,0<eps→∀ᶠ X:ℕ in atTop,∀ n∈Icc 1 X,B X≤n→
      |occupationNormalized n-(partialOccupation n.primeFactors (N X):ℝ)/Real.sqrt (N X)|≤eps)
    (hTV:∀ t:ℝ,Tendsto (fun X:ℕ=>truncatedCDF X (N X) t-modelOccupationCDF (N X) t)
      atTop (𝓝 0))
    (hLaw:ModelHalfNormalLaw) (hc:Continuous halfNormalCDF) : HalfNormalOccupationLaw := by
  intro t
  have htr (z:ℝ) : Tendsto (fun X:ℕ=>truncatedCDF X (N X) z) atTop (𝓝 (halfNormalCDF z)) := by
    have H := (hTV z).add ((hLaw z).comp hN)
    simpa [Function.comp_def] using H
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨δ,hδ,hNear⟩:= Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) ((halfNormalCDF t-l)/2) (by linarith)
    let e:=δ/2
    have he:0<e:=by dsimp[e];linarith
    have hdist:dist (t-e) t<δ := by rw [Real.dist_eq]; rw [show t-e-t = -e by ring, abs_neg,abs_of_pos he]; dsimp[e];linarith
    have H:=hNear hdist
    rw [Real.dist_eq,abs_lt] at H
    have hlt : l<halfNormalCDF (t-e):=by linarith
    have h := (htr (t-e)).sub hB
    rw [sub_zero] at h
    filter_upwards [(tendsto_order.mp h).1 l hlt,hClose e he] with X hX hclose
    have hh := (card_count_error X (B X) occupationNormalized
      (fun n=>(partialOccupation n.primeFactors (N X):ℝ)/Real.sqrt (N X)) e t hclose).1
    exact hX.trans_le hh
  · intro u hu
    obtain ⟨δ,hδ,hNear⟩:= Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) ((u-halfNormalCDF t)/2) (by linarith)
    let e:=δ/2
    have he:0<e:=by dsimp[e];linarith
    have hdist:dist (t+e) t<δ := by rw [Real.dist_eq,show t+e-t=e by ring,abs_of_pos he]; dsimp[e];linarith
    have H:=hNear hdist
    rw [Real.dist_eq,abs_lt] at H
    have hlt : halfNormalCDF (t+e)<u:=by linarith
    have h := (htr (t+e)).add hB
    rw [add_zero] at h
    filter_upwards [(tendsto_order.mp h).2 u hlt,hClose e he] with X hX hclose
    have hh := (card_count_error X (B X) occupationNormalized
      (fun n=>(partialOccupation n.primeFactors (N X):ℝ)/Real.sqrt (N X)) e t hclose).2
    exact hh.trans_lt hX
#print axioms truncatedCDF_model_bound
#print axioms transfer_cdf
end
end PrimeOccupation

open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def arithL (X:ℕ) : ℝ := Real.log (Real.log X)
def arithN (X:ℕ) : ℕ := ⌊arithL X-Real.sqrt (Real.sqrt (arithL X))-1⌋₊
def arithB (X:ℕ) : ℕ := ⌈Real.sqrt (X:ℝ)⌉₊

theorem arithL_atTop : Tendsto arithL atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem arithN_est : ∀ᶠ X:ℕ in atTop,
    16≤arithL X ∧ arithL X/2≤(arithN X:ℝ) ∧
    (arithN X:ℝ)+1≤arithL X-Real.sqrt (Real.sqrt (arithL X)) ∧
    arithL X-(arithN X:ℝ)≤Real.sqrt (Real.sqrt (arithL X))+2 := by
  filter_upwards [(tendsto_atTop.mp arithL_atTop) 16] with X hL
  let L:=arithL X
  have hL0:0≤L:=by dsimp[L];linarith
  have hS:0≤Real.sqrt L:=Real.sqrt_nonneg _
  have hSS:0≤Real.sqrt (Real.sqrt L):=Real.sqrt_nonneg _
  have hS4:4≤Real.sqrt L:=by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
    apply Real.sqrt_le_sqrt
    dsimp[L];linarith
  have hSS2:2≤Real.sqrt (Real.sqrt L):=by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h1:=Real.sq_sqrt hL0
  have h2:=Real.sq_sqrt hS
  have hHalf:Real.sqrt (Real.sqrt L)+2≤L/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hSS2) (show 0≤Real.sqrt (Real.sqrt L)+2 by positivity),
      mul_nonneg (sub_nonneg.mpr hS4) (show 0≤Real.sqrt L-2 by linarith)]
  have hP:0≤L-Real.sqrt (Real.sqrt L)-1 := by linarith
  have hfloor:= Nat.floor_le hP
  have hfl:=Nat.lt_floor_add_one (L-Real.sqrt (Real.sqrt L)-1)
  change 16≤L ∧ L/2≤(⌊L-Real.sqrt (Real.sqrt L)-1⌋₊:ℝ) ∧
      (⌊L-Real.sqrt (Real.sqrt L)-1⌋₊:ℝ)+1≤L-Real.sqrt (Real.sqrt L) ∧
      L-(⌊L-Real.sqrt (Real.sqrt L)-1⌋₊:ℝ)≤Real.sqrt (Real.sqrt L)+2
  refine ⟨hL,by linarith,by linarith,by linarith⟩

theorem arithN_atTop : Tendsto arithN atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [arithN_est,(tendsto_atTop.mp arithL_atTop) (2*(b:ℝ))] with X h1 h2
  exact_mod_cast (show (b:ℝ)≤arithN X by linarith [h1.2.1])

theorem arithB_small : Tendsto (fun X:ℕ=>(arithB X:ℝ)/X) atTop (𝓝 0) := by
  have hS:Tendsto (fun X:ℕ=>Real.sqrt (X:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto (fun X:ℕ=>1/Real.sqrt (X:ℝ)+1/(X:ℝ)) atTop (𝓝 (0+0)) :=
    (tendsto_const_nhds.div_atTop hS).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · exact Eventually.of_forall fun X=>by positivity
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    have hXr:0<(X:ℝ):=by exact_mod_cast hX
    have hs:0<Real.sqrt (X:ℝ):=Real.sqrt_pos.mpr hXr
    have hceil:=Nat.ceil_lt_add_one (Real.sqrt_nonneg (X:ℝ))
    rw [← show Real.sqrt (X:ℝ)/X=1/Real.sqrt (X:ℝ) by
      field_simp [hXr.ne',hs.ne']; exact Real.sq_sqrt hXr.le]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hceil.le hXr.le

theorem arithClose (eps:ℝ) (he:0<eps) :
    ∀ᶠ X:ℕ in atTop, ∀ n∈Icc 1 X, arithB X≤n→
    |occupationNormalized n-(partialOccupation n.primeFactors (arithN X):ℝ)/Real.sqrt (arithN X)|≤eps := by
  have hS : Tendsto (fun X=>Real.sqrt (Real.sqrt (arithL X))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp arithL_atTop)
  filter_upwards [arithN_est,(tendsto_atTop.mp hS) (max 2 (8/eps)),eventually_ge_atTop (4:ℕ)] with X hEst hS X4
  intro n hn hBn
  have hnX: n≤X := (mem_Icc.mp hn).2
  have hsqrtN: Real.sqrt (X:ℝ)≤n := (Nat.le_ceil _).trans (by exact_mod_cast hBn)
  have hX: (4:ℝ)≤X := by exact_mod_cast X4
  have hxpos:0<(X:ℝ):=by linarith
  have hsqrt2: (2:ℝ)≤Real.sqrt (X:ℝ):=by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hn2:2≤n:=by exact_mod_cast hsqrt2.trans hsqrtN
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hnl:0<Real.log n:=Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hlogn:Real.log (Real.log n)≤arithL X :=
    Real.log_le_log hnl (Real.log_le_log hnp (by exact_mod_cast hnX))
  have hloglo:arithL X-Real.log 2≤Real.log (Real.log n) := by
    have hl := Real.log_le_log (Real.sqrt_pos.mpr hxpos) hsqrtN
    rw [Real.log_sqrt hxpos.le] at hl
    have hlogX:0<Real.log X:=Real.log_pos (by linarith)
    have H:=Real.log_le_log (show 0<Real.log X/2 by positivity) hl
    rw [Real.log_div hlogX.ne' (by norm_num : (2:ℝ)≠0)] at H
    exact H
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hSr:2≤Real.sqrt (Real.sqrt (arithL X)):=le_trans (le_max_left _ _) hS
  have hNlog:(arithN X:ℝ)≤Real.log (Real.log n):=by linarith [hEst.2.2.1]
  have hNpos:0<arithN X:=by
    have : (0:ℝ)<arithN X:=by linarith [hEst.1,hEst.2.1]
    exact_mod_cast this
  have H := normalized_truncation n (arithN X) (arithL X) hn2 hNpos hNlog hlogn
  apply H.trans
  have hrootN:0<Real.sqrt (arithN X:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  have hh : Real.sqrt (arithL X) ≤ 2*Real.sqrt (arithN X:ℝ) := by
    have hA:=Real.sq_sqrt (show 0≤arithL X by linarith [hEst.1])
    have hB:=Real.sq_sqrt (Nat.cast_nonneg (arithN X))
    nlinarith [hEst.2.1,Real.sqrt_nonneg (arithL X)]
  have hS2:=Real.sq_sqrt (Real.sqrt_nonneg (arithL X))
  have heS:(8/eps)≤Real.sqrt (Real.sqrt (arithL X)) := (le_max_right _ _).trans hS
  have heS':8≤eps*Real.sqrt (Real.sqrt (arithL X)):=by
    have :=(div_le_iff₀ he).mp heS
    linarith
  rw [div_le_iff₀ hrootN]
  have hM := mul_le_mul_of_nonneg_left hh he.le
  have hM2 := mul_le_mul_of_nonneg_right heS' (Real.sqrt_nonneg (Real.sqrt (arithL X)))
  nlinarith [hEst.2.2.2, hSr]

theorem arithModelCutoff : ∀ᶠ X:ℕ in atTop,
    2≤modelCutoff (arithN X) ∧ modelCutoff (arithN X)≤X ∧
    Real.exp (Real.sqrt (Real.sqrt (arithL X)))/5 ≤
    Real.log X/(5*Real.log (modelCutoff (arithN X))) := by
  filter_upwards [arithN_est,eventually_ge_atTop (4:ℕ)] with X hEst hX
  let N:=arithN X
  let y:=modelCutoff N
  let L:=arithL X
  let S:=Real.sqrt (Real.sqrt L)
  have hy2:2≤y := by
    unfold y modelCutoff
    apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    have H := Real.add_one_le_exp (Real.exp ((N:ℝ)+1))
    have HH := Real.add_one_le_exp ((N:ℝ)+1)
    norm_num; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hXr:0<(X:ℝ):=by exact_mod_cast (show 0<X by omega)
  have hlogX:0<Real.log X:=Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hExpL : Real.exp L=Real.log X:=Real.exp_log hlogX
  have hExpExpL : Real.exp (Real.exp L)=(X:ℝ):=by rw [hExpL,Real.exp_log hXr]
  have hyR:(y:ℝ)≤Real.exp (Real.exp ((N:ℝ)+1)) := Nat.floor_le (Real.exp_pos _).le
  have hN : (N:ℝ)+1≤L-S := hEst.2.2.1
  have hyX : (y:ℝ)≤X := by
    rw [← hExpExpL]
    exact hyR.trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (hN.trans (sub_le_self _ (Real.sqrt_nonneg _)))))
  have hyPos:0<(y:ℝ):=by exact_mod_cast (show 0<y by omega)
  have hly:0<Real.log y:=Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hylog:Real.log y≤Real.exp ((N:ℝ)+1):=(Real.log_le_iff_le_exp hyPos).mpr hyR
  refine ⟨hy2,by exact_mod_cast hyX,?_⟩
  rw [le_div_iff₀ (by positivity : 0<5*Real.log y),hExpL.symm]
  calc
    Real.exp S/5*(5*Real.log y) = Real.exp S*Real.log y := by ring
    _ ≤ Real.exp S*Real.exp ((N:ℝ)+1) := mul_le_mul_of_nonneg_left hylog (Real.exp_nonneg _)
    _ = Real.exp (S+((N:ℝ)+1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)

theorem arithTVbound_zero (C:ℝ) :
    Tendsto (fun X:ℕ=> C * Real.exp (-(Real.log X)/(5*Real.log (modelCutoff (arithN X)))))
      atTop (𝓝 0) := by
  have H := (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp arithL_atTop)))
  have H5 : Tendsto (fun X:ℕ=>Real.exp (Real.sqrt (Real.sqrt (arithL X)))/5)
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(tendsto_atTop.mp H) (5*b)] with X hX
    change b≤Real.exp (Real.sqrt (Real.sqrt (arithL X)))/5
    change 5*b≤Real.exp (Real.sqrt (Real.sqrt (arithL X))) at hX
    linarith
  have Hratio : Tendsto (fun X:ℕ=>Real.log X/(5*Real.log (modelCutoff (arithN X)))) atTop atTop :=
    tendsto_atTop_mono' _ (arithModelCutoff.mono fun _ h=>h.2.2) H5
  have Hneg := tendsto_neg_atTop_atBot.comp Hratio
  have Hexp := Real.tendsto_exp_atBot.comp Hneg
  have HH := Hexp.const_mul C
  rw [mul_zero] at HH
  convert HH using 1
  funext X
  simp [Function.comp_def,neg_div]

#print axioms arithModelCutoff
#print axioms arithTVbound_zero
#print axioms arithClose
#print axioms arithN_est
#print axioms arithN_atTop
#print axioms arithB_small
end
end PrimeOccupation

open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

theorem cdfContinuousAtomless (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hno:∀ z,μ {z}=0) : Continuous (cdf μ : ℝ→ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have H := (cdf μ).measure_singleton z
  rw [measure_cdf μ,hno z] at H
  have hleft := (cdf μ).mono.leftLim_le (le_rfl : z≤z)
  have he := ENNReal.ofReal_eq_zero.mp H.symm
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq]
  linarith

theorem halfNormalCDF_continuous : Continuous halfNormalCDF := by
  let μ:Measure ℝ:=gaussianReal 0 1
  let ν:Measure ℝ:=μ.map abs
  have hm:Measurable (abs:ℝ→ℝ):=continuous_abs.measurable
  have : IsProbabilityMeasure μ := by dsimp[μ]; infer_instance
  have : IsProbabilityMeasure ν := by dsimp[ν]; infer_instance
  have hno (z:ℝ) : μ {z}=0 := gaussianReal_absolutelyContinuous 0 (by norm_num : (1:NNReal)≠0) (by simp)
  have hnoν (z:ℝ) : ν {z}=0 := by
    change μ.map abs {z}=0
    rw [Measure.map_apply hm (measurableSet_singleton z)]
    apply measure_mono_null (t:={z}∪{-z})
    · intro x hx
      change |x|=z at hx
      by_cases h:0≤x
      · rw [abs_of_nonneg h] at hx
        simp [hx]
      · rw [abs_of_neg (lt_of_not_ge h)] at hx
        exact Set.mem_union_right _ (by simp; linarith)
    · apply le_antisymm
      · calc
          _ ≤ μ {z}+μ {-z}:=measure_union_le _ _
          _ = 0 := by rw [hno,hno,add_zero]
      · exact zero_le
  have H := cdfContinuousAtomless ν hnoν
  have he : halfNormalCDF = fun z=>cdf ν z := by
    funext z
    rw [cdf_eq_real,halfNormalCDF,measureReal_def,measureReal_def]
    congr 1
    change μ {x:ℝ | |x|≤z}=μ.map abs (Set.Iic z)
    rw [Measure.map_apply hm measurableSet_Iic]
    rfl
  rw [he]
  exact H

#print axioms halfNormalCDF_continuous
end
end PrimeOccupation

open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

theorem arithTV (hTV:KubiliusMaskTV) (t:ℝ) :
    Tendsto (fun X:ℕ=>truncatedCDF X (arithN X) t-modelOccupationCDF (arithN X) t) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩:=truncatedCDF_model_bound hTV
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (arithTVbound_zero C)
  · exact Eventually.of_forall fun _=>norm_nonneg _
  · filter_upwards [arithModelCutoff] with X hX
    rw [Real.norm_eq_abs]
    exact h X (arithN X) hX.1 hX.2.1 t

/-- Arithmetic transfer of the independent-prime model's half-normal law to the literal
Erdős statistic via the published Kubilius total variation bound. -/
theorem halfNormalOccupation_of_model (hTV:KubiliusMaskTV) (hLaw:ModelHalfNormalLaw) :
    HalfNormalOccupationLaw :=
  transfer_cdf arithN arithB arithN_atTop arithB_small arithClose (arithTV hTV)
    hLaw halfNormalCDF_continuous
#print axioms halfNormalOccupation_of_model
end
end PrimeOccupation

