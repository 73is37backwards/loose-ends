module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
@[expose] public section
open scoped BigOperators Topology Classical
open Finset Filter MeasureTheory
namespace AleskerMoment
noncomputable section

/-- Fiber endpoints for a compact convex set in the product coordinate model.
The zero extension outside the compact projection makes both endpoints Borel. -/
theorem compact_convex_fiber_endpoints
    (C : Set (ℝ × Vec 2)) (hc : IsCompact C) (hv : Convex ℝ C) :
    ∃ (D : Set (Vec 2)) (a b : Vec 2 → ℝ),
      D = Prod.snd '' C ∧ IsCompact D ∧ Measurable a ∧ Measurable b ∧
      (∀ y ∈ D, a y ≤ b y) ∧
      (∀ y, {t : ℝ | (t,y) ∈ C} = if y ∈ D then Set.Icc (a y) (b y) else ∅) ∧
      (∀ k : ℕ, Integrable (fun y=>a y ^ k) (volume.restrict D)) ∧
      (∀ k : ℕ, Integrable (fun y=>b y ^ k) (volume.restrict D)) := by
  classical
  let D := Prod.snd '' C
  let F : Vec 2 → Set ℝ := fun y => {t | (t,y) ∈ C}
  let a : Vec 2 → ℝ := fun y=>if y∈D then sInf (F y) else 0
  let b : Vec 2 → ℝ := fun y=>if y∈D then sSup (F y) else 0
  have hd : IsCompact D := hc.image continuous_snd
  have hfImage (y : Vec 2) : F y = Prod.fst '' (C ∩ Prod.snd ⁻¹' {y}) := by
    ext t
    constructor
    · intro ht
      exact ⟨(t,y), ⟨ht,rfl⟩,rfl⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change v=y at hv
      subst v
      exact hu
  have hf (y : Vec 2) : IsCompact (F y) := by
    rw [hfImage]
    exact (hc.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have hn (y : Vec 2) : (F y).Nonempty ↔ y∈D := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨(t,y),ht,rfl⟩
    · rintro ⟨⟨t,v⟩,ht,rfl⟩
      exact ⟨t,ht⟩
  have hcv (y : Vec 2) : Convex ℝ (F y) := by
    intro t ht u hu α β hα hβ hab
    have ht' : (t,y)∈C := ht
    have hu' : (u,y)∈C := hu
    have H := hv ht' hu' hα hβ hab
    have h : α • (t,y) + β • (u,y) = (α • t + β • u,y) := by
      apply Prod.ext
      · rfl
      · change α • y + β • y = y
        rw [←add_smul,hab,one_smul]
    rw [h] at H
    exact H
  have hshape (y : Vec 2) (hy : y∈D) : F y = Set.Icc (a y) (b y) := by
    simpa [a,b,hy] using eq_Icc_csInf_csSup_of_connected_bdd_closed
      ((hcv y).isConnected ((hn y).mpr hy)) (hf y).bddBelow (hf y).bddAbove (hf y).isClosed
  have ha (y : Vec 2) (hy : y∈D) : a y∈F y := by
    simpa [a,hy] using (hf y).sInf_mem ((hn y).mpr hy)
  have hb (y : Vec 2) (hy : y∈D) : b y∈F y := by
    simpa [b,hy] using (hf y).sSup_mem ((hn y).mpr hy)
  have hle (y : Vec 2) (hy : y∈D) : a y≤b y := by
    have H:=ha y hy
    rw [hshape y hy] at H
    exact H.2
  have hale (c : ℝ) : a ⁻¹' Set.Iic c =
      (Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Iic c)) ∪
        (if 0≤c then Dᶜ else ∅) := by
    ext y
    by_cases hy:y∈D
    · change a y≤c ↔ y∈Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Iic c) ∨
          y∈(if 0≤c then Dᶜ else ∅)
      constructor
      · intro hh
        exact Or.inl ⟨(a y,y),⟨ha y hy,hh⟩,rfl⟩
      · rintro (⟨⟨t,v⟩,⟨ht,htc⟩,rfl⟩|hh)
        · have H:t∈F v:=ht
          rw [hshape v hy] at H
          exact H.1.trans htc
        · split_ifs at hh <;> simp_all
    · have hnot : y∉Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Iic c) := by
        rintro ⟨z,hz,rfl⟩
        exact hy ⟨z,hz.1,rfl⟩
      change a y≤c ↔ y∈Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Iic c) ∨
          y∈(if 0≤c then Dᶜ else ∅)
      by_cases h0:0≤c <;> simp [a,hy,hnot,h0]
  have hbge (c : ℝ) : b ⁻¹' Set.Ici c =
      (Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Ici c)) ∪
        (if c≤0 then Dᶜ else ∅) := by
    ext y
    by_cases hy:y∈D
    · change c≤b y ↔ y∈Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Ici c) ∨
          y∈(if c≤0 then Dᶜ else ∅)
      constructor
      · intro hh
        exact Or.inl ⟨(b y,y),⟨hb y hy,hh⟩,rfl⟩
      · rintro (⟨⟨t,v⟩,⟨ht,htc⟩,rfl⟩|hh)
        · have H:t∈F v:=ht
          rw [hshape v hy] at H
          exact htc.trans H.2
        · split_ifs at hh <;> simp_all
    · have hnot : y∉Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Ici c) := by
        rintro ⟨z,hz,rfl⟩
        exact hy ⟨z,hz.1,rfl⟩
      change c≤b y ↔ y∈Prod.snd '' (C ∩ Prod.fst ⁻¹' Set.Ici c) ∨
          y∈(if c≤0 then Dᶜ else ∅)
      by_cases h0:c≤0 <;> simp [b,hy,hnot,h0]
  have ham : Measurable a := by
    apply measurable_of_Iic
    intro c
    rw [hale]
    apply MeasurableSet.union
      ((hc.inter_right (isClosed_Iic.preimage continuous_fst)).image continuous_snd).measurableSet
    split_ifs <;> simp [hd.measurableSet.compl]
  have hbm : Measurable b := by
    apply measurable_of_Ici
    intro c
    rw [hbge]
    apply MeasurableSet.union
      ((hc.inter_right (isClosed_Ici.preimage continuous_fst)).image continuous_snd).measurableSet
    split_ifs <;> simp [hd.measurableSet.compl]
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp (hc.image continuous_fst).isBounded
  have hbound : ∀ y∈D, ‖a y‖≤B ∧ ‖b y‖≤B := by
    intro y hy
    exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hB ⟨(a y,y),ha y hy,rfl⟩,
      by simpa [Metric.mem_closedBall,dist_zero_right] using hB ⟨(b y,y),hb y hy,rfl⟩⟩
  let : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hd.measure_lt_top⟩
  refine ⟨D,a,b,rfl,hd,ham,hbm,hle,?_,?_,?_⟩
  · intro y
    by_cases hy:y∈D
    · simpa [hy] using hshape y hy
    · rw [ite_eq_right hy,Set.eq_empty_iff_forall_notMem]
      intro t ht
      exact hy ((hn y).mp ⟨t,ht⟩)
  · intro k
    apply Integrable.of_bound (ham.pow_const k).aestronglyMeasurable ((max B 0)^k)
    filter_upwards [ae_restrict_mem hd.measurableSet] with y hy
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hbound y hy).1.trans (le_max_left _ _)) _
  · intro k
    apply Integrable.of_bound (hbm.pow_const k).aestronglyMeasurable ((max B 0)^k)
    filter_upwards [ae_restrict_mem hd.measurableSet] with y hy
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hbound y hy).2.trans (le_max_left _ _)) _


/-- Fubini for any compact set having an interval fiber on a measurable projection. -/
theorem interval_fibers_integral
    (C : Set (ℝ × Vec 2)) (hc : IsCompact C)
    (D : Set (Vec 2)) (hD : MeasurableSet D)
    (a b : Vec 2 → ℝ) (hab : ∀ y∈D, a y≤b y)
    (hshape : ∀ y, {t : ℝ | (t,y) ∈ C} =
      if y ∈ D then Set.Icc (a y) (b y) else ∅)
    (q : ℕ) :
    (∫ z in C,z.1^(2*q)) =
      ∫ y,(b y^(2*q+1)-a y^(2*q+1))/(2*(q:ℝ)+1) ∂volume.restrict D := by
  classical
  let g : ℝ × Vec 2 → ℝ := fun z=>z.1^(2*q)
  have hg : Continuous g := by fun_prop
  have hint : Integrable (C.indicator g) volume :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (hg.continuousOn.integrableOn_compact hc)
  change (∫ z in C,g z) = _
  rw [←integral_indicator hc.measurableSet]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  rw [←integral_indicator hD]
  apply integral_congr_ae
  filter_upwards with y
  have hi : (fun t:ℝ=>C.indicator g (t,y)) =
      ({t : ℝ | (t,y)∈C}).indicator (fun t=>t^(2*q)) := by
    funext t
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,g]
  rw [hi,hshape]
  by_cases hy:y∈D
  · rw [ite_eq_left hy,Set.indicator_of_mem hy,integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hab y hy),
      integral_pow]
    push_cast; ring
  · simp [hy]

private theorem extrusion_weightedSum_coeff {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) (z : Vec d) :
    z ∈ weightedSum (fun i=>centeredSegment (U i)) x ↔
    ∃ t : Fin m → ℝ, (∀ i, -1 ≤ t i ∧ t i ≤ 1) ∧
      z = ∑ i, (x i*t i) • U i := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose t ht ht' hEq using hv
    refine ⟨t,fun i=>⟨ht i,ht' i⟩,?_⟩
    apply sum_congr rfl
    intro i hi
    rw [hEq i,smul_smul]
  · rintro ⟨t,ht,rfl⟩
    refine ⟨fun i=>t i • U i,fun i=>⟨t i,(ht i).1,(ht i).2,rfl⟩,?_⟩
    simp_rw [smul_smul]

private theorem extrusion_weightedSum_compact {d m : ℕ} (U : Fin m → Vec d)
    (x : Fin m → ℝ) : IsCompact (weightedSum (fun i=>centeredSegment (U i)) x) := by
  let C : Set (Fin m→ℝ) := Set.univ.pi (fun _=>Set.Icc (-1:ℝ) 1)
  let f : (Fin m→ℝ) → Vec d := fun t=>∑ i,(x i*t i) • U i
  have he : weightedSum (fun i=>centeredSegment (U i)) x = f '' C := by
    ext z
    rw [extrusion_weightedSum_coeff]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i _=>ht i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i=>ht i (Set.mem_univ _),rfl⟩
  rw [he]
  exact (isCompact_univ_pi (fun _ : Fin m=>isCompact_Icc)).image (by fun_prop)


private def splitMap : Vec 3 →ₗ[ℝ] ℝ × Vec 2 where
  toFun z := (z 0,fun j=>z j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem splitMap_continuous : Continuous splitMap := by
  change Continuous (fun z:Vec 3 => (z 0,fun j:Fin 2=>z j.succ))
  fun_prop

private theorem extrusion_weightedSum_convex {m : ℕ} (U : Fin m → Vec 3)
    (x : Fin m → ℝ) : Convex ℝ (weightedSum (fun i=>centeredSegment (U i)) x) := by
  let C : Set (Fin m→ℝ) := Set.univ.pi (fun _=>Set.Icc (-1:ℝ) 1)
  let f : (Fin m→ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := fun t=>∑ i,(x i*t i) • U i
      map_add' := by
        intro a b
        change (∑ i,(x i*(a i+b i)) • U i) = (∑ i,(x i*a i) • U i)+(∑ i,(x i*b i) • U i)
        simp only [mul_add,add_smul,sum_add_distrib]
      map_smul' := by
        intro a b
        change (∑ i,(x i*(a*b i)) • U i) = a • ∑ i,(x i*b i) • U i
        rw [Finset.smul_sum]
        apply sum_congr rfl
        intro i _
        rw [smul_smul]
        congr 1
        ring }
  have he : weightedSum (fun i=>centeredSegment (U i)) x = f '' C := by
    ext z
    rw [extrusion_weightedSum_coeff]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i _=>ht i,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,fun i=>ht i (Set.mem_univ _),rfl⟩
  rw [he]
  exact (show Convex ℝ C from convex_pi (fun {_} _=>convex_Icc (-1:ℝ) 1)).linear_image f

private def longitudinalE : Vec 3 := ![1,0,0]

private theorem splitMap_e1 : splitMap longitudinalE = (1,0) := by
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j <;> rfl

private theorem extruded_mem {m:ℕ} (U:Fin m→Vec 3) (x:Fin m→ℝ) (s:ℝ) (hs:0≤s)
    (t:ℝ) (y:Vec 2) :
    (t,y) ∈ splitMap '' weightedSum (fun i=>centeredSegment (Fin.cons (α := fun _=>Vec 3) longitudinalE U i)) (Fin.cons (α := fun _=>ℝ) s x) ↔
      ∃ u:ℝ, (u,y) ∈ splitMap '' weightedSum (fun i=>centeredSegment (U i)) x ∧
        t-u ∈ Set.Icc (-s) s := by
  constructor
  · rintro ⟨z,hz,hxy⟩
    obtain ⟨v,hv,rfl⟩ := (extrusion_weightedSum_coeff _ _ _).mp hz
    let w : Vec 3 := ∑ i,(x i*v i.succ) • U i
    have H : splitMap (∑ i, ((Fin.cons (α := fun _=>ℝ) s x) i*v i) • Fin.cons (α := fun _=>Vec 3) longitudinalE U i)
        = (s*v 0,0)+splitMap w := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [map_add,map_smul,splitMap_e1]
      simp [w,smul_eq_mul]
    rw [H] at hxy
    refine ⟨(splitMap w).1,⟨w,(extrusion_weightedSum_coeff _ _ _).mpr ⟨fun i=>v i.succ,fun i=>hv i.succ,rfl⟩,?_⟩,?_⟩
    · exact Prod.ext rfl (by simpa using congrArg Prod.snd hxy)
    · have hhead := congrArg Prod.fst hxy
      change s*v 0+(splitMap w).1=t at hhead
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left (hv 0).1 hs]
      · nlinarith [mul_le_mul_of_nonneg_left (hv 0).2 hs]
  · rintro ⟨u,⟨w,hw,hxy⟩,ht⟩
    obtain ⟨v,hv,rfl⟩ := (extrusion_weightedSum_coeff _ _ _).mp hw
    let a:ℝ := if s=0 then 0 else (t-u)/s
    have ha:-1≤a ∧ a≤1 := by
      dsimp [a]
      split_ifs with h
      · norm_num
      · have hs':0<s:=lt_of_le_of_ne hs (Ne.symm h)
        exact ⟨(le_div_iff₀ hs').mpr (by linarith [ht.1]),(div_le_iff₀ hs').mpr (by linarith [ht.2])⟩
    have hea:s*a=t-u := by
      dsimp [a]
      split_ifs with h
      · subst s; linarith [ht.1,ht.2]
      · field_simp [h]
    let z:=∑ i, ((Fin.cons (α := fun _=>ℝ) s x) i*(Fin.cons (α := fun _=>ℝ) a v) i) • Fin.cons (α := fun _=>Vec 3) longitudinalE U i
    refine ⟨z,(extrusion_weightedSum_coeff _ _ _).mpr ⟨Fin.cons (α := fun _=>ℝ) a v,?_,rfl⟩,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa using ha
      · simpa using hv j
    · unfold z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [map_add,map_smul,splitMap_e1,hxy]
      apply Prod.ext
      · change s*a*1+u=t
        linarith
      · change (s*a) • (0:Vec 2)+y=y
        rw [smul_zero,zero_add]

private theorem split_integral (K:Set (Vec 3)) (hK:IsCompact K) (q:ℕ) :
    (∫ z in K,directionalWeight longitudinalE q z) =
      ∫ z in splitMap '' K,z.1^(2*q) := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3=>ℝ) 0
  have he:MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have hC:IsCompact (splitMap '' K):=hK.image splitMap_continuous
  have heq : ∀ z:Vec 3,e z=splitMap z := by intro z; rfl
  have hid : (fun z=> (splitMap '' K).indicator (fun z:ℝ×Vec 2=>z.1^(2*q)) (e z)) =
       K.indicator (directionalWeight longitudinalE q) := by
    funext z
    have hmem : e z∈splitMap '' K ↔ z∈K := by
      constructor
      · rintro ⟨w,hw,hwe⟩
        have h : e w=e z := by rw [heq w,hwe]
        rwa [e.injective h] at hw
      · intro hz
        exact ⟨z,hz,(heq z).symm⟩
    rw [Set.indicator_apply,Set.indicator_apply,hmem]
    split
    · simp [heq,splitMap,directionalWeight,longitudinalE,Fin.sum_univ_three]
    · rfl
  rw [←integral_indicator hK.measurableSet,←hid,he.integral_comp',integral_indicator hC.measurableSet]

/-- Longitudinal extrusion over a zonotope, with no geometric premise. -/
theorem extrusion_fubini_geometry (m q:ℕ) (U:Fin m→Vec 3) (x:Fin m→ℝ) :
    ∃ (μ : Measure (Vec 2)) (a b : Vec 2 → ℝ),
      (∀ k≤2*q+1,Integrable (fun y=>a y^k) μ) ∧
      (∀ k≤2*q+1,Integrable (fun y=>b y^k) μ) ∧
      (∫ z in weightedSum (fun i=>centeredSegment (U i)) x,
        directionalWeight ![1,0,0] 2 z) =
        (∫ y,(b y^5-a y^5)/5 ∂μ) ∧
      ∀ s:ℝ,0≤s →
        (∫ z in weightedSum (fun i=>centeredSegment (Fin.cons (α := fun _=>Vec 3) ![1,0,0] U i)) (Fin.cons (α := fun _=>ℝ) s x),
          directionalWeight ![1,0,0] q z) =
          (∫ y,((b y+s)^(2*q+1)-(a y-s)^(2*q+1))/(2*(q:ℝ)+1) ∂μ) := by
  classical
  let K:=weightedSum (fun i=>centeredSegment (U i)) x
  let C:=splitMap '' K
  have hK:IsCompact K:=extrusion_weightedSum_compact U x
  have hC:IsCompact C:=hK.image splitMap_continuous
  have hv : Convex ℝ C := (extrusion_weightedSum_convex U x).linear_image splitMap
  obtain ⟨D,a,b,hD,hDc,ham,hbm,hle,hshape,hap,hbp⟩:=
    compact_convex_fiber_endpoints C hC hv
  refine ⟨volume.restrict D,a,b,fun k _=>hap k,fun k _=>hbp k,?_,?_⟩
  · change (∫ z in K,directionalWeight longitudinalE 2 z)=_
    rw [split_integral K hK]
    have H := interval_fibers_integral C hC D hDc.measurableSet a b hle hshape 2
    norm_num at H ⊢
    exact H
  · intro s hs
    let L:=weightedSum (fun i=>centeredSegment (Fin.cons (α := fun _=>Vec 3) longitudinalE U i)) (Fin.cons (α := fun _=>ℝ) s x)
    let T:=splitMap '' L
    have hL:IsCompact L:=extrusion_weightedSum_compact _ _
    have hT:IsCompact T:=hL.image splitMap_continuous
    have hshape' (y:Vec 2) : {t : ℝ | (t,y)∈T} =
      if y∈D then Set.Icc (a y-s) (b y+s) else ∅ := by
      ext t
      change (t,y)∈T ↔ _
      rw [extruded_mem U x s hs]
      by_cases hy:y∈D
      · rw [ite_eq_left hy]
        constructor
        · rintro ⟨u,hu,ht⟩
          have H:u∈{u:ℝ|(u,y)∈C}:=hu
          rw [hshape y,ite_eq_left hy] at H
          exact ⟨by linarith [H.1,ht.1],by linarith [H.2,ht.2]⟩
        · intro ht
          let u:=max (a y) (t-s)
          have hu:u∈Set.Icc (a y) (b y):=
            ⟨le_max_left _ _,max_le (hle y hy) (by linarith [ht.2])⟩
          refine ⟨u,?_,?_,?_⟩
          · change u∈{u:ℝ|(u,y)∈C}
            rw [hshape y,ite_eq_left hy]
            exact hu
          · have H:u≤t+s:=max_le (by linarith [ht.1]) (by linarith)
            linarith
          · have H:t-s≤u:=le_max_right _ _
            linarith
      · rw [ite_eq_right hy]
        constructor
        · rintro ⟨u,hu,_⟩
          have H:u∈{u:ℝ|(u,y)∈C}:=hu
          rw [hshape y,ite_eq_right hy] at H
          exact H
        · exact False.elim
    change (∫ z in L,directionalWeight longitudinalE q z)=_
    rw [split_integral L hL]
    exact interval_fibers_integral T hT D hDc.measurableSet
      (fun y=>a y-s) (fun y=>b y+s) (fun y hy=>by linarith [hle y hy]) hshape' q

#print axioms compact_convex_fiber_endpoints
#print axioms interval_fibers_integral
#print axioms extrusion_fubini_geometry

end
end AleskerMoment
