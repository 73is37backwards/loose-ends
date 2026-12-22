module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory Set Finset
namespace Occupancy
noncomputable section

def rightCover (T : Finset ℝ) : Set ℝ := ⋃ a ∈ T, Ioc a (a+1)

theorem rightCover_mem {T : Finset ℝ} {x : ℝ} :
    x∈rightCover T ↔ ∃ a∈T,a<x ∧ x≤a+1 := by simp [rightCover]; aesop

theorem rightCover_measurable (T : Finset ℝ) : MeasurableSet (rightCover T) :=
  MeasurableSet.biUnion T.finite_toSet.countable (fun _ _=>measurableSet_Ioc)

theorem rightCover_eq_length (T : Finset ℝ) :
    volume.real (rightCover T)=length 1 T := by
  let E := T ∪ T.image (·+1)
  have he : volume (E:Set ℝ)=0 := E.finite_toSet.measure_zero volume
  have H : ∀ᵐ x:ℝ ∂volume,x∉E := by
    rw [ae_iff]
    simpa using he
  apply measureReal_congr
  filter_upwards [H] with x hx
  have hne : ∀ a∈T,x ≠ a ∧ x ≠ a+1 := by
    intro a ha
    constructor
    · intro h
      exact hx (h.symm ▸ Finset.mem_union.mpr (Or.inl ha))
    · intro h
      exact hx (h.symm ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
  change (x∈rightCover T) ↔ (x∈cover 1 T)
  rw [rightCover_mem,cover_mem]
  constructor
  · rintro ⟨a,ha,h1,h2⟩
    exact ⟨a,ha,h1.le,lt_of_le_of_ne h2 (hne a ha).2⟩
  · rintro ⟨a,ha,h1,h2⟩
    exact ⟨a,ha,lt_of_le_of_ne h1 (hne a ha).1.symm,h2.le⟩

def phaseBins (T : Finset ℝ) (t : ℝ) : Finset ℕ := T.image (fun a=>⌊a+t⌋₊)

def phaseSet (T : Finset ℝ) (i : ℕ) : Set ℝ :=
  {t | t∈Ico (0:ℝ) 1 ∧ i∈phaseBins T t}

theorem phaseSet_eq (T : Finset ℝ) (hT : ∀ a∈T,0≤a) (i : ℕ) :
    phaseSet T i = (fun t:ℝ=>(i:ℝ)+1-t) ⁻¹'
      (rightCover T ∩ Ioc (i:ℝ) ((i:ℝ)+1)) := by
  ext t
  simp only [phaseSet,phaseBins,Set.mem_ofPred_eq,Finset.mem_image,Set.mem_preimage,
    Set.mem_inter_iff,rightCover_mem,Set.mem_Ico,Set.mem_Ioc]
  constructor
  · rintro ⟨⟨ht1,ht2⟩,⟨a,ha,hi⟩⟩
    obtain ⟨h1,h2⟩ := (Nat.floor_eq_iff (add_nonneg (hT a ha) ht1)).mp hi
    exact ⟨⟨a,ha,by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨a,ha,h1,h2⟩,ht1,ht2⟩
    have ht : 0≤t := by linarith
    exact ⟨⟨ht,by linarith⟩,a,ha,(Nat.floor_eq_iff (add_nonneg (hT a ha) ht)).mpr ⟨by linarith,by linarith⟩⟩

theorem phaseSet_measurable (T : Finset ℝ) (hT : ∀ a∈T,0≤a) (i : ℕ) :
    MeasurableSet (phaseSet T i) := by
  rw [phaseSet_eq T hT]
  exact ((rightCover_measurable T).inter measurableSet_Ioc).preimage (measurable_const.sub measurable_id)

theorem phaseSet_volume (T : Finset ℝ) (hT : ∀ a∈T,0≤a) (i : ℕ) :
    volume.real (phaseSet T i) = volume.real (rightCover T ∩ Ioc (i:ℝ) ((i:ℝ)+1)) := by
  rw [phaseSet_eq T hT]
  exact (volume.measurePreserving_sub_left ((i:ℝ)+1)).measureReal_preimage
    ((rightCover_measurable T).inter measurableSet_Ioc).nullMeasurableSet

theorem rightCover_partition (T : Finset ℝ) (N:ℕ)
    (hT : ∀ a∈T,0≤a ∧ a+1≤N) :
    rightCover T = ⋃ i∈Finset.range N, rightCover T ∩ Ioc (i:ℝ) ((i:ℝ)+1) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,h1,h2⟩:=rightCover_mem.mp hx
    have hpos : 0<x := lt_of_le_of_lt (hT a ha).1 h1
    have hle : x≤(N:ℝ) := h2.trans (hT a ha).2
    have hc : 0<⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hpos
    have hcn : ⌈x⌉₊≤N := Nat.ceil_le.mpr hle
    obtain ⟨hix,hi'x⟩:=(Nat.ceil_eq_iff hc.ne').mp rfl
    have hcE : ⌈x⌉₊-1+1=⌈x⌉₊ := by omega
    refine Set.mem_iUnion.mpr ⟨⌈x⌉₊-1,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),hx,hix,?_⟩⟩
    exact hi'x.trans_eq (by exact_mod_cast hcE.symm)
  · intro hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    obtain ⟨_,h⟩:=Set.mem_iUnion.mp hi
    exact h.1

theorem phase_measure_sum (T : Finset ℝ) (N:ℕ)
    (hT : ∀ a∈T,0≤a ∧ a+1≤N) :
    ∑ i∈Finset.range N,volume.real (phaseSet T i)=length 1 T := by
  simp_rw [phaseSet_volume T (fun a ha=>(hT a ha).1)]
  rw [←rightCover_eq_length]
  conv_rhs => rw [rightCover_partition T N hT]
  symm
  apply measureReal_biUnion_finset
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hxi': (i:ℝ)<x ∧ x≤(i:ℝ)+1 := hxi.2
    have hxj': (j:ℝ)<x ∧ x≤(j:ℝ)+1 := hxj.2
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
      linarith
    · have h' : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
      linarith
  · intro i _
    exact (rightCover_measurable T).inter measurableSet_Ioc
  · intro i _
    apply ne_of_lt
    refine (measure_mono inter_subset_right).trans_lt ?_
    simp

theorem phase_integral (T : Finset ℝ) (N : ℕ)
    (hT : ∀ a∈T,0≤a ∧ a+1≤N) :
    (∫ t in Ico (0:ℝ) 1, ((phaseBins T t).card:ℝ) ∂volume) = length 1 T := by
  let S:=Finset.range N
  have Hsub : ∀ t∈Ico (0:ℝ) 1,phaseBins T t ⊆ S := by
    intro t ht i hi
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_range.mpr ((Nat.floor_lt (add_nonneg (hT a ha).1 ht.1)).mpr (by linarith [ht.2,(hT a ha).2]))
  have he : (Ico (0:ℝ) 1).indicator (fun t=>(phaseBins T t).card : ℝ → ℝ) =
      fun t=>∑ i∈S,(phaseSet T i).indicator (fun _=>(1:ℝ)) t := by
    funext t
    by_cases ht : t∈Ico (0:ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hI : ∀ i:ℕ,(phaseSet T i).indicator (fun _=>(1:ℝ)) t =
          if i∈phaseBins T t then 1 else 0 := by
        intro i
        simp only [Set.indicator_apply, phaseSet, Set.mem_ofPred_eq,ht,true_and]
      simp_rw [hI,←Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (Hsub t ht)]
      simp
    · rw [Set.indicator_of_notMem ht]
      simp only [Set.indicator_apply, phaseSet, Set.mem_ofPred_eq,ht,false_and,ite_false,Finset.sum_const_zero]
  rw [←integral_indicator measurableSet_Ico,he,integral_finsetSum]
  · rw [←phase_measure_sum T N hT]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_indicator_one (phaseSet_measurable T (fun a ha=>(hT a ha).1) i)
  · intro i _
    apply IntegrableOn.integrable_indicator _ (phaseSet_measurable T (fun a ha=>(hT a ha).1) i)
    apply integrableOn_const
    apply ne_of_lt
    exact (measure_mono (fun _ hx=>hx.1 : phaseSet T i ⊆ Ico (0:ℝ) 1)).trans_lt (by simp)
    simp

theorem divisor_phase_mean (n : ℕ) :
    (∫ t in Ico (0:ℝ) 1,
      ((n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋₊)).card:ℝ) /
        (n.divisors.card:ℝ) ∂volume) = occupancy n := by
  have H := (divisorCenters n).finite_toSet.bddAbove
  obtain ⟨b,hb⟩:=H
  obtain ⟨N,hN⟩:=exists_nat_gt (b+1)
  have hT : ∀ a∈divisorCenters n,0≤a ∧ a+1≤N := by
    intro a ha
    refine ⟨?_,by linarith [hb ha]⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp ha
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.pos_of_mem_divisors hd)
  have he : ∀ t, phaseBins (divisorCenters n) t =
      n.divisors.image (fun d:ℕ=>⌊Real.logb 2 (d:ℝ)+t⌋₊) := by
    intro t
    simp [phaseBins,divisorCenters,Finset.image_image,Function.comp_def]
  unfold occupancy
  simp_rw [←he]
  rw [integral_div,phase_integral _ N hT]

#print axioms phase_integral
#print axioms divisor_phase_mean
end
end Occupancy
