module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
open Occupancy MeasureTheory Set Finset
namespace OccupancySupport
noncomputable section
set_option maxHeartbeats 600000

def translatedList (S : Set ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | a::l => shift S a ∪ translatedList S l

theorem mem_translatedList (S : Set ℝ) (l : List ℝ) (x : ℝ) :
    x ∈ translatedList S l ↔ ∃ a∈l, x-a ∈ S := by
  induction l with
  | nil => simp [translatedList]
  | cons a l ih =>
    simp [translatedList,shift,ih,List.mem_cons,or_and_right,exists_or,eq_comm]

theorem translatedList_measurable {S : Set ℝ} (hS : MeasurableSet S) (l : List ℝ) :
    MeasurableSet (translatedList S l) := by
  induction l with
  | nil => simp [translatedList]
  | cons a l ih => exact (shift_measurable hS a).union ih

theorem translatedList_finite {S : Set ℝ} (hf : volume S ≠ ⊤) (l : List ℝ) :
    volume (translatedList S l) ≠ ⊤ := by
  induction l with
  | nil => simp [translatedList]
  | cons a l ih =>
    apply ne_of_lt
    rw [translatedList]
    refine (measure_union_le _ _).trans_lt ?_
    rw [shift_volume]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,lt_top_iff_ne_top.mpr ih⟩

theorem translated_disjoint_of_gap {S : Set ℝ} {w a b : ℝ} {l : List ℝ}
    (hS : S ⊆ Ico 0 w) (hgap : a+w ≤ b) (hs : List.Pairwise (· ≤ ·) (b::l)) :
    Disjoint (shift S a) (translatedList S (b::l)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' : x-a ∈ S := hx
  obtain ⟨t,ht,htx⟩ := (mem_translatedList S (b::l) x).mp hy
  have hbt : b ≤ t := by
    rcases List.mem_cons.mp ht with rfl|ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 _ ht
  have hp := hS hx'
  have hq := hS htx
  linarith [hp.2,hq.1]

/-- At width 2w, a gap at least w permits one disjoint copy of S. A shorter
gap contributes a nonpositive term to the lower bound. -/
theorem translatedList_lower {S : Set ℝ} (hSM : MeasurableSet S) (hSF : volume S ≠ ⊤)
    {w : ℝ} (hw : 0 < w) (hS : S ⊆ Ico 0 w) (l : List ℝ)
    (hs : l.Pairwise (· ≤ ·)) :
    volume.real S * (lengthList (2*w) l / w - l.length) ≤ volume.real (translatedList S l) := by
  induction l with
  | nil => simp [translatedList,lengthList,coverList]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [lengthList,coverList,union_empty,Real.volume_real_Ico_of_le (by linarith : a ≤ a+2*w),
        translatedList,List.length_cons,List.length_nil,zero_add,Nat.cast_one,shift_length]
      have he : (a+2*w-a)/w-1 = 1 := by field_simp; ring
      rw [he,mul_one]
    | cons b l =>
      have hbl := (List.pairwise_cons.mp hs).2
      have hab := (List.pairwise_cons.mp hs).1 b (by simp)
      have hi := ih hbl
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hi
      have hlen := lengthList_cons_cons (2*w) a b l (by positivity) hab hbl
      have hs' : volume.real S ≥ 0 := measureReal_nonneg
      rw [hlen]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      have he :
          volume.real S * ((min (2*w) (b-a)+lengthList (2*w) (b::l))/w -
            ((l.length:ℝ)+1+1)) =
          volume.real S * (lengthList (2*w) (b::l)/w-((l.length:ℝ)+1)) +
          volume.real S*(min (2*w) (b-a)/w-1) := by ring
      rw [he]
      by_cases hg : a+w≤b
      · have ht := translated_disjoint_of_gap hS hg hbl
        have hu : volume.real (translatedList S (a::b::l)) =
            volume.real S + volume.real (translatedList S (b::l)) := by
          rw [translatedList,measureReal_union ht (translatedList_measurable hSM _) (by rwa [shift_volume]) (translatedList_finite hSF _),shift_length]
        rw [hu]
        have hmin : min (2*w) (b-a)/w-1 ≤ 1 := by
          have := (div_le_iff₀ hw).mpr (min_le_left (2*w) (b-a))
          linarith
        have hprod := mul_le_mul_of_nonneg_left hmin hs'
        simp only [mul_one] at hprod
        linarith
      · have hmin : min (2*w) (b-a)/w-1 ≤ 0 := by
          have : min (2*w) (b-a) ≤ w := (min_le_right _ _).trans (by linarith)
          have hd : min (2*w) (b-a)/w ≤ 1 := (div_le_iff₀ hw).mpr (by simpa using this)
          linarith
        have hprod := mul_nonpos_of_nonneg_of_nonpos hs' hmin
        have hmono : volume.real (translatedList S (b::l)) ≤ volume.real (translatedList S (a::b::l)) := by
          apply measureReal_mono (μ:=volume) _ (translatedList_finite hSF _)
          intro x hx
          exact Or.inr hx
        linarith

theorem translatedList_cover_sum (C T : Finset ℝ) :
    translatedList (cover 1 C) T.sort = cover 1 (sumCenters C T) := by
  rw [cover_sum]
  ext x
  rw [mem_translatedList]
  simp [shift,Finset.mem_sort]

theorem lower_cover_sum (C T : Finset ℝ) {w:ℝ} (hw:0<w)
    (hS:cover 1 C ⊆ Ico 0 w) :
    length 1 C * (length (2*w) T / w - (T.card:ℝ)) ≤ length 1 (sumCenters C T) := by
  have H := translatedList_lower (cover_measurable 1 C) (cover_finite 1 C) hw hS T.sort
    (Finset.pairwise_sort _ _)
  rw [translatedList_cover_sum,Finset.length_sort] at H
  unfold length
  rw [cover_eq_list (2*w) T]
  exact H

theorem divisorCenters_card (n:ℕ) : (divisorCenters n).card=n.divisors.card := by
  unfold divisorCenters
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  have ha0 : (0:ℝ)<a := by exact_mod_cast Nat.pos_of_mem_divisors ha
  have hb0 : (0:ℝ)<b := by exact_mod_cast Nat.pos_of_mem_divisors hb
  exact_mod_cast (Real.strictMonoOn_logb (by norm_num : (1:ℝ)<2)).injOn ha0 hb0 hab

theorem core_cover_bounded (n:ℕ) (hn:0<n) :
    cover 1 (divisorCenters n) ⊆ Ico 0 (1+Real.logb 2 n) := by
  intro x hx
  obtain ⟨c,hc,hcx,hxc⟩ := cover_mem.mp hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
  have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hd1 : (1:ℝ)≤d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hdn : (d:ℝ)≤n := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
  have hlog0 : 0≤Real.logb 2 d := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hd1
  have hl := (Real.strictMonoOn_logb (by norm_num : (1:ℝ)<2)).monotoneOn hd0 hn0 hdn
  exact ⟨hlog0.trans hcx,by linarith⟩

/-- Width 2w of the rough part gives a lower bound for the occupancy
of the product, where w is the width of the finite core's support. -/
theorem occupancy_lower_wide (m r:ℕ) (hm:0<m) (hr:0<r) (hcp:m.Coprime r) :
    let w := 1+Real.logb 2 m
    occupancy m * (length (2*w) (divisorCenters r)/(w*(r.divisors.card:ℝ))-1)
      ≤ occupancy (m*r) := by
  dsimp only
  let w := 1+Real.logb 2 m
  have hw : 0<w := by
    have H := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast hm : (1:ℝ)≤m)
    dsimp [w]; linarith
  have hmc : (0:ℝ)<m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd m,hm.ne'⟩⟩
  have hrc : (0:ℝ)<r.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd r,hr.ne'⟩⟩
  have H := lower_cover_sum (divisorCenters m) (divisorCenters r) hw (core_cover_bounded m hm)
  rw [divisorCenters_card,←divisorCenters_mul] at H
  change occupancy m * (length (2*w) (divisorCenters r)/(w*(r.divisors.card:ℝ))-1) ≤ occupancy (m*r)
  unfold occupancy
  rw [divisor_count_mul hcp,Nat.cast_mul]
  apply (le_div_iff₀ (mul_pos hmc hrc)).mpr
  calc
    _ = length 1 (divisorCenters m)*(length (2*w) (divisorCenters r)/w-(r.divisors.card:ℝ)) := by field_simp
    _ ≤ _ := H

#print axioms occupancy_lower_wide
end
end OccupancySupport
