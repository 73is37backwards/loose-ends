module

public import problems.tenenbaum_occupancy_full_support.lean.Width

@[expose] public section

open Set MeasureTheory Finset Occupancy
namespace OccupancySupport
noncomputable section

def upperTranslatedList (s:ℝ) (C:Finset ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | a::l=>shift (cover s C) a ∪ upperTranslatedList s C l

theorem upperTranslatedList_measurable (s:ℝ) (C:Finset ℝ) (l:List ℝ) :
    MeasurableSet (upperTranslatedList s C l) := by
  induction l with
  | nil=>simp [upperTranslatedList]
  | cons a l ih=>exact (shift_measurable (cover_measurable s C) a).union ih

theorem upperTranslatedList_finite (s:ℝ) (C:Finset ℝ) (l:List ℝ) :
    volume (upperTranslatedList s C l) ≠ ⊤ := by
  induction l with
  | nil=>simp [upperTranslatedList]
  | cons a l ih=>
    apply ne_of_lt
    apply (measure_union_le _ _).trans_lt
    rw [shift_volume]
    exact ENNReal.add_lt_top.mpr ⟨(cover_finite s C).lt_top,ih.lt_top⟩

theorem upperTranslatedList_mem {s x:ℝ} {C:Finset ℝ} {l:List ℝ} :
    x∈upperTranslatedList s C l ↔ ∃ a∈l,x∈shift (cover s C) a := by
  induction l with
  | nil=>simp [upperTranslatedList]
  | cons a l ih=>simp [upperTranslatedList,ih]

/-- A new shifted union overlaps the previous copy by at least the union of
shortened intervals, translated to the right-hand shift. -/
theorem upper_translated_overlap (s:ℝ) (C:Finset ℝ) (a b:ℝ) (hab:a≤b) (l:List ℝ) :
    shift (cover (s-(b-a)) C) b ⊆
      shift (cover s C) a ∩ upperTranslatedList s C (b::l) := by
  intro x hx
  have H : x-b∈cover (s-(b-a)) C := hx
  obtain ⟨c,hc,h1,h2⟩:=cover_mem.mp H
  refine ⟨?_,Or.inl ?_⟩
  · change x-a∈cover s C
    exact cover_mem.mpr ⟨c,hc,by linarith,by linarith⟩
  · change x-b∈cover s C
    exact cover_mem.mpr ⟨c,hc,h1,by linarith⟩

theorem upper_translated_increment (s:ℝ) (hs:0<s) (C:Finset ℝ) (a b:ℝ) (hab:a≤b)
    (l:List ℝ) :
    s*volume.real (upperTranslatedList s C (a::b::l)) ≤
      s*volume.real (upperTranslatedList s C (b::l))+min s (b-a)*length s C := by
  let A:=shift (cover s C) a
  let B:=upperTranslatedList s C (b::l)
  have hfA : volume A≠⊤ := by dsimp [A];rw [shift_volume];exact cover_finite s C
  have hfB : volume B≠⊤ := upperTranslatedList_finite _ _ _
  have he := measureReal_union_add_inter (μ:=volume) (s:=A) (t:=B)
    (upperTranslatedList_measurable _ _ _) hfA hfB
  have hA : volume.real A=length s C := shift_length _ _
  rw [hA] at he
  change s*volume.real (A∪B) ≤ s*volume.real B+min s (b-a)*length s C
  by_cases h : s≤b-a
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hs.le (measureReal_nonneg (μ:=volume) (s:=A∩B))]
  · have hδ:0≤s-(b-a) := by linarith
    have hδs:s-(b-a)≤s := by linarith
    have hinter : volume (A∩B)≠⊤ :=
      ne_of_lt ((measure_mono inter_subset_left).trans_lt hfA.lt_top)
    have H := measureReal_mono (μ:=volume) (upper_translated_overlap s C a b hab l) hinter
    rw [shift_length] at H
    change length (s-(b-a)) C ≤ volume.real (A∩B) at H
    have H' := (length_scaling_general s (s-(b-a)) hδ hδs C).trans
      (mul_le_mul_of_nonneg_left H hs.le)
    rw [min_eq_right (le_of_not_ge h)]
    nlinarith

theorem upperTranslatedList_bound (s:ℝ) (hs:0<s) (C:Finset ℝ) (l:List ℝ)
    (hl:l.Pairwise (·≤·)) :
    s*volume.real (upperTranslatedList s C l) ≤ length s C*lengthList s l := by
  induction l with
  | nil=>simp [upperTranslatedList,lengthList,coverList]
  | cons a l ih=>
    cases l with
    | nil=>
      simp only [upperTranslatedList,lengthList,coverList,Set.union_empty]
      rw [shift_length,Real.volume_real_Ico_of_le (by linarith)]
      ring_nf
      exact le_rfl
    | cons b l=>
      obtain ⟨ha,ht⟩:=List.pairwise_cons.mp hl
      have hab:=ha b (by simp)
      have H:=upper_translated_increment s hs C a b hab l
      have H':=ih ht
      rw [lengthList_cons_cons s a b l hs.le hab ht]
      nlinarith

theorem upperTranslatedList_eq_cover_sum (s:ℝ) (C T:Finset ℝ) :
    upperTranslatedList s C T.sort=cover s (sumCenters C T) := by
  rw [cover_sum]
  ext x
  rw [upperTranslatedList_mem]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨(Finset.mem_sort (·≤·)).mp ha,hx⟩⟩
  · intro hx
    obtain ⟨a,ha⟩:=Set.mem_iUnion.mp hx
    obtain ⟨ht,hx⟩:=Set.mem_iUnion.mp ha
    exact ⟨a,(Finset.mem_sort (·≤·)).mpr ht,hx⟩

theorem length_submultiplicative (s:ℝ) (hs:0<s) (C T:Finset ℝ) :
    s*length s (sumCenters C T)≤length s C*length s T := by
  have H:=upperTranslatedList_bound s hs C T.sort (Finset.pairwise_sort T (·≤·))
  rw [upperTranslatedList_eq_cover_sum] at H
  unfold length
  rw [cover_eq_list s T]
  exact H

theorem wideOccupancy_mul_le (s:ℝ) (hs:0<s) (m r:ℕ) (hm:0<m) (hr:0<r)
    (hc:m.Coprime r) :
    wideOccupancy s (m*r) ≤ wideOccupancy s m * wideOccupancy s r := by
  have H:=length_submultiplicative s hs (divisorCenters m) (divisorCenters r)
  rw [←divisorCenters_mul] at H
  have hmC : (0:ℝ)<m.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd m,hm.ne'⟩⟩)
  have hrC : (0:ℝ)<r.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd r,hr.ne'⟩⟩)
  unfold wideOccupancy
  rw [divisor_count_mul hc,Nat.cast_mul,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpos : 0<s*(m.divisors.card:ℝ)*(r.divisors.card:ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right H hpos.le]

#print axioms wideOccupancy_mul_le
end
end OccupancySupport
