module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open MeasureTheory Set
namespace Occupancy
noncomputable section
set_option maxHeartbeats 150000

/-- The union of the half-open width-s intervals with these left endpoints. -/
def coverList (s : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | a::l => Ico a (a+s) ∪ coverList s l

def lengthList (s : ℝ) (l : List ℝ) : ℝ := volume.real (coverList s l)

theorem coverList_mem (s : ℝ) (l : List ℝ) (x : ℝ) :
    x∈coverList s l ↔ ∃ a∈l,x∈Ico a (a+s) := by
  induction l with
  | nil => simp [coverList]
  | cons a l ih =>
    simp only [coverList,mem_union,ih,List.mem_cons]
    constructor
    · rintro (ha|⟨b,hb,hx⟩)
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨b,Or.inr hb,hx⟩
    · rintro ⟨b,hb,hx⟩
      rcases hb with rfl|hb
      · exact Or.inl hx
      · exact Or.inr ⟨b,hb,hx⟩

theorem coverList_measurable (s : ℝ) (l : List ℝ) : MeasurableSet (coverList s l) := by
  induction l with
  | nil => simp [coverList]
  | cons a l ih => exact measurableSet_Ico.union ih

theorem coverList_finite (s : ℝ) (l : List ℝ) : volume (coverList s l) ≠ ⊤ := by
  induction l with
  | nil => simp [coverList]
  | cons a l ih =>
    apply measure_union_lt_top (μ:=volume) _ (lt_top_iff_ne_top.mpr ih) |>.ne
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_lt_top

/-- For sorted centers, the first interval contributes exactly the initial
part before either its right endpoint or the next center. -/
theorem coverList_cons_cons (s a b : ℝ) (l : List ℝ)
    (ha : a ≤ b) (_hbl : List.Pairwise (· ≤ ·) (b::l)) :
    coverList s (a::b::l) = Ico a (min (a+s) b) ∪ coverList s (b::l) := by
  ext x
  simp only [coverList,mem_union,mem_Ico,lt_min_iff]
  constructor
  · rintro (⟨hxa,hxs⟩|hxb|hxl)
    · by_cases h : x < b
      · exact Or.inl ⟨hxa,hxs,h⟩
      · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr hxl)
  · rintro (⟨hxa,hxs,_⟩|hxb|hxl)
    · exact Or.inl ⟨hxa,hxs⟩
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr hxl)

theorem coverList_initial_disjoint (s a b : ℝ) (l : List ℝ)
    (hbl : List.Pairwise (· ≤ ·) (b::l)) :
    Disjoint (Ico a (min (a+s) b)) (coverList s (b::l)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxb : x < b := hx.2.trans_le (min_le_right _ _)
  obtain ⟨z,hz,hxz⟩ := (coverList_mem s (b::l) x).mp hy
  have hbz : b ≤ z := by
    rcases List.mem_cons.mp hz with rfl|hz
    · exact le_rfl
    · exact (List.pairwise_cons.mp hbl).1 z hz
  exact (not_lt_of_ge (hbz.trans hxz.1)) hxb

theorem lengthList_cons_cons (s a b : ℝ) (l : List ℝ)
    (hs : 0 ≤ s) (ha : a ≤ b) (hbl : List.Pairwise (· ≤ ·) (b::l)) :
    lengthList s (a::b::l) = min s (b-a)+lengthList s (b::l) := by
  unfold lengthList
  rw [coverList_cons_cons s a b l ha hbl,
    measureReal_union (coverList_initial_disjoint s a b l hbl) (coverList_measurable s (b::l))
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) (coverList_finite s (b::l)),
    Real.volume_real_Ico_of_le (le_min (by linarith) ha)]
  congr 1
  rw [←min_sub_sub_right,add_sub_cancel_left]

/-- A shorter interval width preserves at least its width fraction of the
unit-width union measure. -/
theorem lengthList_scaling (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (l : List ℝ) (hs : l.Pairwise (· ≤ ·)) :
    δ*lengthList 1 l ≤ lengthList δ l := by
  induction l with
  | nil => simp [lengthList,coverList]
  | cons a l ih =>
    cases l with
    | nil => simp [lengthList,coverList]
    | cons b l =>
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
      have hab := ha b (by simp)
      rw [lengthList_cons_cons 1 a b l (by norm_num) hab ht,
        lengthList_cons_cons δ a b l hδ hab ht,mul_add]
      have H := ih ht
      have hgap : δ*min 1 (b-a) ≤ min δ (b-a) := by
        apply le_min
        · simpa using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (b-a)) hδ
        · have hb : 0 ≤ b-a := sub_nonneg.mpr hab
          calc
            _ ≤ δ*(b-a) := mul_le_mul_of_nonneg_left (min_le_right _ _) hδ
            _ ≤ 1*(b-a) := mul_le_mul_of_nonneg_right hδ1 hb
            _ = _ := one_mul _
      exact add_le_add hgap H

/-- Same union expressed as a finite set of centers. -/
def cover (s : ℝ) (T : Finset ℝ) : Set ℝ := ⋃ a∈T, Ico a (a+s)

def length (s : ℝ) (T : Finset ℝ) : ℝ := volume.real (cover s T)

theorem cover_eq_list (s:ℝ) (T:Finset ℝ) : cover s T=coverList s T.sort := by
  ext x
  rw [coverList_mem]
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hat,hxa⟩ := Set.mem_iUnion.mp ha
    exact ⟨a,(Finset.mem_sort (· ≤ ·)).mpr hat,hxa⟩
  · rintro ⟨a,ha,hxa⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨(Finset.mem_sort (· ≤ ·)).mp ha,hxa⟩⟩

theorem length_scaling (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : Finset ℝ) :
    δ*length 1 T ≤ length δ T := by
  unfold length
  rw [cover_eq_list 1 T,cover_eq_list δ T]
  have hs : List.Pairwise (· ≤ ·) T.sort := Finset.pairwise_sort T (· ≤ ·)
  have H := lengthList_scaling δ hδ hδ1 T.sort hs
  unfold lengthList at H
  exact H

/-- Translation of a measurable set by a real constant. -/
def shift (S : Set ℝ) (t : ℝ) : Set ℝ := {x | x-t∈S}

theorem shift_measurable {S : Set ℝ} (hS : MeasurableSet S) (t:ℝ) : MeasurableSet (shift S t) :=
  hS.preimage (measurable_id.sub_const t)

theorem shift_volume (S : Set ℝ) (t:ℝ) : volume (shift S t)=volume S := by
  change volume ((fun x:ℝ=>x-t) ⁻¹' S)=volume S
  simp only [sub_eq_add_neg,measure_preimage_add_right]

theorem shift_length (S : Set ℝ) (t:ℝ) : volume.real (shift S t)=volume.real S := by
  unfold Measure.real
  rw [shift_volume]

theorem cover_measurable (s:ℝ) (T:Finset ℝ) : MeasurableSet (cover s T) := by
  rw [cover_eq_list]
  exact coverList_measurable _ _

theorem cover_finite (s:ℝ) (T:Finset ℝ) : volume (cover s T)≠⊤ := by
  rw [cover_eq_list]
  exact coverList_finite _ _

theorem cover_mem {s x:ℝ} {T:Finset ℝ} : x∈cover s T ↔ ∃ a∈T,a ≤ x ∧ x < a+s := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hat,hxa⟩ := Set.mem_iUnion.mp ha
    exact ⟨a,hat,hxa⟩
  · rintro ⟨a,ha,hxa⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hxa⟩⟩

def sumCenters (C T : Finset ℝ) : Finset ℝ := (C.product T).image (fun p=>p.1+p.2)

theorem cover_sum (s:ℝ) (C T : Finset ℝ) : cover s (sumCenters C T) = ⋃ t∈T, shift (cover s C) t := by
  classical
  ext x
  rw [cover_mem]
  constructor
  · rintro ⟨a,ha,hx1,hx2⟩
    obtain ⟨⟨c,t⟩,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hc,ht⟩ := Finset.mem_product.mp hp
    apply Set.mem_iUnion.mpr
    refine ⟨t,Set.mem_iUnion.mpr ⟨ht,?_⟩⟩
    change x-t∈cover s C
    exact cover_mem.mpr ⟨c,hc,by linarith,by linarith⟩
  · intro hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hT,htx⟩ := Set.mem_iUnion.mp ht
    have H : x-t∈cover s C := htx
    obtain ⟨c,hc,hx1,hx2⟩ := cover_mem.mp H
    exact ⟨c+t,Finset.mem_image.mpr ⟨(c,t),Finset.mem_product.mpr ⟨hc,hT⟩,rfl⟩,by linarith,by linarith⟩

theorem cover_image_shift (s u:ℝ) (T:Finset ℝ) : cover s (T.image (fun t=>t+u))=shift (cover s T) u := by
  classical
  ext x
  simp only [cover_mem,Finset.mem_image,shift,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx,hy⟩
    exact ⟨t,ht,by linarith,by linarith⟩
  · rintro ⟨t,ht,hx,hy⟩
    exact ⟨t+u,⟨t,ht,rfl⟩,by linarith,by linarith⟩

/-- A common interval in a finite core survives as a union of translated
intervals after arbitrary additional centers. -/
theorem overlap_propagates (C T:Finset ℝ) (ℓ u δ:ℝ)
    (hδ:0 ≤ δ) (hδ1:δ ≤ 1)
    (hover:Ico u (u+δ) ⊆ cover 1 C ∩ shift (cover 1 C) ℓ) :
    δ*length 1 T ≤ volume.real (cover 1 (sumCenters C T) ∩ shift (cover 1 (sumCenters C T)) ℓ) := by
  let U:=cover 1 (sumCenters C T)
  have hs : shift (cover δ T) u ⊆ U ∩ shift U ℓ := by
    intro x hx
    have hx' : x-u∈cover δ T := hx
    obtain ⟨t,ht,hx1,hx2⟩ := cover_mem.mp hx'
    have he : x-t∈Ico u (u+δ) := ⟨by linarith,by linarith⟩
    have h := hover he
    rw [Set.mem_inter_iff] at h
    have h1 : x∈U := by
      dsimp [U]
      rw [cover_sum]
      exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,h.1⟩⟩
    have h2 : x∈shift U ℓ := by
      change x-ℓ∈cover 1 (sumCenters C T)
      rw [cover_sum]
      apply Set.mem_iUnion.mpr
      refine ⟨t,Set.mem_iUnion.mpr ⟨ht,?_⟩⟩
      change x-ℓ-t∈cover 1 C
      have H : x-ℓ-t=x-t-ℓ := by ring
      rw [H]
      exact h.2
    exact ⟨h1,h2⟩
  have hfin : volume (U ∩ shift U ℓ)≠⊤ :=
    ne_of_lt ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (cover_finite _ _)))
  have H := measureReal_mono (μ:=volume) hs hfin
  rw [shift_length] at H
  exact (length_scaling δ hδ hδ1 T).trans H

/-- The extra basis copy loses the common overlap. This is the deterministic
unnormalized form of the strict drop used in the atom argument. -/
theorem insertion_loss (C T:Finset ℝ) (ℓ u δ:ℝ)
    (hδ:0 ≤ δ) (hδ1:δ ≤ 1)
    (hover:Ico u (u+δ) ⊆ cover 1 C ∩ shift (cover 1 C) ℓ) :
    volume.real (cover 1 (sumCenters C T) ∪ shift (cover 1 (sumCenters C T)) ℓ) ≤
      2*length 1 (sumCenters C T) - δ*length 1 T := by
  let U:=cover 1 (sumCenters C T)
  have hfin : volume U≠⊤ := cover_finite _ _
  have hsfin : volume (shift U ℓ)≠⊤ := by rw [shift_volume];exact hfin
  have he := measureReal_union_add_inter (μ:=volume) (s:=U) (t:=shift U ℓ)
    (shift_measurable (cover_measurable _ _) ℓ) hfin hsfin
  rw [shift_length] at he
  have H := overlap_propagates C T ℓ u δ hδ hδ1 hover
  dsimp [length] at *
  linarith


#print axioms lengthList_cons_cons
#print axioms length_scaling
#print axioms overlap_propagates
#print axioms insertion_loss
end
end Occupancy
