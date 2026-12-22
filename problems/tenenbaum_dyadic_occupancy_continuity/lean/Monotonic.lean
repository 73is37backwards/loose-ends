module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Geometry

@[expose] public section

open Set MeasureTheory
namespace Occupancy
noncomputable section

def copies (S : Set ℝ) (t : ℝ) (k : ℕ) : Set ℝ :=
  ⋃ i : Fin k, shift S ((i : ℕ) * t)

def increment (S : Set ℝ) (t : ℝ) (k : ℕ) : Set ℝ :=
  shift S ((k : ℝ)*t) \ copies S t k

def anchoredIncrement (S : Set ℝ) (t : ℝ) (k : ℕ) : Set ℝ :=
  S \ ⋃ i : Fin k, shift S (-((i : ℕ)+1 : ℝ)*t)

theorem mem_copies {S : Set ℝ} {t x : ℝ} {k : ℕ} :
    x ∈ copies S t k ↔ ∃ i : ℕ, i < k ∧ x - (i:ℝ)*t ∈ S := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i,i.isLt,hi⟩
  · rintro ⟨i,hi,hx⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

theorem copies_succ (S : Set ℝ) (t : ℝ) (k : ℕ) :
    copies S t (k+1)=copies S t k ∪ shift S ((k:ℝ)*t) := by
  ext x
  simp only [mem_copies, Set.mem_union, shift, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i,hi,hx⟩
    by_cases h : i=k
    · exact Or.inr (h ▸ hx)
    · exact Or.inl ⟨i,by omega,hx⟩
  · rintro (⟨i,hi,hx⟩|hx)
    · exact ⟨i,by omega,hx⟩
    · exact ⟨k,by omega,hx⟩

theorem increment_shift (S : Set ℝ) (t : ℝ) (k : ℕ) :
    increment S t k = shift (anchoredIncrement S t k) ((k:ℝ)*t) := by
  ext x
  simp only [increment, anchoredIncrement, Set.mem_sdiff, shift, Set.mem_ofPred_eq,
    mem_copies, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨hx,H⟩
    refine ⟨hx,fun i hi=>?_⟩
    have hh : k-1-(i:ℕ)<k := by omega
    apply H (k-1-(i:ℕ))
    refine ⟨hh,?_⟩
    have E : x-(k:ℝ)*t-(-((i:ℕ)+1:ℝ)*t) =
        x-((k-1-(i:ℕ):ℕ):ℝ)*t := by
      push_cast [Nat.cast_sub (by omega : 1≤k),Nat.cast_sub (by omega : (i:ℕ)≤k-1)]
      ring
    rwa [E] at hi
  · rintro ⟨hx,H⟩
    refine ⟨hx,fun i ⟨hi,hxi⟩=>?_⟩
    let j : Fin k := ⟨k-1-i,by omega⟩
    apply H j
    have E : x-(k:ℝ)*t-(-((j:ℕ)+1:ℝ)*t) = x-(i:ℝ)*t := by
      dsimp [j]
      push_cast [Nat.cast_sub (by omega : 1≤k),Nat.cast_sub (by omega : i≤k-1)]
      ring
    rwa [E]

theorem copies_measurable {S : Set ℝ} (hS : MeasurableSet S) (t : ℝ) (k : ℕ) :
    MeasurableSet (copies S t k) :=
  MeasurableSet.iUnion (fun i=>shift_measurable hS ((i:ℕ)*t))

theorem copies_finite {S : Set ℝ} (hS : volume S ≠ ⊤) (t : ℝ) (k : ℕ) :
    volume (copies S t k) ≠ ⊤ := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies_succ]
    apply ne_of_lt
    apply (measure_union_le _ _).trans_lt
    rw [shift_volume]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ih,lt_top_iff_ne_top.mpr hS⟩

theorem increment_decreasing {S : Set ℝ} (hS : volume S ≠ ⊤) (t : ℝ) (k : ℕ) :
    volume.real (increment S t (k+1)) ≤ volume.real (increment S t k) := by
  rw [increment_shift,increment_shift,shift_length,shift_length]
  apply measureReal_mono
  · intro x hx
    refine ⟨hx.1,?_⟩
    intro hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    apply hx.2
    exact Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hi⟩
  · apply ne_of_lt
    exact (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hS)

theorem copies_increment {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (t : ℝ) (k : ℕ) :
    volume.real (copies S t (k+1)) = volume.real (copies S t k) +
      volume.real (increment S t k) := by
  rw [copies_succ]
  let U:=copies S t k
  let V:=shift S ((k:ℝ)*t)
  have he : U ∪ V = U ∪ (V \ U) := by ext x; simp
  change volume.real (U∪V) = volume.real U + volume.real (V\U)
  rw [he]
  apply measureReal_union
  · exact disjoint_sdiff_right
  · exact (shift_measurable hS _).diff (copies_measurable hS t k)
  · exact copies_finite hf t k
  · apply ne_of_lt
    refine (measure_mono sdiff_subset).trans_lt ?_
    dsimp [V]
    rw [shift_volume]
    exact lt_top_iff_ne_top.mpr hf

theorem increment_le_average {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (t : ℝ) (k : ℕ) :
    (k:ℝ)*volume.real (increment S t k) ≤ volume.real (copies S t k) := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    have h := increment_decreasing hf t k
    rw [copies_increment hS hf]
    push_cast
    calc
      ((k:ℝ)+1)*volume.real (increment S t (k+1)) ≤
        ((k:ℝ)+1)*volume.real (increment S t k) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by linarith

theorem normalized_copies_decreasing {S : Set ℝ} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (t : ℝ) (k : ℕ) (hk : 0<k) :
    volume.real (copies S t (k+1))/(k+1:ℝ) ≤ volume.real (copies S t k)/(k:ℝ) := by
  have H := increment_le_average hS hf t k
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hk),copies_increment hS hf]
  linarith

#print axioms normalized_copies_decreasing
end
end Occupancy
