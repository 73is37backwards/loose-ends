module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Finset Occupancy
namespace OccupancySupport
noncomputable section

theorem lengthList_scaling_general (s δ:ℝ) (hδ:0≤δ) (hδs:δ≤s)
    (l:List ℝ) (hs:l.Pairwise (·≤·)) :
    δ*lengthList s l≤s*lengthList δ l := by
  induction l with
  | nil => simp [lengthList,coverList]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [lengthList,coverList,Set.union_empty]
      rw [Real.volume_real_Ico_of_le (by linarith),Real.volume_real_Ico_of_le (by linarith)]
      ring_nf
      exact le_rfl
    | cons b l =>
      obtain ⟨ha,ht⟩:=List.pairwise_cons.mp hs
      have hab:=ha b (by simp)
      rw [lengthList_cons_cons s a b l (hδ.trans hδs) hab ht,
        lengthList_cons_cons δ a b l hδ hab ht,mul_add,mul_add]
      apply add_le_add _ (ih ht)
      by_cases hg:b-a≤δ
      · rw [min_eq_right (hg.trans hδs),min_eq_right hg]
        exact mul_le_mul_of_nonneg_right hδs (sub_nonneg.mpr hab)
      · rw [min_eq_left (le_of_not_ge hg)]
        calc
          _ ≤ δ*s := mul_le_mul_of_nonneg_left (min_le_left _ _) hδ
          _ = _ := mul_comm _ _

theorem length_scaling_general (s δ:ℝ) (hδ:0≤δ) (hδs:δ≤s) (T:Finset ℝ) :
    δ*length s T≤s*length δ T := by
  unfold length
  rw [cover_eq_list s T,cover_eq_list δ T]
  exact lengthList_scaling_general s δ hδ hδs T.sort (Finset.pairwise_sort T (·≤·))

def wideOccupancy (s:ℝ) (n:ℕ) : ℝ := length s (divisorCenters n)/(s*(n.divisors.card:ℝ))

theorem wideOccupancy_one (n:ℕ) : wideOccupancy 1 n=occupancy n := by simp [wideOccupancy,occupancy]

theorem wideOccupancy_nonneg (s:ℝ) (hs:0≤s) (n:ℕ) : 0≤wideOccupancy s n := by
  unfold wideOccupancy length
  exact div_nonneg measureReal_nonneg (by positivity)

theorem wideOccupancy_le_one (s:ℝ) (hs:0<s) (n:ℕ) : wideOccupancy s n≤1 := by
  by_cases hn : n=0
  · simp [hn,wideOccupancy]
  · have hc : 0<n.divisors.card :=
      Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩⟩
    unfold wideOccupancy length cover
    apply (div_le_one (mul_pos hs (by exact_mod_cast hc))).mpr
    have H := measureReal_biUnion_finset_le (μ:=volume) (divisorCenters n) (fun a=>Set.Ico a (a+s))
    have he : ∀ a:ℝ, volume.real (Set.Ico a (a+s))=s := by
      intro a
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    simp_rw [he] at H
    exact H.trans (by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le : (divisorCenters n).card≤n.divisors.card)) hs.le)

theorem length_mono_width (s t:ℝ) (hst:s≤t) (T:Finset ℝ) : length s T≤length t T := by
  apply measureReal_mono _ (cover_finite t T)
  intro x hx
  obtain ⟨a,ha,h1,h2⟩:=cover_mem.mp hx
  exact cover_mem.mpr ⟨a,ha,h1,h2.trans_le (by linarith)⟩

theorem wideOccupancy_lower (s:ℝ) (hs:0<s) (n:ℕ) :
    min 1 (1/s)*occupancy n≤wideOccupancy s n := by
  by_cases hn:n=0
  · simp [hn,occupancy,wideOccupancy]
  · have hc : (0:ℝ)<n.divisors.card :=
      by exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩⟩)
    by_cases h : s≤1
    · have h' : (1:ℝ)≤1/s := (le_div_iff₀ hs).mpr (by simpa using h)
      rw [min_eq_left h',one_mul]
      unfold wideOccupancy occupancy
      apply (div_le_div_iff₀ hc (mul_pos hs hc)).mpr
      have H := length_scaling_general 1 s hs.le h (divisorCenters n)
      rw [one_mul] at H
      calc
        _ = (s*length 1 (divisorCenters n))*(n.divisors.card:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right H hc.le
    · have hs1:1≤s := le_of_not_ge h
      rw [min_eq_right ((div_le_iff₀ hs).mpr (by simpa using hs1))]
      unfold wideOccupancy occupancy
      calc
        _ = length 1 (divisorCenters n)/(s*(n.divisors.card:ℝ)) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (length_mono_width 1 s hs1 _) (by positivity)

#print axioms wideOccupancy_lower
end
end OccupancySupport
