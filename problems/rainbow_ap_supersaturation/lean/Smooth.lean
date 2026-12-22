module

public import problems.rainbow_ap_supersaturation.lean.Avg

@[expose] public section

namespace RainbowAmplification
open Finset

lemma avg_add (L : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    avg L (fun i => f i + g i) x = avg L f x + avg L g x := by
  simp [avg, sum_add_distrib, add_div]

lemma avgit_add (L k : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    avgit L k (fun i => f i + g i) x = avgit L k f x + avgit L k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [avgit,avg]; simp [ih, sum_add_distrib, add_div]

lemma avgit_const (L k : ℕ) (hL : 0 < L) (c : ℝ) (x : ℕ) :
    avgit L k (fun _ => c) x = c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp [avgit,avg,ih, show (L:ℝ) ≠ 0 by positivity]

lemma avgit_sub_const (L k : ℕ) (hL : 0 < L) (f : ℕ → ℝ) (c : ℝ) (x : ℕ) :
    avgit L k (fun i => f i - c) x = avgit L k f x - c := by
  have h := avgit_add L k f (fun _ => -c) x
  rw [avgit_const L k hL] at h
  simpa only [sub_eq_add_neg] using h

lemma avgit_sum {α : Type*} (s : Finset α) (L k : ℕ) (f : α → ℕ → ℝ) (x : ℕ) :
    avgit L k (fun i => ∑ a ∈ s, f a i) x = ∑ a ∈ s, avgit L k (f a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [avgit,avg,ih,sum_comm (s := range L) (t := s),sum_div]

lemma avgit_shift (L k : ℕ) (f : ℕ → ℝ) (a x : ℕ) :
    avgit L k (fun i => f (a+i)) x = avgit L k f (a+x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [avgit,avg,ih,Nat.add_assoc]

lemma avgit_nonneg (L k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (x : ℕ) :
    0 ≤ avgit L k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih => exact div_nonneg (sum_nonneg fun i _ => ih _) (by positivity)

lemma avgit_lower (L k : ℕ) (hL : 0 < L) (f : ℕ → ℝ) (c : ℝ) (x : ℕ)
    (hf : ∀ y, x ≤ y → y ≤ x+k*L → c ≤ f y) :
    c ≤ avgit L k f x := by
  induction k generalizing x with
  | zero => exact hf x le_rfl (by simp)
  | succ k ih =>
    unfold avgit avg
    apply (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mpr
    calc
      c * (L:ℝ) = ∑ i ∈ range L, c := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        apply ih
        intro y hlo hhi
        apply hf y (by omega)
        rw [Nat.succ_mul]
        have hi' := mem_range.mp hi
        omega

lemma sum_interval_le_shift (L M k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (s : ℕ) (hs : s ≤ k*L) :
    (∑ i ∈ Ico (k*L) M, f i) ≤ ∑ i ∈ range M, f (i+s) := by
  let T := (range M).image (fun i => i+s)
  have hsub : Ico (k*L) M ⊆ T := by
    intro i hi
    have hh := mem_Ico.mp hi
    apply mem_image.mpr
    refine ⟨i-s,mem_range.mpr (by omega),?_⟩
    omega
  have he : ∑ i ∈ T, f i = ∑ i ∈ range M, f (i+s) := by
    apply sum_image
    intro a ha b hb hab
    change a+s=b+s at hab
    omega
  rw [←he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)

lemma smoothing_dominates (L M k : ℕ) (hL : 0<L) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ Ico (k*L) M, f i) ≤ ∑ i ∈ range M, avgit L k f i := by
  let G := fun s => ∑ i ∈ range M, f (i+s)
  have h := avgit_lower L k hL G (∑ i ∈ Ico (k*L) M, f i) 0 (fun y _ hy =>
    sum_interval_le_shift L M k f hf y (by simpa using hy))
  unfold G at h
  rw [avgit_sum] at h
  simpa [avgit_shift] using h
end RainbowAmplification
