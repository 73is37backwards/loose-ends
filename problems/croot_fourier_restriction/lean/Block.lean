module

public import problems.croot_fourier_restriction.lean.Correlation

@[expose] public section


open Finset
open scoped BigOperators

namespace CrootRestriction

def blockLift (d : ℕ) (f : (Fin d → Bool) → ℝ) (x : ℕ) : ℝ :=
  if hx : x < 2^d then f (bitEquiv d ⟨x,hx⟩) else 0

def blockF (d x : ℕ) : ℝ := blockLift d (fun b => fIndicator b) x
def blockG (d x : ℕ) : ℝ := blockLift d (fun b => gIndicator b) x
def blockH (d x : ℕ) : ℝ := blockLift d (fun b => hIndicator b) x
def blockScore (d x : ℕ) : ℝ := blockLift d (fun b => majorityScore b) x
def blockDifference (d x : ℕ) : ℝ := blockF d x - blockG d x

lemma block_sum (d p : ℕ) (hp : 2^d ≤ p) (f : (Fin d → Bool) → ℝ) :
    ∑ x ∈ range p, blockLift d f x = ∑ b : Fin d → Bool, f b := by
  calc
    _ = ∑ x ∈ range (2^d), blockLift d f x := by
      symm
      apply sum_subset (range_mono hp)
      intro x _ hx
      simp only [mem_range] at hx
      simp [blockLift,hx]
    _ = ∑ x : Fin (2^d), blockLift d f x.val :=
      (Fin.sum_univ_eq_sum_range (blockLift d f) (2^d)).symm
    _ = ∑ b : Fin d → Bool, f b := by
      simp only [blockLift, dite_eq_left (Fin.isLt _)]
      exact (bitEquiv d).sum_comp f

theorem block_fg_mass (d p : ℕ) (hd : 0 < d) (hp : 2^d ≤ p) :
    2 * (∑ x ∈ range p, blockF d x) = (2:ℝ)^d ∧
    2 * (∑ x ∈ range p, blockG d x) = (2:ℝ)^d := by
  have hc := cube_fg_mass d hd
  constructor
  · unfold blockF
    rw [block_sum d p hp]
    exact_mod_cast hc.1
  · unfold blockG
    rw [block_sum d p hp]
    exact_mod_cast hc.2

theorem block_h_mass (m p : ℕ) (hm : Odd m) (hp : 2^(2*m) ≤ p) :
    2 * (∑ x ∈ range p, blockH (2*m) x) =
      ∑ x ∈ range p, blockF (2*m) x := by
  unfold blockH blockF
  rw [block_sum _ _ hp, block_sum _ _ hp]
  exact_mod_cast cube_h_mass m hm

theorem block_score_sum_zero (d p : ℕ) (hp : 2^d ≤ p) :
    ∑ x ∈ range p, blockScore d x = 0 := by
  unfold blockScore
  rw [block_sum d p hp]
  exact_mod_cast cube_score_sum_zero d

theorem block_bounds (d x : ℕ) :
    0 ≤ blockF d x ∧ blockF d x ≤ 1 ∧
    0 ≤ blockG d x ∧ blockG d x ≤ 1 ∧
    0 ≤ blockH d x ∧ blockH d x ≤ blockF d x := by
  unfold blockF blockG blockH blockLift
  by_cases hx : x < 2^d
  · simp only [dite_eq_left hx]
    by_cases h : parity (bitEquiv d ⟨x,hx⟩) = 1 <;>
      by_cases hg : parity (bitEquiv d ⟨x,hx⟩) = -1 <;>
      by_cases hs : 0 < majorityScore (bitEquiv d ⟨x,hx⟩) <;>
      simp [fIndicator,gIndicator,hIndicator,h,hg,hs]
  · simp [hx]

theorem block_difference (d x : ℕ) :
    blockDifference d x = if hx : x < 2^d then
      (parity (bitEquiv d ⟨x,hx⟩) : ℝ) else 0 := by
  unfold blockDifference blockF blockG blockLift
  by_cases hx : x < 2^d
  · simp only [dite_eq_left hx, ← Int.cast_sub, indicators_sub]
  · simp [hx]

lemma score_as_sum {d : ℕ} (b : Fin d → Bool) :
    (majorityScore b : ℝ) = ∑ j : Fin d, if b j then (-1:ℝ) else 1 := by
  have hweight : (weight b : ℝ) = ∑ j : Fin d, if b j then (1:ℝ) else 0 := by
    unfold weight
    rw [sum_boole]
  unfold majorityScore
  push_cast
  rw [hweight]
  have hconst : (d:ℝ) = ∑ _j : Fin d, (1:ℝ) := by simp
  rw [hconst, Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  cases b j <;> norm_num

theorem block_score_bits (d x : ℕ) :
    blockScore d x = if x < 2^d then
      ∑ j : Fin d, if Nat.testBit x j.val then (-1:ℝ) else 1 else 0 := by
  unfold blockScore blockLift
  by_cases hx : x < 2^d
  · simp only [dite_eq_left hx, ite_eq_left hx, score_as_sum, bitEquiv_apply_testBit]
  · simp [hx]

theorem block_competitor_gap_scaled (m p : ℕ) (hm : Odd m) (hp : 2^(2*m) ≤ p)
    (h0 : ℕ → ℝ)
    (h0lo : ∀ x < p, 0 ≤ h0 x) (h0hi : ∀ x < p, h0 x ≤ blockG (2*m) x) :
    (2:ℝ)^(2*m) ≤ 2*(2*(m:ℝ)-1) *
      ∑ x ∈ range p, blockScore (2*m) x * (blockH (2*m) x - h0 x) := by
  let c : (Fin (2*m) → Bool) → ℝ := fun b => h0 (bitIndex b)
  have hlo : ∀ b, 0 ≤ c b := fun b => h0lo _ (lt_of_lt_of_le (bitIndex_lt b) hp)
  have hhi : ∀ b, c b ≤ (gIndicator b : ℝ) := by
    intro b
    have hh := h0hi (bitIndex b) (lt_of_lt_of_le (bitIndex_lt b) hp)
    change h0 (bitIndex b) ≤ _
    unfold blockG blockLift at hh
    rw [dite_eq_left (bitIndex_lt b)] at hh
    simpa [bitIndex] using hh
  have hc := cube_competitor_gap_scaled m hm c hlo hhi
  have hsum : ∑ x ∈ range p, blockScore (2*m) x * (blockH (2*m) x - h0 x) =
      ∑ b : Fin (2*m) → Bool, (majorityScore b : ℝ) * ((hIndicator b : ℝ)-c b) := by
    rw [← block_sum (2*m) p hp]
    apply sum_congr rfl
    intro x _
    unfold blockScore blockH blockLift
    by_cases hx : x < 2^(2*m)
    · simp [hx,c,bitIndex]
    · simp [hx]
  rw [hsum]
  exact hc

end CrootRestriction

