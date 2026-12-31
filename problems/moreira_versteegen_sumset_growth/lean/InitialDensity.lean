module
public import problems.moreira_versteegen_sumset_growth.lean.SourceStatement
public import problems.moreira_versteegen_sumset_growth.lean.RichSelection
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace MoreiraVersteegenGrowth
noncomputable section
open Finset Filter Topology

/-- Sublinearity of the source function on positive integer endpoints. -/
def Sublinear (H : ℕ → ℕ) : Prop :=
  Tendsto (fun n => (H n : ℝ) / (n : ℝ)) atTop (𝓝 0)

/-- Replacing H by max(1,H) preserves the source's sublinearity condition. -/
theorem sublinear_max_one {H : ℕ → ℕ} (hH : Sublinear H) :
    Sublinear (fun n => max 1 (H n)) := by
  unfold Sublinear at *
  have ht := hH.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hz : (0 : ℝ) + 0 = 0 := by simp
  rw [hz] at ht
  apply squeeze_zero (fun n => by positivity) _ ht
  intro n
  have hc : ((max 1 (H n) : ℕ) : ℝ) ≤ (H n : ℝ) + 1 := by
    exact_mod_cast (show max 1 (H n) ≤ H n + 1 by omega)
  calc
    _ ≤ ((H n : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := add_div _ _ _

/-- The ordinary interval [1,M] is the forward block of length M. -/
lemma positive_prefix_block (M : ℕ) : block M 1 = Finset.Icc 1 (M : ℤ) := by
  simp [block]

/-- Positive strictly increasing ordinary prefixes form a rich Følner sequence for
a sublinear prescribed rate. No translation or change to the endpoints is made. -/
theorem ordinary_prefix_rich {H M : ℕ → ℕ} (hH : Sublinear H)
    (hM : StrictMono M) (hMp : ∀ n, 0 < M n) :
    RichSequence (fun n => max 1 (H n)) (fun n => block (M n) 1) M := by
  refine ⟨hM, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨1, self_mem_block (hMp n) 1⟩
  · intro n
    rw [positive_prefix_block]
  · intro t
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (t.natAbs : ℝ)).comp hM.tendsto_atTop
    apply squeeze_zero (fun n => by positivity) _ ht
    intro n
    rw [card_block]
    exact div_le_div_of_nonneg_right (by exact_mod_cast shiftLoss_block (M n) 1 t)
      (by positivity)
  · intro L
    by_cases hL : L = 0
    · simp [hL]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
    have hs := sublinear_max_one hH
    have ht : Tendsto (fun n => ((max 1 (H (M n)) : ℕ) : ℝ) / (M n : ℝ)) atTop (𝓝 0) :=
      by simpa [Sublinear, Function.comp_def] using hs.comp hM.tendsto_atTop
    have hε : 0 < 1 / (L : ℝ) := by positivity
    have hev : ∀ᶠ n in atTop, ((max 1 (H (M n)) : ℕ) : ℝ) / (M n : ℝ) < 1 / (L : ℝ) :=
      ht.eventually (gt_mem_nhds hε)
    filter_upwards [hev] with n hn
    rw [card_block]
    have hMn : (0 : ℝ) < M n := by exact_mod_cast hMp n
    have h1 := (div_lt_iff₀ hMn).mp hn
    have h2 := mul_lt_mul_of_pos_left h1 hLpos
    have he : (L : ℝ) * (1 / (L : ℝ) * (M n : ℝ)) = (M n : ℝ) := by
      field_simp
    rw [he] at h2
    exact_mod_cast h2.le

/-- The integer copy of a natural set on positive integers. -/
def positiveLift (A : Set ℕ) : Set ℤ := {z | 0 < z ∧ z.toNat ∈ A}

/-- The integer-block count agrees exactly with the source's ordinary positive
natural-number prefix count. -/
def intPrefixCount (A : Set ℕ) (M : ℕ) : ℕ := by
  classical
  exact ((block M 1).filter (fun z => z ∈ positiveLift A)).card

theorem prefixCount_int (A : Set ℕ) (M : ℕ) :
    intPrefixCount A M = prefixCount A M := by
  classical
  let e : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), Int.ofNat_injective⟩
  have he : (block M 1).filter (fun z => z ∈ positiveLift A) =
      ((Finset.Icc 1 M).filter (fun n => n ∈ A)).map e := by
    apply Finset.ext
    intro z
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_block, positiveLift, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz1, hzM⟩, hzpos, hzA⟩
      refine ⟨z.toNat, ⟨⟨by omega, by omega⟩, hzA⟩, ?_⟩
      change (z.toNat : ℤ) = z
      omega
    · rintro ⟨n, ⟨⟨hn1, hnM⟩, hnA⟩, hnz⟩
      change (n : ℤ) = z at hnz
      subst z
      exact ⟨⟨by omega, by omega⟩, by omega, by simpa using hnA⟩
  rw [intPrefixCount, he, card_map]
  rfl

/-- Initial rich prefixes carrying a fixed positive proportion of A. This is the
finite/Følner starting datum for the subsequent compactness and ergodic steps. -/
theorem initial_positive_density_rich (A : Set ℕ) (H : ℕ → ℕ)
    (hA : 0 < ordinaryUpperDensity A) (hH : Sublinear H) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ → ℕ,
      RichSequence (fun n => max 1 (H n)) (fun n => block (M n) 1) M ∧
      ∀ n, δ * ((block (M n) 1).card : ℝ) ≤
        (intPrefixCount A (M n) : ℝ) := by
  obtain ⟨δ, hd, M, hM, hp, hcount⟩ := positiveDensity_prefix_sequence A hA
  refine ⟨δ, hd, M, ordinary_prefix_rich hH hM hp, ?_⟩
  intro n
  rw [card_block, prefixCount_int]
  exact hcount n

end
end MoreiraVersteegenGrowth
