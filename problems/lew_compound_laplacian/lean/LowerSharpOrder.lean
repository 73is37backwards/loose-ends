module
public import problems.lew_compound_laplacian.lean.LowerSpectrum
import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
namespace LewLower
open LewSharpOrder
noncomputable section

/-- Converts the cubic witness to a simple real-power constant. -/
theorem cube_to_rpow_lower (k g : ℝ) (hk : 0 ≤ k)
    (H : k^4 ≤ 8388608*g^3) :
    k^(4/3:ℝ)/256 ≤ g := by
  have hg : 0 ≤ g := by
    by_contra! h
    have Hneg : g^3 < 0 := by
      nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h]
    nlinarith [pow_nonneg hk 4]
  have hr : (k^(4/3:ℝ))^3 = k^4 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hk]
    norm_num
  have htarget : (k^(4/3:ℝ)/256)^3 ≤ g^3 := by
    rw [div_pow, hr]
    norm_num
    linarith [pow_nonneg hg 3]
  by_contra! hbad
  have hi := pow_lt_pow_left₀ hbad hg (by decide : 3 ≠ 0)
  exact (not_lt_of_ge htarget) hi

/-- For every sufficiently large particle count a simple graph attains the claimed order. -/
theorem lew_spectral_lower (k : ℕ) (hk : 32 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hkn : k≤n),
      (k:ℝ)^(4/3:ℝ)/256 ≤ largestMk G hkn - (Nat.card G.edgeSet : ℝ) := by
  obtain ⟨n,G,hkn,he⟩ := lew_spectral_lower_cube k hk
  exact ⟨n,G,hkn,cube_to_rpow_lower _ _ (by positivity) he⟩

/-- The order E(k) in Lew 7.2 is exactly k^(4/3): the universal upper bound and
    an explicit lower-bound graph for each k≥32, in the same sector convention.
    This states both pointwise inequalities rather than appealing to a supremum over
    vertex counts. The lower order is already implied by Liu's prior Slater result. -/
theorem lew_sharp_order (k : ℕ) (hk : 32 ≤ k) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (hkn : k≤n),
      largestMk G hkn - (Nat.card G.edgeSet : ℝ) ≤ 25*(k:ℝ)^(4/3:ℝ)) ∧
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hkn : k≤n),
      (k:ℝ)^(4/3:ℝ)/256 ≤ largestMk G hkn - (Nat.card G.edgeSet : ℝ)) :=
  ⟨fun n G hn => lew_spectral_upper G (by omega) hn, lew_spectral_lower k hk⟩

end
end LewLower
#print axioms LewLower.lew_sharp_order
