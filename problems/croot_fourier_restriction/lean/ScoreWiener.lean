module

public import problems.croot_fourier_restriction.lean.ParityFourier
public import problems.croot_fourier_restriction.lean.Wave

@[expose] public section

open scoped BigOperators
open Finset
namespace CrootRestriction
noncomputable section
theorem score_eq_wave_sum (d x : ℕ) :
    scoreBlock d x = ∑ j : Fin d, (if x<2^d then squareWave (2^(j:ℕ)) x else 0) := by
  classical
  have hr : scoreBlock d x = (blockScore d x:ℂ) := by
    unfold scoreBlock blockScore blockLift
    by_cases hx : x<2^d <;> simp [hx]
  rw [hr,block_score_bits]
  by_cases hx : x<2^d
  · simp only [hx,ite_true]
    push_cast
    apply sum_congr rfl
    intro j hj
    by_cases hh : Nat.testBit x j = true
    · have ht := (testBit_square_wave x j).mp hh
      simp [squareWave,hh,not_lt.mpr ht]
    · have ht : x%(2*2^(j:ℕ)) < 2^(j:ℕ) := by
        exact Nat.lt_of_not_ge (fun h => hh ((testBit_square_wave x j).mpr h))
      simp [squareWave,hh,ht]
  · simp [hx]

theorem score_wiener (p d : ℕ) (hp : 0<p) (hQ : 2^d≤p) :
    wiener p (scoreBlock d) ≤ 32*(p:ℝ)*(d:ℝ)*(1+Real.log p)^2 := by
  have he : scoreBlock d =
      ∑ j : Fin d,fun x => if x<2^d then squareWave (2^(j:ℕ)) x else 0 := by
    ext x
    simpa only [Finset.sum_apply] using score_eq_wave_sum d x
  rw [he]
  refine (wiener_sum p univ _).trans ?_
  have h := sum_le_sum (s:=(univ : Finset (Fin d))) (fun j hj =>
    wave_truncated_wiener p (2^d) (2^(j:ℕ)) hp hQ (by positivity)
      (by rw [← pow_succ']; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hQ))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h.trans (by ring_nf; rfl)

#print axioms score_wiener
end
end CrootRestriction

