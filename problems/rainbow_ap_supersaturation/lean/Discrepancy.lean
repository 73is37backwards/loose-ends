module

public import problems.rainbow_ap_supersaturation.lean.Residue

@[expose] public section

namespace RainbowAmplification
open Finset
theorem residue_discrepancy (s A : Finset ℕ) (L M k Q N : ℕ)
    (hL : 0<L) (hQ : 0<Q) (hA : A⊆Ico (k*L) M) (hAN : A.card≤N)
    (hs : ∀ p∈s, p.Prime ∧ p≤Q)
    (herr : (s.card:ℝ)^2 * ((Q:ℝ)^2/L)^k * (2*((Q:ℝ)*N)^2) ≤ 1) :
    ∑ p ∈ s, v A p ≤ 1+2*(A.card:ℝ)*M := by
  apply abstract_discrepancy s A L M k Q hL hQ hA (g A) (v A) (2*((Q:ℝ)*N)^2)
      (by positivity) (fun p _ => v_nonneg A p) _ _ herr
  · rw [sum_comm]
    apply sum_congr rfl
    intro p hp
    exact g_self_sum A p (hs p hp).1.pos
  · intro p hp q hq
    have hpp := (hs p hp).1
    have hqp := (hs q hq).1
    have hpQ := (hs p hp).2
    have hqQ := (hs q hq).2
    have hbound : ∀ x, |g A p x*g A q x - (if p=q then v A p else 0)| ≤ 2*((Q:ℝ)*N)^2 := by
      intro x
      calc
        _ ≤ |g A p x*g A q x|+|(if p=q then v A p else 0)| := abs_sub _ _
        _ ≤ ((Q:ℝ)*N)^2+((Q:ℝ)*N)^2 := by
          apply add_le_add
          · rw [abs_mul,pow_two]
            exact mul_le_mul (g_abs_le A p x Q N hpp.one_le hpQ hAN)
              (g_abs_le A q x Q N hqp.one_le hqQ hAN) (abs_nonneg _) (by positivity)
          · split_ifs with h
            · rw [abs_of_nonneg (v_nonneg A p)]
              exact v_le A p Q N hpp.pos hpQ hAN
            · simp; positivity
        _ = _ := by ring
    by_cases h : p=q
    · subst q
      refine ⟨p,hpp.pos,?_,?_,?_,hbound⟩
      · exact hpQ.trans (by nlinarith : Q≤Q^2)
      · intro x
        simp only [g_per A p x]
      · simp only [←pow_two]
        exact g_sq_mean A p hpp.pos
    · refine ⟨p*q,Nat.mul_pos hpp.pos hqp.pos,?_,?_,?_,hbound⟩
      · simpa [pow_two] using Nat.mul_le_mul hpQ hqQ
      · intro x
        simp only [ite_eq_right h,sub_zero]
        rw [g_per_mul A p q x, Nat.mul_comm p q, g_per_mul A q p x]
      · simp only [ite_eq_right h,sub_zero]
        have hc : p.Coprime q := hpp.coprime_iff_not_dvd.mpr (fun hd =>
          h ((Nat.dvd_prime_two_le hqp hpp.two_le).mp hd))
        exact g_cross_mean A p q hpp.pos hqp.pos hc
end RainbowAmplification
