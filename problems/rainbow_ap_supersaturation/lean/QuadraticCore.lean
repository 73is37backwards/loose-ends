module

public import problems.rainbow_ap_supersaturation.lean.QuadraticCount

@[expose] public section

namespace RainbowAmplification
open Finset
theorem total_bad_le_energy (s : Finset ℕ) (Q n : ℕ)
    (c : ℕ → Fin 3) (D : ℝ)
    (hc : balanced n c) (hs : ∀ p∈s, 0<p ∧ p≤Q)
    (hV : ∀ i : Fin 3, ∑ p ∈ s,v (colorSet 0 (3*n) c i) p ≤ D) :
    (∑ p ∈ s, ∑ i : Fin 3, ((bad 0 (3*n) n p c i).card:ℝ))*(n:ℝ)^2 ≤
      48*Q*D := by
  have hci : ∀ i, (colorSet 0 (3*n) c i).card=n := by
    intro i
    simpa [colorSet,balanced,Nat.Ico_zero_eq_range] using hc i
  have hi : ∀ i : Fin 3, (∑ p ∈ s, ((bad 0 (3*n) n p c i).card:ℝ))*(n:ℝ)^2 ≤
      16*Q*D := by
    intro i
    let A := colorSet 0 (3*n) c i
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ s, 16*p*v A p := sum_le_sum (fun p hp => bad_card_le 0 (3*n) n p c i (hs p hp).1 (hci i))
      _ ≤ ∑ p ∈ s, 16*Q*v A p := by
        apply sum_le_sum
        intro p hp
        gcongr
        · exact v_nonneg A p
        · exact (hs p hp).2
      _ = 16*Q*(∑ p ∈ s,v A p) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV i) (by positivity)
  rw [sum_comm,sum_mul]
  calc
    _ ≤ ∑ i : Fin 3, 16*Q*D := sum_le_sum (fun i _ => hi i)
    _ = _ := by simp; ring

theorem bounded_multiplicity_amplification (H : finiteRainbowTheorem) (s : Finset ℕ)
    (q Q n L : ℕ) (c : ℕ → Fin 3) (D : ℝ)
    (hn : 0<n) (hc : balanced n c)
    (hs : ∀ p∈s, 0<p ∧ q≤p ∧ p≤Q ∧ 10*p<3*n)
    (hL : 3*n≤q*L)
    (hV : ∀ i : Fin 3, ∑ p ∈ s,v (colorSet 0 (3*n) c i) p ≤ D) :
    (∑ p ∈ s, (p:ℝ)) ≤
      ((rainbows 0 (3*n) c).card:ℝ)*L+48*Q*D/(n:ℝ)^2 := by
  have hbad := total_bad_le_energy s Q n c D hc
    (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2.1⟩) hV
  have hgood := good_bounded_rainbows H s n q L c
    (fun p hp=>⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.2⟩) hL
  have hcount : ∑ p ∈ s,p ≤ ∑ p ∈ s, (good 0 (3*n) n p c).card +
      ∑ p ∈ s, ∑ i : Fin 3, (bad 0 (3*n) n p c i).card := by
    rw [←sum_add_distrib]
    exact sum_le_sum (fun p _ => good_bad_card 0 (3*n) n p c)
  have hcount' : (∑ p ∈ s,(p:ℝ)) ≤ ∑ p ∈ s, ((good 0 (3*n) n p c).card:ℝ) +
      ∑ p ∈ s, ∑ i : Fin 3, ((bad 0 (3*n) n p c i).card:ℝ) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast at hh
    exact hh
  have hgood' : (∑ p ∈ s, ((good 0 (3*n) n p c).card:ℝ)) ≤ ((rainbows 0 (3*n) c).card:ℝ)*L := by
    exact_mod_cast hgood
  have hbad' := (le_div_iff₀ (by positivity : 0<(n:ℝ)^2)).mpr hbad
  linarith
end RainbowAmplification
