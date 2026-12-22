module

public import problems.rainbow_ap_supersaturation.lean.QuadraticCore
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace RainbowAmplification
open Finset
/-- Montgomery--Vaughan's weighted additive sieve in residue-energy form.
The primitive energies are the sum of squared Fourier coefficients with
reduced denominator d; the first two conditions are Parseval and nonnegativity. -/
def weightedSieve : Prop :=
  ∀ (A : Finset ℕ) (N Q : ℕ), A ⊆ range N → 0<N → 0<Q →
    ∃ E : ℕ → ℝ, (∀ d, 0≤E d) ∧
      (∀ p, 0<p → p≤Q → v A p=∑ d ∈ (p.divisors.erase 1), E d) ∧
      (∑ d ∈ (Icc 2 Q), E d / ((N:ℝ)+(3:ℝ)/2*d*Q)) ≤ A.card

def rough (R p : ℕ) : Prop := ∀ d, d ∣ p → 1<d → R≤d

lemma rough_discrepancy (H : weightedSieve) (A s : Finset ℕ) (N Q R : ℕ)
    (hA : A⊆range N) (hN : 0<N) (hQ : 0<Q) (hR : 0<R)
    (hs : ∀ p∈s, 0<p ∧ p≤Q ∧ rough R p) :
    ∑ p ∈ s,v A p ≤ ((Q:ℝ)*N/R+(3:ℝ)/2*(Q:ℝ)^2)*A.card := by
  obtain ⟨E,hE,hdecomp,hweighted⟩ := H A N Q hA hN hQ
  let P := Icc 2 Q
  have hdsub (p : ℕ) (hp : p∈s) : p.divisors.erase 1⊆P := by
    intro d hd
    have hh := Nat.mem_divisors.mp (mem_erase.mp hd).2
    have hne := (mem_erase.mp hd).1
    have hdpos := Nat.pos_of_dvd_of_pos hh.1 (hs p hp).1
    have hdp := Nat.le_of_dvd (hs p hp).1 hh.1
    exact mem_Icc.mpr ⟨by omega,hdp.trans (hs p hp).2.1⟩
  have hfiber (d : ℕ) (hd : d∈P) :
      ((s.filter fun p => d∈p.divisors.erase 1).card:ℝ) ≤ (Q:ℝ)/d := by
    classical
    let B := s.filter fun p => d∈p.divisors.erase 1
    have hdpos : 0<d := by have := (mem_Icc.mp hd).1; omega
    have hinj : ∀ p∈B,∀ q∈B, p/d=q/d → p=q := by
      intro p hp q hq he
      have hpd := (Nat.mem_divisors.mp (mem_erase.mp (mem_filter.mp hp).2).2).1
      have hqd := (Nat.mem_divisors.mp (mem_erase.mp (mem_filter.mp hq).2).2).1
      simpa [Nat.div_mul_cancel hpd,Nat.div_mul_cancel hqd] using congrArg (·*d) he
    have hB : B.card≤Q/d := by
      have hcard : B.card≤(Icc 1 (Q/d)).card := by
        apply card_le_card_of_injOn (fun p => p/d)
        · intro p hp
          have hpp := (hs p (mem_filter.mp hp).1)
          have hpd := (Nat.mem_divisors.mp (mem_erase.mp (mem_filter.mp hp).2).2).1
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpp.1 hpd) hdpos, Nat.div_le_div_right hpp.2.1⟩
        · intro p hp q hq he
          exact hinj p hp q hq he
      simpa using hcard
    have hB' : (B.card:ℝ)≤((Q/d:ℕ):ℝ) := by exact_mod_cast hB
    exact hB'.trans Nat.cast_div_le
  have hsum : ∑ p ∈ s,v A p =
      ∑ d ∈ P, ((s.filter fun p => d∈p.divisors.erase 1).card:ℝ)*E d := by
    calc
      _ = ∑ p ∈ s, ∑ d ∈ P, if d∈p.divisors.erase 1 then E d else 0 := by
        apply sum_congr rfl
        intro p hp
        rw [hdecomp p (hs p hp).1 (hs p hp).2.1, ←sum_filter]
        congr 1
        ext d
        simp only [mem_filter]
        exact ⟨fun h => ⟨hdsub p hp h,h⟩,And.right⟩
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [←sum_filter]
        simp [nsmul_eq_mul]
  let C := (Q:ℝ)*N/R+(3:ℝ)/2*(Q:ℝ)^2
  have hterm (d : ℕ) (hd : d∈P) :
      ((s.filter fun p => d∈p.divisors.erase 1).card:ℝ)*E d ≤
        C*(E d/((N:ℝ)+(3:ℝ)/2*d*Q)) := by
    by_cases h : (s.filter fun p => d∈p.divisors.erase 1).Nonempty
    · obtain ⟨p,hp⟩ := h
      have hh := hs p (mem_filter.mp hp).1
      have hpd := (Nat.mem_divisors.mp (mem_erase.mp (mem_filter.mp hp).2).2).1
      have hRle : R≤d := hh.2.2 d hpd (by have := (mem_Icc.mp hd).1; omega)
      have hdpos : (0:ℝ)<d := by have := (mem_Icc.mp hd).1; exact_mod_cast (show 0<d by omega)
      have hfactor : (Q:ℝ)/d*((N:ℝ)+(3:ℝ)/2*d*Q)≤C := by
        calc
          _ = (Q:ℝ)*N/d+(3:ℝ)/2*(Q:ℝ)^2 := by field_simp [hdpos.ne']
          _ ≤ _ := by
            dsimp [C]
            gcongr
      calc
        _ ≤ ((Q:ℝ)/d)*E d := mul_le_mul_of_nonneg_right (hfiber d hd) (hE d)
        _ ≤ _ := by
          rw [mul_div_assoc' C]
          apply (le_div_iff₀ (by positivity : 0<(N:ℝ)+(3:ℝ)/2*d*Q)).mpr
          calc
            _ = ((Q:ℝ)/d*((N:ℝ)+(3:ℝ)/2*d*Q))*E d := by ring
            _ ≤ C*E d := mul_le_mul_of_nonneg_right hfactor (hE d)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp only [card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by dsimp [C]; positivity) (div_nonneg (hE d) (by positivity))
  rw [hsum]
  calc
    _ ≤ ∑ d ∈ P, C*(E d/((N:ℝ)+(3:ℝ)/2*d*Q)) := sum_le_sum hterm
    _ = C*(∑ d ∈ P, E d/((N:ℝ)+(3:ℝ)/2*d*Q)) := by rw [←mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (by dsimp [C]; positivity)
end RainbowAmplification
