module

public import problems.freiman_restricted_deficit.lean.UpperReal
public import problems.freiman_restricted_deficit.lean.ManyShifts
public import problems.freiman_restricted_deficit.lean.BoxReal

@[expose] public section


namespace FreimanRestricted
open Finset
open scoped BigOperators

/-- Uniform discrete upper bound for the actual restricted-difference problem. -/
theorem freiman_upper_integer (A : Finset ℤ) (G : Finset (ℤ×ℤ))
    (hG:G⊆A×ˢA) (hn:0<A.card) (hm:2≤(sumSet G).card)
    (d:ℕ) (hd:0<d) (hmin:2^(d-1)<(sumSet G).card) :
    A.card^(d-1)<2*(16*(sumSet G).card*(sumSet G).card*
      (A.card*(sumSet G).card-(diffSet G).card))^d := by
  apply original_upper_from_full A G hG d
  apply upper_with_many_shifts A (sumSet G) hn hm d hd
  intro r g L hr hinj
  obtain ⟨idx,hbox,hidx⟩:=many_shifts g L d hd (by rwa [hr]) hinj
  exact ⟨idx,hidx,hbox⟩

/-- Sharp exponent: the maximum number of distinct restricted differences is
at most mn-c_m n^(1-1/d), where d is the least integer with m≤2^d. -/
theorem freiman_upper_real (A : Finset ℤ) (G : Finset (ℤ×ℤ))
    (hG:G⊆A×ˢA) (hn:0<A.card) (hm:2≤(sumSet G).card)
    (d:ℕ) (hd:0<d) (hmin:2^(d-1)<(sumSet G).card) :
    (A.card:ℝ)^(1-1/(d:ℝ))/(32*((sumSet G).card:ℝ)^2) <
      (A.card:ℝ)*((sumSet G).card:ℝ)-(diffSet G).card := by
  obtain H := freiman_upper_integer A G hG hn hm d hd hmin
  have H' := power_to_real A.card (sumSet G).card
      (A.card*(sumSet G).card-(diffSet G).card) d (by omega) hd H
  have hcard : (diffSet G).card≤A.card*(sumSet G).card :=
    (card_le_card (diffSet_subset_fullDiff hG)).trans (fullDiff_card_le _ _)
  rw [Nat.cast_sub hcard, Nat.cast_mul] at H'
  exact H'

/-- For every feasible n ≥ 2^d and every fixed m≥2, determine the sharp
order of the deficit. Both sides refer to literal finite integer sets and
restricted sum/difference sets, with explicit constants. -/
theorem freiman_sharp_deficit (n m d:ℕ) (hm:2≤m) (hd:0<d)
    (hmin:2^(d-1)<m) (hmd:m≤2^d) (hn:2^d≤n) :
    (∀ (A:Finset ℤ) (G:Finset (ℤ×ℤ)), G⊆A×ˢA → A.card=n →
      (sumSet G).card=m →
      (n:ℝ)^(1-1/(d:ℝ))/(32*(m:ℝ)^2) <
      (n:ℝ)*(m:ℝ)-(diffSet G).card) ∧
    (∃ (A:Finset ℤ) (G:Finset (ℤ×ℤ)), G⊆A×ˢA ∧ A.card=n ∧
      (sumSet G).card=m ∧
      (m:ℝ)*(n:ℝ)-(diffSet G).card ≤
        (m:ℝ)*(d:ℝ)*((2:ℝ)^(d-1)+1)*(n:ℝ)^(1-1/(d:ℝ))) := by
  constructor
  · intro A G hG hA hS
    have hn' : 0<n := (Nat.pow_pos (by decide : 0<2)).trans_le hn
    have H := freiman_upper_real A G hG (by rwa [hA]) (by rwa [hS]) d hd (by rwa [hS])
    simpa [hA,hS] using H
  · exact Box.box_construction_real m n d hm hd hmd hn

#print axioms freiman_upper_integer
#print axioms freiman_upper_real
#print axioms freiman_sharp_deficit
end FreimanRestricted
