module

public import problems.freiman_restricted_deficit.lean.Headline
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace FreimanRestricted
open Finset

/-- The ceiling logarithm obeys the exact two bounding powers. -/
theorem binary_dimension (m : ℕ) (hm : 2≤m) :
    0<Nat.clog 2 m ∧ 2^(Nat.clog 2 m-1)<m ∧ m≤2^(Nat.clog 2 m) := by
  have hm' : 1<m := by omega
  exact ⟨Nat.clog_pos (by decide : 1<2) hm', Nat.pow_pred_clog_lt_self 2 hm',
    Nat.le_pow_clog (by decide : 1<2) m⟩

/-- Literal upper estimate in the two cardinalities from Croot–Lev Problem 4.10. -/
theorem freiman_upper_clog (A : Finset ℤ) (G : Finset (ℤ×ℤ))
    (hG:G⊆A×ˢA) (hn:0<A.card) (hm:2≤(sumSet G).card) :
    let d:=Nat.clog 2 (sumSet G).card
    (A.card:ℝ)^(1-1/(d:ℝ))/(32*((sumSet G).card:ℝ)^2) <
      (A.card:ℝ)*((sumSet G).card:ℝ)-(diffSet G).card := by
  obtain ⟨hd,hmin,_⟩:=binary_dimension (sumSet G).card hm
  exact freiman_upper_real A G hG hn hm _ hd hmin

/-- The explicit matching lower example, and the upper bound for every set,
with the dimension chosen by the actual natural-number ceiling logarithm. -/
theorem freiman_sharp_deficit_clog (n m : ℕ) (hm:2≤m) (hn:2^(Nat.clog 2 m)≤n) :
    let d:=Nat.clog 2 m
    (∀ (A:Finset ℤ) (G:Finset (ℤ×ℤ)), G⊆A×ˢA → A.card=n →
      (sumSet G).card=m →
      (n:ℝ)^(1-1/(d:ℝ))/(32*(m:ℝ)^2) <
      (n:ℝ)*(m:ℝ)-(diffSet G).card) ∧
    (∃ (A:Finset ℤ) (G:Finset (ℤ×ℤ)), G⊆A×ˢA ∧ A.card=n ∧
      (sumSet G).card=m ∧
      (m:ℝ)*(n:ℝ)-(diffSet G).card ≤
        (m:ℝ)*(d:ℝ)*((2:ℝ)^(d-1)+1)*(n:ℝ)^(1-1/(d:ℝ))) := by
  obtain ⟨hd,hmin,hmd⟩:=binary_dimension m hm
  exact freiman_sharp_deficit n m _ hm hd hmin hmd hn

#print axioms binary_dimension
#print axioms freiman_upper_clog
#print axioms freiman_sharp_deficit_clog
end FreimanRestricted
