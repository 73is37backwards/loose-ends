module

public import problems.rainbow_ap_supersaturation.lean.BadBound
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace RainbowAmplification
open Finset
lemma choose_dyadic (n J : ℕ) (hJ : 2^(20*J)≤n) :
    ∃ j≥J, 2^(20*j)≤n ∧ n<2^(20*(j+1)) := by
  have hex : ∃ k : ℕ, n < 2^(20*(J+k+1)) := by
    refine ⟨n, ?_⟩
    exact (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  let k := Nat.find hex
  have hk : n < 2^(20*(J+k+1)) := Nat.find_spec hex
  have hlo : 2^(20*(J+k))≤n := by
    by_cases hz : k=0
    · simpa [hz] using hJ
    · have hnot := Nat.find_min hex (show k-1 < Nat.find hex by dsimp [k]; omega)
      have he : J+(k-1)+1=J+k := by omega
      exact Nat.le_of_not_gt (by simpa [he] using hnot)
  exact ⟨J+k,by omega,hlo,hk⟩

lemma big_base (j : ℕ) (hj : 20≤j) : 48*j≤2^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    calc
      48*(j+1)≤48*j*2 := by omega
      _≤_ := Nat.mul_le_mul_right _ ih

def selectedPrimes (B : ℕ) := (Nat.primesLE (B^12)).filter (fun p => B^11≤p)

lemma selected_mem (B p : ℕ) (hp : p∈selectedPrimes B) :
    p.Prime ∧ B^11≤p ∧ p≤B^12 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primesLE h1,h2,Nat.le_of_mem_primesLE h1⟩

lemma selected_card_le (B : ℕ) : (selectedPrimes B).card≤B^12 := by
  calc
    _ ≤ (Icc 1 (B^12)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨h1,h2,h3⟩ := selected_mem B p hp
      exact mem_Icc.mpr ⟨h1.one_le,h3⟩
    _ = _ := by simp

lemma selected_sum_ge (j : ℕ) (hj : 20≤j) :
    3*(2^j)^22 ≤ ∑ p ∈ selectedPrimes (2^j), p := by
  let B : ℕ := 2^j
  let Q : ℕ := B^12
  let R : ℕ := B^11
  have hb : 48*j≤B := big_base j hj
  have hB : 2^20≤B := Nat.pow_le_pow_right (by decide) hj
  have hQ : 7≤Q := by
    have hh : B≤Q := by dsimp [Q]; exact Nat.le_self_pow (by decide) _
    omega
  have hCheb := (Chebyshev.psi_ge_of_seven_le hQ).trans (Chebyshev.psi_le_primeCounting_mul_log Q)
  have he : Real.log (Q:ℝ) = (12*j:ℕ)*Real.log 2 := by
    dsimp [Q,B]
    rw [←pow_mul]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [he] at hCheb
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hpi : Q≤Q.primeCounting*(12*j) := by
    apply_mod_cast (show (Q:ℝ) ≤ (Q.primeCounting:ℝ)*(12*j:ℕ) from
      (le_of_mul_le_mul_right (by nlinarith only [hCheb]) hlog))
  have hQR : Q=B*R := by dsimp [Q,R]; ring
  have hpile : 4*R≤Q.primeCounting := by
    apply Nat.le_of_mul_le_mul_right (c:=12*j) _ (by omega)
    calc
      4*R*(12*j) = (48*j)*R := by ring
      _ ≤ B*R := Nat.mul_le_mul_right _ hb
      _ = Q := hQR.symm
      _ ≤ Q.primeCounting*(12*j) := hpi
  let u := (Nat.primesLE Q).filter fun p => ¬R≤p
  have hc : (selectedPrimes B).card+u.card=Q.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    exact card_filter_add_card_filter_not (s:=Nat.primesLE Q) fun p => R≤p
  have hule : u.card≤R := by
    rw [←card_range R]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have hs : 3*R≤(selectedPrimes B).card := by omega
  change 3*B^22≤_
  calc
    3*B^22 = (3*R)*R := by dsimp [R]; ring
    _ ≤ (selectedPrimes B).card*R := Nat.mul_le_mul_right _ hs
    _ = ∑ p ∈ selectedPrimes B, R := by simp
    _ ≤ _ := sum_le_sum (fun p hp => (selected_mem B p hp).2.1)

end RainbowAmplification
