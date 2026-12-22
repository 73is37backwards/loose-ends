module

public import problems.mandal_mohan_fibonacci_means.lean.FibStrideCore

@[expose] public section

open Finset
open scoped goldenRatio
namespace FibStride

def luc : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => luc (n+1) + luc n

theorem luc_real (n : ℕ) : (luc n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [luc]
  | one => simp [luc, Real.goldenRatio_add_goldenConj]
  | more n h1 h2 =>
    rw [luc, Int.cast_add, h1, h2]
    simp only [pow_add, Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

theorem luc_ge (n : ℕ) (hn : 2 ≤ n) : 3 ≤ luc n := by
  have aux : ∀ n : ℕ, 1 ≤ luc n ∧ luc n ≤ luc (n+1) ∨ n = 0 := by
    intro n
    induction n with
    | zero => exact Or.inr rfl
    | succ n ih =>
      left
      rcases ih with h | h
      · rw [show n.succ+1=n+2 by omega, luc]
        constructor <;> omega
      · subst n
        norm_num [luc]
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2, by omega⟩
  induction j with
  | zero => norm_num [luc]
  | succ j ih =>
    rw [show j.succ+2=j+3 by omega, luc]
    have hn' := aux (j+1)
    change 3 ≤ luc (j+2) + luc (j+1)
    omega

def stridePair (d k : ℕ) (sgn : ℤ) (j : ℕ) : ℤ × ℤ :=
  (sgn * (-1)^(d * min j (k-j)) * luc (d * (max j (k-j) - min j (k-j))), (-1)^(d*k))

def strideRec (d k : ℕ) (sgn : ℤ) : List (ℤ × ℤ) :=
  (List.range (k+1)).map (stridePair d k sgn)

theorem stridePair_sum (d k j : ℕ) (hj : j≤k) (sgn : ℤ) :
    ((stridePair d k sgn j).1 : ℝ) =
    (sgn : ℝ) * (φ^(d*j)*ψ^(d*(k-j)) + ψ^(d*j)*φ^(d*(k-j))) := by
  simp only [stridePair, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, luc_real]
  by_cases h : j≤k-j
  · rw [min_eq_left h, max_eq_right h]
    have he : d*(k-j) = d*j + d*(k-j-j) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [he, pow_add, pow_add, ← Real.goldenRatio_mul_goldenConj, mul_pow]
    ring
  · have h' : k-j≤j := by omega
    rw [min_eq_right h', max_eq_left h']
    have he : d*j = d*(k-j) + d*(j-(k-j)) := by
      rw [← Nat.mul_add]; congr 1; omega
    nth_rw 1 2 [he]
    simp only [pow_add, ← Real.goldenRatio_mul_goldenConj, mul_pow]
    ring

theorem stridePair_prod (d k j : ℕ) (hj:j≤k) (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) :
    ((stridePair d k sgn j).2 : ℝ) =
    ((sgn:ℝ)*φ^(d*j)*ψ^(d*(k-j))) * ((sgn:ℝ)*ψ^(d*j)*φ^(d*(k-j))) := by
  have he : d*k = d*j+d*(k-j) := by rw [← Nat.mul_add]; congr 1; omega
  simp only [stridePair, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [he, ← Real.goldenRatio_mul_goldenConj, pow_add, mul_pow, mul_pow]
  rcases hs with rfl|rfl <;> push_cast <;> ring

theorem strideRec_root (d k j : ℕ) (hj:j≤k) (sgn : ℤ) (hs:sgn=1 ∨ sgn= -1) :
    evalRec ((sgn : ℝ)*φ^(d*j)*ψ^(d*(k-j))) (strideRec d k sgn)=0 := by
  apply eval_zero_of_mem _ (stridePair d k sgn j)
  · apply List.mem_map.mpr
    exact ⟨j, by simp; omega, rfl⟩
  · rw [stridePair_sum d k j hj sgn, stridePair_prod d k j hj sgn hs]
    ring


theorem stridePair_nonzero (d k j : ℕ) (hd:0<d) (hj:j≤k) (sgn:ℤ)
    (hs:sgn=1 ∨ sgn= -1) (hc:j=k-j → sgn*(-1)^(d*j)= -1) :
    1 - (stridePair d k sgn j).1 + (stridePair d k sgn j).2 ≠ 0 := by
  by_cases h : j=k-j
  · have he : d * (max j (k-j) - min j (k-j)) = 0 := by rw [← h]; simp
    simp only [stridePair, he, luc]
    rw [← h, min_self, hc h]
    rcases neg_one_pow_eq_or (R:=ℤ) (d*k) with h'|h' <;> rw [h'] <;> norm_num
  · have hz : 0 < d * (max j (k-j) - min j (k-j)) := by
      apply Nat.mul_pos hd
      omega
    have hl : luc (d * (max j (k-j) - min j (k-j))) = 1 ∨
        3 ≤ luc (d * (max j (k-j) - min j (k-j))) := by
      by_cases hh : d * (max j (k-j) - min j (k-j)) = 1
      · simp [hh,luc]
      · exact Or.inr (luc_ge _ (by omega))
    simp only [stridePair]
    rcases neg_one_pow_eq_or (R:=ℤ) (d * min j (k-j)) with h1|h1 <;> rw [h1] <;>
      rcases neg_one_pow_eq_or (R:=ℤ) (d*k) with h2|h2 <;> rw [h2] <;>
      rcases hs with rfl|rfl <;> rcases hl with h3|h3 <;> omega

theorem strideRec_nonzero (d k : ℕ) (hd:0<d) (sgn:ℤ)
    (hs:sgn=1 ∨ sgn= -1) (hc:∀ j≤k, j=k-j → sgn*(-1)^(d*j)= -1) :
    evalRec (1:ℤ) (strideRec d k sgn) ≠ 0 := by
  have H : ∀ q ∈ strideRec d k sgn, 1-q.1+q.2 ≠ 0 := by
    intro q hq
    unfold strideRec at hq
    rcases List.mem_map.mp hq with ⟨j,hj,rfl⟩
    rw [List.mem_range] at hj
    exact stridePair_nonzero d k j hd (by omega) sgn hs (hc j (by omega))
  generalize he : strideRec d k sgn = qs at H ⊢
  clear he
  induction qs with
  | nil => simp [evalRec]
  | cons p ps ih =>
    obtain ⟨c,s⟩ := p
    simpa [evalRec, H (c,s) (by simp)] using ih (fun q hq => H q (by simp [hq]))

theorem stride_expand (d k : ℕ) (sgn : ℤ) (i : ℕ) :
    (sgn:ℝ)^i * (Nat.fib (d*i) : ℝ)^k =
      ∑ j ∈ range (k+1), (((Real.sqrt 5 : ℝ)⁻¹)^k * (-1:ℝ)^(j+k) *
            (k.choose j : ℝ)) * ((sgn:ℝ)*φ^(d*j)*ψ^(d*(k-j)))^i := by
  rw [Real.coe_fib_eq, div_pow, sub_pow, div_eq_mul_inv, mul_comm _ ((Real.sqrt 5 : ℝ)^k)⁻¹]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_pow, ← pow_mul, ← inv_pow]
  rw [show (d*i)*j=(d*j)*i by ring, show (d*i)*(k-j)=(d*(k-j))*i by ring]
  ring

theorem strideRec_annihilator_real (d k : ℕ) (sgn : ℤ) (hs:sgn=1 ∨ sgn= -1) (i:ℕ) :
    applyRec (strideRec d k sgn) (fun j => (sgn:ℝ)^j * (Nat.fib (d*j):ℝ)^k) i = 0 := by
  simp_rw [stride_expand d k sgn]
  rw [rec_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [rec_geom, strideRec_root d k j (by simpa using Nat.lt_succ_iff.mp (mem_range.mp hj)) sgn hs, zero_mul]

theorem strideRec_annihilator (d k : ℕ) (sgn : ℤ) (hs:sgn=1 ∨ sgn= -1) (i:ℕ) :
    applyRec (strideRec d k sgn) (fun j => sgn^j * (Nat.fib (d*j):ℤ)^k) i = 0 := by
  have H := rec_map (Int.castRingHom ℝ) (strideRec d k sgn)
    (fun j => sgn^j * (Nat.fib (d*j):ℤ)^k) i
  change (↑(applyRec (strideRec d k sgn) (fun j => sgn^j * (Nat.fib (d*j):ℤ)^k) i):ℝ) = _ at H
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at H
  rw [strideRec_annihilator_real d k sgn hs i] at H
  exact_mod_cast H


theorem strideRec_nonzero_odd (d k:ℕ) (hd:0<d) (hk:Odd k) (sgn:ℤ)
    (hs:sgn=1 ∨ sgn= -1) : evalRec (1:ℤ) (strideRec d k sgn) ≠ 0 := by
  apply strideRec_nonzero d k hd sgn hs
  intro j hj he
  rcases hk with ⟨t,ht⟩
  omega

theorem strideRec_nonzero_favorable (d k:ℕ) (hd:0<d) (sgn:ℤ)
    (hs:sgn=1 ∨ sgn= -1) (hf: sgn*(-1)^(d*(k/2)) = -1) :
    evalRec (1:ℤ) (strideRec d k sgn) ≠ 0 := by
  apply strideRec_nonzero d k hd sgn hs
  intro j hj he
  have hh : j=k/2 := by omega
  rwa [hh]

theorem strideRec_nonzero_unsigned_even (d k:ℕ) (hd:0<d)
    (hf: Odd (d*(k/2))) : evalRec (1:ℤ) (strideRec d k 1) ≠ 0 := by
  apply strideRec_nonzero_favorable d k hd 1 (Or.inl rfl)
  simpa using hf.neg_one_pow (α:=ℤ)

def favorableSign (d k:ℕ) : ℤ := -(-1)^(d*(k/2))

theorem favorableSign_cases (d k:ℕ) : favorableSign d k = 1 ∨ favorableSign d k = -1 := by
  unfold favorableSign
  rcases neg_one_pow_eq_or (R:=ℤ) (d*(k/2)) with h|h <;> rw [h] <;> norm_num

theorem strideRec_nonzero_favorableSign (d k:ℕ) (hd:0<d) :
    evalRec (1:ℤ) (strideRec d k (favorableSign d k)) ≠ 0 := by
  apply strideRec_nonzero_favorable d k hd _ (favorableSign_cases d k)
  unfold favorableSign
  rcases neg_one_pow_eq_or (R:=ℤ) (d*(k/2)) with h|h <;> rw [h] <;> norm_num

end FibStride
