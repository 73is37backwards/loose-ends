module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
@[expose] public section

namespace MelzakCylinder

open Finset Matrix

noncomputable section

/-- Real discrete cosine transform, with half-offset sampling. -/
def dct (N j i : ℕ) : ℝ :=
  Real.cos ((Real.pi * (j:ℝ)/(N:ℝ))*((i:ℝ)+1/2))

@[simp] theorem dct_zero (N i : ℕ) : dct N 0 i = 1 := by simp [dct]

theorem dct_abs_le_one (N j i : ℕ) : |dct N j i| ≤ 1 := Real.abs_cos_le_one _

/-- The nonzero cosine frequencies below twice the sample count have zero sum.
The proof telescopes a sine difference, including odd frequencies. -/
theorem dct_sum_zero {N j : ℕ} (hN : 0 < N) (hj : 0 < j) (h2j : j < 2*N) :
    ∑ i ∈ range N, dct N j i = 0 := by
  let a := Real.pi*(j:ℝ)/(N:ℝ)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hjR : (0:ℝ) < j := by exact_mod_cast hj
  have h2jR : (j:ℝ) < 2*(N:ℝ) := by exact_mod_cast h2j
  have ha0 : 0 < a/2 := by dsimp [a]; positivity [Real.pi_pos]
  have haπ : a/2 < Real.pi := by
    dsimp [a]
    rw [div_div, div_lt_iff₀ (by positivity : 0 < (N:ℝ)*2)]
    nlinarith [mul_lt_mul_of_pos_left h2jR Real.pi_pos]
  have hspos := Real.sin_pos_of_pos_of_lt_pi ha0 haπ
  let F : ℕ → ℝ := fun i => Real.sin (a*(i:ℝ))
  have hterm (i : ℕ) : 2*Real.sin (a/2)*dct N j i = F (i+1)-F i := by
    dsimp [dct,F]
    change 2*Real.sin (a/2)*Real.cos (a*((i:ℝ)+1/2)) = _
    push_cast
    rw [show a*((i:ℝ)+1) = a*((i:ℝ)+1/2)+a/2 by ring,
      show a*(i:ℝ) = a*((i:ℝ)+1/2)-a/2 by ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hFN : F N = 0 := by
    dsimp [F,a]
    rw [div_mul_cancel₀ _ hNR.ne', mul_comm]
    exact Real.sin_nat_mul_pi j
  have hF0 : F 0 = 0 := by simp [F]
  have hsum : 2*Real.sin (a/2)*(∑ i ∈ range N, dct N j i) = 0 := by
    rw [mul_sum]
    simp_rw [hterm]
    rw [sum_range_sub, hFN,hF0,sub_self]
  have hh : 2*Real.sin (a/2) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hsum).resolve_left hh

private theorem dct_pair_sum_ordered {N j l : ℕ} (hN : 0<N)
    (hj : 0<j) (hl : l<N) (hjl : j≤l) :
    ∑ i ∈ range N, dct N j i*dct N l i = if j=l then (N:ℝ)/2 else 0 := by
  have hadd : j+l<2*N := by omega
  have hsadd := dct_sum_zero hN (show 0<j+l by omega) hadd
  have hterm (i : ℕ) :
      2*(dct N j i*dct N l i) = dct N (j+l) i+dct N (l-j) i := by
    unfold dct
    rw [show (Real.pi*((j+l:ℕ):ℝ)/(N:ℝ))*((i:ℝ)+1/2) =
      (Real.pi*(j:ℝ)/(N:ℝ))*((i:ℝ)+1/2) +
      (Real.pi*(l:ℝ)/(N:ℝ))*((i:ℝ)+1/2) by push_cast; ring,
      show (Real.pi*((l-j:ℕ):ℝ)/(N:ℝ))*((i:ℝ)+1/2) =
      (Real.pi*(l:ℝ)/(N:ℝ))*((i:ℝ)+1/2) -
      (Real.pi*(j:ℝ)/(N:ℝ))*((i:ℝ)+1/2) by rw [Nat.cast_sub hjl]; ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hsum : 2*(∑ i ∈ range N, dct N j i*dct N l i) =
      (∑ i ∈ range N, dct N (j+l) i)+(∑ i ∈ range N, dct N (l-j) i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hterm i
  rw [hsadd,zero_add] at hsum
  by_cases he : j=l
  · subst l
    simp only [Nat.sub_self,dct_zero,sum_const,card_range,nsmul_eq_mul,mul_one] at hsum
    simp
    linarith
  · have hs := dct_sum_zero hN (show 0<l-j by omega) (show l-j<2*N by omega)
    rw [hs] at hsum
    simp only [ite_eq_right he]
    linarith

/-- Orthogonality of every pair of positive frequencies below N. -/
theorem dct_pair_sum {N j l : ℕ} (hN : 0<N)
    (hj : 0<j) (hjN : j<N) (hl : 0<l) (hlN : l<N) :
    ∑ i ∈ range N, dct N j i*dct N l i = if j=l then (N:ℝ)/2 else 0 := by
  by_cases h : j≤l
  · exact dct_pair_sum_ordered hN hj hlN h
  · have h' : l≤j := by omega
    calc
      _ = ∑ i ∈ range N, dct N l i*dct N j i := sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = _ := by
        rw [dct_pair_sum_ordered hN hl hjN h']
        simp [eq_comm]

/-- The full square orthogonal DCT matrix; its constant column is normalized
separately. -/
def dctMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  if j.val=0 then Real.sqrt (1/(N:ℝ)) else Real.sqrt (2/(N:ℝ))*dct N j.val i.val

private theorem dct_fin_sum_zero {N : ℕ} (hN : 0<N) (j : Fin N) (hj : j.val ≠ 0) :
    ∑ i : Fin N, dct N j.val i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact dct_sum_zero hN (Nat.pos_of_ne_zero hj) (by omega)

/-- Checked column orthogonality of the actual DCT matrix. -/
theorem dctMatrix_col {N : ℕ} (hN : 0<N) (j l : Fin N) :
    ∑ i : Fin N, dctMatrix N i j*dctMatrix N i l = if j=l then 1 else 0 := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hs1 : (Real.sqrt (1/(N:ℝ)))^2 = 1/(N:ℝ) := Real.sq_sqrt (by positivity)
  have hs2 : (Real.sqrt (2/(N:ℝ)))^2 = 2/(N:ℝ) := Real.sq_sqrt (by positivity)
  by_cases hj : j.val=0
  · by_cases hl : l.val=0
    · have he : j=l := Fin.ext (hj.trans hl.symm)
      simp only [dctMatrix,ite_eq_left hj,ite_eq_left hl,ite_eq_left he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← pow_two,hs1]
      field_simp
    · have he : j≠l := by intro h; exact hl (h ▸ hj)
      simp only [dctMatrix,ite_eq_left hj,ite_eq_right hl,ite_eq_right he]
      simp_rw [← mul_assoc]
      rw [← mul_sum,dct_fin_sum_zero hN l hl,mul_zero]
  · by_cases hl : l.val=0
    · have he : j≠l := by intro h; exact hj (h.symm ▸ hl)
      simp only [dctMatrix,ite_eq_right hj,ite_eq_left hl,ite_eq_right he]
      calc
        _ = ∑ i : Fin N, (Real.sqrt (2/(N:ℝ))*Real.sqrt (1/(N:ℝ)))*dct N j.val i.val := by
          apply sum_congr rfl; intro i _; ring
        _ = _ := by rw [← mul_sum,dct_fin_sum_zero hN j hj,mul_zero]
    · have hpair : ∑ i : Fin N, dct N j.val i.val*dct N l.val i.val =
          if j=l then (N:ℝ)/2 else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => dct N j.val i*dct N l.val i),dct_pair_sum hN (Nat.pos_of_ne_zero hj) j.isLt
          (Nat.pos_of_ne_zero hl) l.isLt]
        simp [Fin.ext_iff]
      simp only [dctMatrix,ite_eq_right hj,ite_eq_right hl]
      calc
        _ = ∑ i : Fin N, (Real.sqrt (2/(N:ℝ)))^2*(dct N j.val i.val*dct N l.val i.val) := by
          apply sum_congr rfl; intro i _; ring
        _ = _ := by
          rw [← mul_sum,hs2,hpair]
          split_ifs with h
          · field_simp
          · ring

/-- The full DCT matrix really is orthogonal on both sides, by square-matrix
left/right inverse equivalence over the reals. -/
theorem dctMatrix_transpose_mul {N : ℕ} (hN : 0<N) :
    (dctMatrix N)ᵀ * dctMatrix N = 1 := by
  ext j l
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact dctMatrix_col hN j l

theorem dctMatrix_mul_transpose {N : ℕ} (hN : 0<N) :
    dctMatrix N * (dctMatrix N)ᵀ = 1 :=
  mul_eq_one_comm.mp (dctMatrix_transpose_mul hN)

theorem dctMatrix_row {N : ℕ} (hN : 0<N) (i k : Fin N) :
    ∑ j : Fin N, dctMatrix N i j*dctMatrix N k j = if i=k then 1 else 0 := by
  have hh := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => A i k)
    (dctMatrix_mul_transpose hN)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using hh

end
end MelzakCylinder
