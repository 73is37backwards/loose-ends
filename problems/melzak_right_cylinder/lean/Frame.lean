module
public import problems.melzak_right_cylinder.lean.Defs
public import problems.melzak_right_cylinder.lean.Fourier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace MelzakCylinder

open Finset Matrix
open scoped RealInnerProductSpace

noncomputable section

/-- A regular-simplex tight frame with uniformly flat coordinate entries. -/
structure FlatFrame (n : ℕ) where
  ν : Fin (n+1) → E n
  norm_one : ∀ i, ‖ν i‖ = 1
  sum_zero : ∑ i, ν i = 0
  inner_eq : ∀ i j, inner ℝ (ν i) (ν j) = if i=j then 1 else -(1/(n:ℝ))
  reconstruct : ∀ v, ∑ i, inner ℝ (ν i) v • ν i = (((n+1:ℕ):ℝ)/(n:ℝ)) • v
  flat : ∀ i j, |ν i j| ≤ Real.sqrt (2/(n:ℝ))

/-- Remove the constant coordinate of an orthogonal DCT row and rescale it.
This constructs the actual regular simplex in Euclidean n-space. -/
def frameVec (n : ℕ) (i : Fin (n+1)) : E n :=
  WithLp.toLp 2 (fun j : Fin n => Real.sqrt (((n+1:ℕ):ℝ)/(n:ℝ))*dctMatrix (n+1) i j.succ)

@[simp] theorem frameVec_apply (n : ℕ) (i : Fin (n+1)) (j : Fin n) :
    frameVec n i j = Real.sqrt (((n+1:ℕ):ℝ)/(n:ℝ))*dctMatrix (n+1) i j.succ := rfl

theorem euclidean_inner_sum {n : ℕ} (u v : E n) :
    inner ℝ u v = ∑ j : Fin n, u j*v j := by
  simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]

theorem euclidean_coord_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E n) (j : Fin n) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert,ha,ih]

private theorem frame_col {n : ℕ} (hn : 0<n) (j l : Fin n) :
    ∑ i : Fin (n+1), frameVec n i j*frameVec n i l =
      if j=l then (((n+1:ℕ):ℝ)/(n:ℝ)) else 0 := by
  have hN : 0<n+1 := by omega
  let r := ((n+1:ℕ):ℝ)/(n:ℝ)
  have hs : (Real.sqrt r)^2 = r := Real.sq_sqrt (by dsimp [r]; positivity)
  have hcol := dctMatrix_col hN j.succ l.succ
  simp only [Fin.succ_inj] at hcol
  change (∑ i, frameVec n i j*frameVec n i l) = if j=l then r else 0
  simp_rw [frameVec_apply]
  calc
    _ = ∑ i : Fin (n+1), (Real.sqrt r)^2*(dctMatrix (n+1) i j.succ*dctMatrix (n+1) i l.succ) := by
      apply sum_congr rfl
      intro i _
      dsimp [r]
      ring
    _ = _ := by
      rw [← mul_sum,hs,hcol]
      split_ifs <;> simp

private theorem frame_inner {n : ℕ} (hn : 0<n) (i k : Fin (n+1)) :
    inner ℝ (frameVec n i) (frameVec n k) = if i=k then 1 else -(1/(n:ℝ)) := by
  have hN : 0<n+1 := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hNR : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  let r := ((n+1:ℕ):ℝ)/(n:ℝ)
  have hs : (Real.sqrt r)^2 = r := Real.sq_sqrt (by dsimp [r]; positivity)
  have hrow := dctMatrix_row hN i k
  rw [Fin.sum_univ_succ] at hrow
  have hzero : dctMatrix (n+1) i 0*dctMatrix (n+1) k 0 = 1/((n+1:ℕ):ℝ) := by
    change Real.sqrt (1/((n+1:ℕ):ℝ))*Real.sqrt (1/((n+1:ℕ):ℝ)) = _
    rw [← pow_two,Real.sq_sqrt (by positivity)]
  rw [hzero] at hrow
  have hrowsum : ∑ j : Fin n, dctMatrix (n+1) i j.succ*dctMatrix (n+1) k j.succ =
      (if i=k then 1 else 0)-1/((n+1:ℕ):ℝ) := by linarith
  rw [euclidean_inner_sum]
  simp_rw [frameVec_apply]
  calc
    _ = ∑ j : Fin n, (Real.sqrt r)^2*(dctMatrix (n+1) i j.succ*dctMatrix (n+1) k j.succ) := by
      apply sum_congr rfl
      intro j _
      dsimp [r]
      ring
    _ = _ := by
      rw [← mul_sum,hs,hrowsum]
      dsimp [r]
      split_ifs
      · push_cast
        field_simp [hnR.ne']
        ring
      · push_cast
        field_simp [hnR.ne']
        ring

private theorem frame_sum_zero (n : ℕ) : ∑ i : Fin (n+1), frameVec n i = 0 := by
  apply PiLp.ext
  intro j
  change (∑ i ∈ (univ : Finset (Fin (n+1))), frameVec n i) j = _
  rw [euclidean_coord_sum]
  simp_rw [frameVec_apply]
  have hj : (j.succ).val≠0 := by simp
  simp only [dctMatrix,ite_eq_right hj]
  simp_rw [← mul_assoc]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i : ℕ => dct (n+1) j.succ.val i),
    dct_sum_zero (by omega) (by omega) (by omega),mul_zero,PiLp.zero_apply]

private theorem frame_reconstruct {n : ℕ} (hn : 0<n) (v : E n) :
    ∑ i : Fin (n+1), inner ℝ (frameVec n i) v • frameVec n i =
      (((n+1:ℕ):ℝ)/(n:ℝ)) • v := by
  apply PiLp.ext
  intro j
  change (∑ i ∈ (univ : Finset (Fin (n+1))), inner ℝ (frameVec n i) v • frameVec n i) j = _
  rw [euclidean_coord_sum]
  simp only [PiLp.smul_apply,smul_eq_mul,euclidean_inner_sum]
  calc
    _ = ∑ i : Fin (n+1), ∑ l : Fin n, (frameVec n i l*frameVec n i j)*v l := by
      apply sum_congr rfl
      intro i _
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      ring
    _ = ∑ l : Fin n, ∑ i : Fin (n+1), (frameVec n i l*frameVec n i j)*v l := sum_comm
    _ = ∑ l : Fin n, (if l=j then (((n+1:ℕ):ℝ)/(n:ℝ)) else 0)*v l := by
      apply sum_congr rfl
      intro l _
      rw [← sum_mul,frame_col hn]
    _ = _ := by simp [ite_mul]

private theorem frame_flat {n : ℕ} (hn : 0<n) (i : Fin (n+1)) (j : Fin n) :
    |frameVec n i j| ≤ Real.sqrt (2/(n:ℝ)) := by
  have hNR : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let r := ((n+1:ℕ):ℝ)/(n:ℝ)
  have hr : 0≤r := by dsimp [r]; positivity
  have hj : (j.succ).val≠0 := by simp
  rw [frameVec_apply]
  change |Real.sqrt r*dctMatrix (n+1) i j.succ| ≤ _
  simp only [dctMatrix,ite_eq_right hj,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt r*(Real.sqrt (2/((n+1:ℕ):ℝ))*1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (dct_abs_le_one _ _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_one,← Real.sqrt_mul hr]
      congr 1
      dsimp [r]
      field_simp [hnR.ne',hNR.ne']

/-- Existence of a genuine flat regular-simplex frame in every positive
dimension, without a flat-basis premise. -/
theorem flatFrame_exists {n : ℕ} (hn : 2≤n) : Nonempty (FlatFrame n) := by
  have hn' : 0<n := by omega
  refine ⟨⟨frameVec n, ?_, frame_sum_zero n, frame_inner hn', frame_reconstruct hn', frame_flat hn'⟩⟩
  intro i
  have hh := frame_inner hn' i i
  rw [real_inner_self_eq_norm_sq] at hh
  simp at hh
  rcases hh with hh | hh
  · exact hh
  · linarith [norm_nonneg (frameVec n i)]

/-- The tight-frame identity plus flatness forces the absolute facet-normal
mass to dominate every coordinate. -/
theorem FlatFrame.abs_inner_sum_ge {n : ℕ} (f : FlatFrame n) (hn : 0<n)
    (v : E n) (j : Fin n) :
    Real.sqrt ((n:ℝ)/2) * |v j| ≤ ∑ i : Fin (n+1), |inner ℝ (f.ν i) v| := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let r := ((n+1:ℕ):ℝ)/(n:ℝ)
  have hr : 1≤r := by dsimp [r]; rw [le_div_iff₀ hnR]; push_cast; linarith
  have hre := congrArg (fun x : E n => x j) (f.reconstruct v)
  change (∑ i ∈ (univ : Finset (Fin (n+1))), inner ℝ (f.ν i) v • f.ν i) j = _ at hre
  rw [euclidean_coord_sum] at hre
  simp only [PiLp.smul_apply,smul_eq_mul] at hre
  have hre' : ∑ i : Fin (n+1), inner ℝ (f.ν i) v * f.ν i j = r*v j := hre
  have hx : r * |v j| ≤ ∑ i : Fin (n+1), |inner ℝ (f.ν i) v| * |f.ν i j| := by
    have hh := Finset.abs_sum_le_sum_abs (fun i : Fin (n+1) => inner ℝ (f.ν i) v * f.ν i j) univ
    rw [hre',abs_mul,abs_of_nonneg (by linarith : 0≤r)] at hh
    simpa only [abs_mul] using hh
  have hy : ∑ i : Fin (n+1), |inner ℝ (f.ν i) v| * |f.ν i j| ≤
      Real.sqrt (2/(n:ℝ))*(∑ i : Fin (n+1), |inner ℝ (f.ν i) v|) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm (Real.sqrt _) (|inner ℝ (f.ν i) v|)]
    exact mul_le_mul_of_nonneg_left (f.flat i j) (abs_nonneg _)
  have hrv : |v j| ≤ r*|v j| := by
    simpa using mul_le_mul_of_nonneg_right hr (abs_nonneg (v j))
  have hv : |v j| ≤ Real.sqrt (2/(n:ℝ))*(∑ i : Fin (n+1), |inner ℝ (f.ν i) v|) :=
    hrv.trans (hx.trans hy)
  have hprod : Real.sqrt ((n:ℝ)/2)*Real.sqrt (2/(n:ℝ))=1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have he : ((n:ℝ)/2)*(2/(n:ℝ))=1 := by field_simp [hnR.ne']
    rw [he,Real.sqrt_one]
  calc
    _ ≤ Real.sqrt ((n:ℝ)/2)*(Real.sqrt (2/(n:ℝ))*(∑ i : Fin (n+1), |inner ℝ (f.ν i) v|)) :=
      mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc,hprod,one_mul]

end
end MelzakCylinder
