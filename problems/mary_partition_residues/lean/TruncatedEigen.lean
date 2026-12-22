module

public import problems.mary_partition_residues.lean.TruncatedProjection

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

variable {R : Type*} [CommRing R]

theorem compY_coeff_zero (m : ℕ) (p : R[X]) :
    (p.comp (digitYR m)).coeff 0=p.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_comp,digitYR_factor,eval_mul,eval_X,zero_mul,← coeff_zero_eq_eval_zero]

theorem compY_coeff_one (m : ℕ) (p : R[X]) :
    (p.comp (digitYR m)).coeff 1=(m:R)*p.coeff 1 := by
  let q : R[X] := C (p.coeff 0)+C (p.coeff 1)*X
  have hd : (X^2:R[X])∣p-q := by
    rw [X_pow_dvd_iff]
    intro i hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> simp [q]
  have hc : (X^2:R[X])∣p.comp (digitYR m)-q.comp (digitYR m) := by
    rw [← sub_comp]
    obtain ⟨v,hv⟩ := hd
    rw [hv,mul_comp,pow_comp,X_comp,digitYR_factor,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh := (X_pow_dvd_iff.mp hc) 1 (by decide)
  rw [coeff_sub,sub_eq_zero] at hh
  rw [hh]
  unfold q
  rw [add_comp,C_comp,mul_comp,C_comp,X_comp,coeff_add,coeff_C,coeff_C_mul,
    digitYR_factor,coeff_X_mul,digitDR_coeff_zero]
  simp [mul_comm]

theorem zeroR_coeff_zero_exact (m : ℕ) (p : R[X]) :
    (zeroR m p).coeff 0=(m:R)*(m:R)*p.coeff 1+(tri m:R)*p.coeff 0 := by
  unfold zeroR
  rw [coeff_add,mul_coeff_zero,mul_coeff_zero,coeff_C_zero,coeff_divX,
    compY_coeff_one,compY_coeff_zero,digitAR_coeff_zero]
  ring

theorem digitAR_sum (m : ℕ) :
    (digitAR m : R[X]) = ∑ j ∈ range m, C (j+1:R)*(1+X)^(m-1-j) := by
  unfold digitAR
  rw [digitA_sum,Polynomial.map_sum]
  apply sum_congr rfl
  intro j hj
  simp [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add]

theorem digitAR_even_coeff_eq (m : ℕ) (hm : Even m) :
    (digitAR m : (ZMod 2)[X]).coeff 1=(digitAR m : (ZMod 2)[X]).coeff 0 := by
  rw [digitAR_sum,finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [coeff_C_mul,coeff_C_mul,coeff_one_add_X_pow,coeff_one_add_X_pow]
  simp only [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,mul_one]
  have h : ((m-1-j:ℕ):ZMod 2) = (j+1:ℕ) := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq]
    obtain ⟨k,hk⟩ := hm
    omega
  rw [h]
  push_cast
  exact (by decide : ∀ x:ZMod 2,x*x=x) _

theorem zeroR_char2_linear_coeff (m : ℕ) (hm : Even m) (hc : Odd (tri m))
    (p : (ZMod 2)[X]) : (zeroR m p).coeff 1=p.coeff 0 := by
  unfold zeroR
  rw [hm.natCast_zmod_two,C_0,zero_mul,zero_add]
  rw [coeff_mul]
  simp only [Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero]
  simp [compY_coeff_zero,compY_coeff_one,hm.natCast_zmod_two,digitAR_even_coeff_eq m hm,
    digitAR_coeff_zero,hc.natCast_zmod_two]

theorem zeroT_char2_linear_coeff (m n : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 1<n) (v : Fin n→ZMod 2) :
    zeroT m n v ⟨1,hn⟩=v ⟨0,by omega⟩ := by
  unfold zeroT low
  rw [zeroR_char2_linear_coeff m hm hc]
  exact congrFun (low_lift v) ⟨0,by omega⟩

theorem fixed_H_linear_parity (m n a : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 1<n) (ha : 1≤a) (H : Fin n→ZMod (2^a))
    (hH0 : H ⟨0,by omega⟩=1)
    (lam : ZMod (2^a)) (hH : zeroT m n H = lam • H) (hlam : red2 a ha lam=1) :
    red2 a ha (H ⟨1,hn⟩)=1 := by
  have hmap := congrFun (zeroT_map (red2 a ha) m n H) ⟨1,hn⟩
  rw [zeroT_char2_linear_coeff m n hm hc hn] at hmap
  rw [hH] at hmap
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,hlam,one_mul,hH0,map_one] at hmap
  exact hmap

/-- Stable-line eigenvalue and its coefficient formula. -/
theorem stable_eigen (m n a N : ℕ) (hn : 1<n)
    (h : (m:ZMod (2^a))^n=0) (H : Fin n→ZMod (2^a))
    (h0 : H ⟨0,by omega⟩=1)
    (hfix : (zeroLin (ZMod (2^a)) m n h ^ N) H=H)
    (hline : ∀ v, (zeroLin (ZMod (2^a)) m n h ^ N) v=v → v=v ⟨0,by omega⟩ • H) :
    ∃ lam : ZMod (2^a), zeroT m n H=lam • H ∧
       lam=(m:ZMod (2^a))*(m:ZMod (2^a))*H ⟨1,hn⟩+(tri m:ZMod (2^a)) := by
  let L := zeroLin (ZMod (2^a)) m n h
  have hp : (L^N) (L H)=L H := by
    have he : L^N*L=L*L^N := (Commute.refl L).pow_left N
    change (L^N*L) H = _
    rw [he,mul_apply_eq_comp,hfix]
  have hv := hline (L H) hp
  rw [zeroLin_apply] at hv
  refine ⟨zeroT m n H ⟨0,by omega⟩,hv,?_⟩
  unfold zeroT low
  rw [zeroR_coeff_zero_exact]
  have h1 := congrFun (low_lift H) ⟨1,hn⟩
  have hzero := congrFun (low_lift H) ⟨0,by omega⟩
  change (lift H).coeff 1=H ⟨1,hn⟩ at h1
  change (lift H).coeff 0=H ⟨0,by omega⟩ at hzero
  rw [h1,hzero,h0,mul_one]

end EvenAry.Truncated
