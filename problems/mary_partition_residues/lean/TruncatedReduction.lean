module

public import problems.mary_partition_residues.lean.TruncatedState

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem low_map (f : R→+*S) (n : ℕ) (p : R[X]) :
    low n (p.map f)=fun i => f (low n p i) := by
  ext i; simp [low,coeff_map]

theorem lift_map (f : R→+*S) {n : ℕ} (v : Fin n→R) :
    (lift v).map f=lift (fun i => f (v i)) := by
  unfold lift
  simp [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]

theorem map_digitAR (f : R→+*S) (m : ℕ) : (digitAR m : R[X]).map f=digitAR m := by
  unfold digitAR
  simp only [Polynomial.map_map]
  congr 1
  ext a
  simp

theorem map_digitDR (f : R→+*S) (m : ℕ) : (digitDR m : R[X]).map f=digitDR m := by
  unfold digitDR
  simp only [Polynomial.map_map]
  congr 1
  ext a
  simp

theorem map_digitYR (f : R→+*S) (m : ℕ) : (digitYR m : R[X]).map f=digitYR m := by
  unfold digitYR
  simp only [Polynomial.map_map]
  congr 1
  ext a
  simp

theorem map_divX_poly (f : R→+*S) (p : R[X]) :
    p.divX.map f=(p.map f).divX := by ext i; simp [coeff_divX,coeff_map]

theorem zeroR_map (f : R→+*S) (m : ℕ) (p : R[X]) :
    (zeroR m p).map f=zeroR m (p.map f) := by
  unfold zeroR
  simp [Polynomial.map_add,Polynomial.map_mul,map_divX_poly,map_comp,map_digitAR,map_digitYR]

theorem zeroT_map (f : R→+*S) (m n : ℕ) (v : Fin n→R) :
    (fun i => f (zeroT m n v i))=zeroT m n (fun i => f (v i)) := by
  unfold zeroT
  rw [← low_map,zeroR_map,lift_map]

/-- Initial coefficients below a specified cutoff vanish. -/
def cutZero {n : ℕ} (v : Fin n→R) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → v i=0

theorem cutZero_dvd_lift {n k : ℕ} (v : Fin n→R) (h : cutZero v k) (hk : k≤n) :
    X^k ∣ lift v := by
  rw [X_pow_dvd_iff]
  intro i hi
  have he := congrFun (low_lift v) ⟨i,lt_of_lt_of_le hi hk⟩
  exact he.trans (h _ hi)

theorem cutZero_all {n k : ℕ} (v : Fin n→R) (h : cutZero v k) (hk : n≤k) :
    v=0 := by
  funext i
  exact h i (lt_of_lt_of_le i.isLt hk)

theorem digitYR_dvd_sq (m : ℕ) (hm : Even m) :
    (X^2 : (ZMod 2)[X]) ∣ (digitYR m) := by
  rw [digitYR_factor]
  have hd : (X:(ZMod 2)[X])∣digitDR m := by
    rw [← pow_one (X:(ZMod 2)[X]),X_pow_dvd_iff]
    intro i hi
    have : i=0 := by omega
    subst i
    rw [digitDR_coeff_zero]
    exact hm.natCast_zmod_two
  obtain ⟨p,hp⟩ := hd
  refine ⟨p,?_⟩
  rw [hp,pow_two,mul_assoc]

theorem zeroR_char2_dvd (m k : ℕ) (hm : Even m) (p : (ZMod 2)[X]) (hp : X^k∣p) :
    X^(2*k) ∣ zeroR m p := by
  obtain ⟨q,rfl⟩ := hp
  have hd : X^(2*k) ∣ ((X^k*q).comp (digitYR m)) := by
    rw [mul_comp,pow_comp,X_comp,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (digitYR_dvd_sq m hm) _) _
  unfold zeroR
  rw [hm.natCast_zmod_two,C_0,zero_mul,zero_add]
  exact dvd_mul_of_dvd_right hd _

theorem zeroT_char2_grow (m n k : ℕ) (hm : Even m) (v : Fin n→ZMod 2)
    (hv : cutZero v k) : cutZero (zeroT m n v) (2*k) := by
  by_cases hk : k≤n
  · have hd := zeroR_char2_dvd m k hm (lift v) (cutZero_dvd_lift v hv hk)
    intro i hi
    exact (X_pow_dvd_iff.mp hd) i hi
  · have hv' : v=0 := cutZero_all v hv (by omega)
    rw [hv']
    simp [zeroT,lift_zero,zeroR_zero,cutZero,low]

theorem zeroR_char2_const (m : ℕ) (hm : Even m) (hc : Odd (tri m)) (p : (ZMod 2)[X]) :
    (zeroR m p).coeff 0=p.coeff 0 := by
  unfold zeroR
  rw [hm.natCast_zmod_two,C_0,zero_mul,zero_add,mul_coeff_zero,digitAR_coeff_zero,
    hc.natCast_zmod_two,one_mul,coeff_zero_eq_eval_zero,eval_comp]
  have hy : (digitYR m : (ZMod 2)[X]).eval 0=0 := by
    rw [digitYR_factor,eval_mul,eval_X,zero_mul]
  rw [hy,← coeff_zero_eq_eval_zero]

theorem zeroT_char2_const (m n : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 0<n) (v : Fin n→ZMod 2) :
    zeroT m n v ⟨0,hn⟩=v ⟨0,hn⟩ := by
  unfold zeroT low
  rw [zeroR_char2_const m hm hc]
  exact congrFun (low_lift v) ⟨0,hn⟩

theorem zeroT_char2_iterate_cut (m n k : ℕ) (hm : Even m) (v : Fin n→ZMod 2)
    (hv : cutZero v 1) : cutZero ((zeroT m n)^[k] v) (2^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact zeroT_char2_grow m n (2^k) hm _ ih

theorem zeroT_char2_iterate_zero (m n k : ℕ) (hm : Even m) (hn : 0<n)
    (hk : n≤2^k) (v : Fin n→ZMod 2) (hv : v ⟨0,hn⟩=0) :
    (zeroT m n)^[k] v=0 := by
  apply cutZero_all _ (zeroT_char2_iterate_cut m n k hm v ?_) hk
  intro i hi
  have he : i=⟨0,hn⟩ := Fin.ext (by change i.val=0; omega)
  rw [he,hv]

theorem zeroT_char2_iterate_const (m n k : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 0<n) (v : Fin n→ZMod 2) :
    (zeroT m n)^[k] v ⟨0,hn⟩=v ⟨0,hn⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',zeroT_char2_const m n hm hc hn,ih]

end EvenAry.Truncated
