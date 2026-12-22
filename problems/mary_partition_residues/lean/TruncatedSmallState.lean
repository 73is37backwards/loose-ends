module

public import problems.mary_partition_residues.lean.TruncatedEigen

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem digitT_map (f : R→+*S) (m n r : ℕ) (hn : 0<n) (x : R) (v : Fin n→R) :
    (fun i=>f (digitT m n r x v hn i))=
      digitT m n r (f x) (fun i=>f (v i)) hn := by
  unfold digitT
  rw [← low_map]
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,zeroR_map,
    lift_map,map_digitAR,map_digitDR]

/-- Reducing the modulus of both coordinates commutes with the digit action. -/
def reduceState (m d e n : ℕ) (he : e∣d) (s : State m d n) : State m e n :=
  (ZMod.castHom (Nat.mul_dvd_mul_left m he) (ZMod (m*e)) s.1,
   fun i=>ZMod.castHom he (ZMod e) (s.2 i))

theorem reduce_mulLift (m d e : ℕ) [NeZero d] (he : e∣d) (x : ZMod d) :
    ZMod.castHom (Nat.mul_dvd_mul_left m he) (ZMod (m*e)) (mulLift m d x)=
       mulLift m e (ZMod.castHom he (ZMod e) x) := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [mulLift_natCast,map_natCast,map_natCast,mulLift_natCast]

theorem reduceState_step (m d e n r : ℕ) [NeZero d] [NeZero m] (he : e∣d)
    (hn : 0<n) (s : State m d n) :
    reduceState m d e n he (step m d n r hn s) =
      step m e n r hn (reduceState m d e n he s) := by
  let : NeZero (m*d) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne d)⟩
  unfold reduceState step
  congr 1
  · change ZMod.castHom (Nat.mul_dvd_mul_left m he) (ZMod (m*e))
      (((r+1:ℕ):ZMod (m*d))*s.1+mulLift m d (s.2 ⟨0,hn⟩)) =
      ((r+1:ℕ):ZMod (m*e))*ZMod.castHom (Nat.mul_dvd_mul_left m he) (ZMod (m*e)) s.1+
      mulLift m e (ZMod.castHom he (ZMod e) (s.2 ⟨0,hn⟩))
    rw [map_add,map_mul,map_natCast,reduce_mulLift]
  · rw [digitT_map]
    congr 1
    obtain ⟨x,hx⟩ := ZMod.natCast_zmod_surjective s.1
    rw [← hx]
    simp [reduce]

theorem reduceState_iterate (m d e n r : ℕ) [NeZero d] [NeZero m] (he : e∣d)
    (hn : 0<n) (N : ℕ) (s : State m d n) :
    reduceState m d e n he ((step m d n r hn)^[N] s)=
      (step m e n r hn)^[N] (reduceState m d e n he s) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',reduceState_step,ih]

theorem digitT_coeff_zero (m n r : ℕ) (hn : 1<n) (x : R) (v : Fin n→R) :
    digitT m n r x v (by omega) ⟨0,by omega⟩ =
      (tri m:R)*v ⟨0,by omega⟩ + (m:R)*(m:R)*v ⟨1,hn⟩ +
      (tri r:R)*x + (m:R)*(r:R)*v ⟨0,by omega⟩ := by
  unfold digitT low
  rw [coeff_add,coeff_add,mul_coeff_zero,mul_coeff_zero,mul_coeff_zero,
    coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,one_mul,
    zeroR_coeff_zero_exact,coeff_C_zero,coeff_C_zero,digitAR_coeff_zero,digitDR_coeff_zero]
  have h0 := congrFun (low_lift v) ⟨0,by omega⟩
  have h1 := congrFun (low_lift v) ⟨1,hn⟩
  change (lift v).coeff 0=v ⟨0,by omega⟩ at h0
  change (lift v).coeff 1=v ⟨1,hn⟩ at h1
  rw [h0,h1]
  ring

theorem digitT_char2_pair (m n r : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hr : Even r) (hn : 1<n) (x : ZMod 2) (v : Fin n→ZMod 2) :
    digitT m n r x v (by omega) ⟨1,hn⟩ =
      digitT m n r x v (by omega) ⟨0,by omega⟩ := by
  unfold digitT low
  rw [hm.natCast_zmod_two,zero_mul,C_0,zero_mul,add_zero]
  rw [coeff_add,coeff_add,coeff_mul,mul_coeff_zero,coeff_C_mul,coeff_C_mul]
  simp only [Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero]
  simp [coeff_one_add_X_pow,hr.natCast_zmod_two,
    zeroR_char2_const m hm hc,zeroR_char2_linear_coeff m hm hc,
    digitAR_even_coeff_eq r hr]

/-- On modulo 4 the zero step acts on the constant by c, since m is even. -/
theorem zeroT_mod4_const (m n : ℕ) (hm : 2∣m) (hn : 1<n) (v : Fin n→ZMod 4) :
    zeroT m n v ⟨0,by omega⟩ = (tri m:ZMod 4)*v ⟨0,by omega⟩ := by
  unfold zeroT low
  rw [zeroR_coeff_zero_exact]
  have hzero : (m:ZMod 4)*(m:ZMod 4)=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    obtain ⟨k,rfl⟩ := hm
    exact ⟨k*k,by ring⟩
  rw [hzero,zero_mul,zero_add]
  exact congrArg ((tri m:ZMod 4)*·) (congrFun (low_lift v) ⟨0,by omega⟩)

/-- Modulo 8 the zero step acts on the constant by c+4 whenever the linear
coefficient agrees in parity with the constant coefficient. -/
theorem zeroT_mod8_const (m n : ℕ) (hm : m%8=2) (hn : 1<n) (v : Fin n→ZMod 8)
    (hp : ZMod.castHom (by decide : 2∣8) (ZMod 2) (v ⟨1,hn⟩)=
      ZMod.castHom (by decide : 2∣8) (ZMod 2) (v ⟨0,by omega⟩)) :
    zeroT m n v ⟨0,by omega⟩ =
      ((tri m:ZMod 8)+4)*v ⟨0,by omega⟩ := by
  unfold zeroT low
  rw [zeroR_coeff_zero_exact]
  have hsq : (m:ZMod 8)*(m:ZMod 8)=4 := by
    rw [← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff (m*m) 4 8).mpr
    change (m*m)%8=4%8
    rw [Nat.mul_mod,hm]
  rw [hsq]
  have h0 := congrFun (low_lift v) ⟨0,by omega⟩
  have h1 := congrFun (low_lift v) ⟨1,hn⟩
  change (lift v).coeff 0=v ⟨0,by omega⟩ at h0
  change (lift v).coeff 1=v ⟨1,hn⟩ at h1
  rw [h0,h1]
  have h4 : 4*v ⟨1,hn⟩ = 4*v ⟨0,by omega⟩ := by
    obtain ⟨a,ha⟩ := ZMod.natCast_zmod_surjective (v ⟨1,hn⟩)
    obtain ⟨b,hb⟩ := ZMod.natCast_zmod_surjective (v ⟨0,by omega⟩)
    rw [← ha,← hb] at hp ⊢
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at hp
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff (4*a) (4*b) 8).mpr (hp.mul_left' 4)
  rw [h4]
  ring

end EvenAry.Truncated
