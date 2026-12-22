module

public import problems.mary_partition_residues.lean.TruncatedSmallState
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset
open scoped Polynomial

abbrev BinLow := State 2 16 4

def lowBin {n : ℕ} (hn : 4≤n) (s : State 2 16 n) : BinLow :=
  (s.1, fun i => s.2 ⟨i.val,by omega⟩)

theorem lowBin_step {n : ℕ} (hn : 4≤n) (r : ℕ) (s : State 2 16 n) :
    lowBin hn (step 2 16 n r (by omega) s)=step 2 16 4 r (by decide) (lowBin hn s) := by
  have hnil : (2:ZMod 16)^n=0 := by
    obtain ⟨k,hk⟩ : ∃ k,n=4+k := ⟨n-4,by omega⟩
    rw [hk,pow_add,show (2:ZMod 16)^4=0 by decide,zero_mul]
  rcases s with ⟨x,v⟩
  have hv : (lowBin hn (x,v)).2=low 4 (lift v) := by
    funext i
    have h := congrFun (low_lift v) (⟨i.val,by omega⟩:Fin n)
    exact h.symm
  apply Prod.ext
  · rfl
  · change (fun i : Fin 4 => digitT 2 n r (reduce 2 16 x) v (by omega) ⟨i.val,by omega⟩) = _
    conv_lhs => rw [← low_lift v,digitT_low 2 n r hnil (by omega)]
    change (fun i : Fin 4 => _) = digitT 2 4 r (reduce 2 16 x) (lowBin hn (x,v)).2 (by decide)
    rw [hv,digitT_low 2 4 r (by decide : (2:ZMod 16)^4=0) (by decide)]
    rfl

theorem lowBin_iter {n : ℕ} (hn : 4≤n) (r k : ℕ) (s : State 2 16 n) :
    lowBin hn ((step 2 16 n r (by omega))^[k] s) = (step 2 16 4 r (by decide))^[k] (lowBin hn s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',lowBin_step,ih,Function.iterate_succ_apply']

-- Polynomial formulas for the four low coefficients of the binary zero action.
theorem lift_four (v : Fin 4→ZMod 16) : lift v =
    C (v 0)+C (v 1)*X+C (v 2)*X^2+C (v 3)*X^3 := by
  norm_num [lift,Fin.sum_univ_succ]
  ring

theorem binaryYR : (digitYR 2 : (ZMod 16)[X])=2*X+X^2 := by
  simp [digitYR,digitY,Polynomial.map_pow]
  ring

theorem binaryAR : (digitAR 2 : (ZMod 16)[X])=3+X := by
  simp [digitAR,digitA]
  ring

theorem binaryDRone : (digitDR 1 : (ZMod 16)[X])=1 := by simp [digitDR,digitD]
theorem binaryARone : (digitAR 1 : (ZMod 16)[X])=1 := by simp [digitAR,digitA]

theorem binaryQ (v : Fin 4→ZMod 16) : (lift v).comp (digitYR 2)=
    C (v 0)+C (2*v 1)*X+C (v 1+4*v 2)*X^2+C (4*v 2+8*v 3)*X^3+
    C (v 2+12*v 3)*X^4+C (6*v 3)*X^5+C (v 3)*X^6 := by
  rw [lift_four,binaryYR]
  simp only [add_comp,mul_comp,C_comp,X_comp,pow_comp,map_add,map_mul,map_ofNat]
  ring

theorem binaryZcoeff (v : Fin 4→ZMod 16) (i : Fin 4) :
    (zeroT 2 4 v) i = (![3*v 0+4*v 1,v 0+8*v 1+8*v 2,5*v 1+4*v 2,v 1+2*v 2] : Fin 4→ZMod 16) i := by
  unfold zeroT low zeroR
  rw [binaryQ, binaryAR]
  fin_cases i <;> norm_num [coeff_add,coeff_mul,coeff_divX,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero] <;> ring_nf
  · rw [show (20:ZMod 16)=4 by decide,show (16:ZMod 16)=0 by decide,mul_zero,add_zero]
  · rw [show (18:ZMod 16)=2 by decide,show (48:ZMod 16)=0 by decide,mul_zero,add_zero]


def Zfast (v : Fin 4→ZMod 16) : Fin 4→ZMod 16 :=
  ![3*v 0+4*v 1,v 0+8*v 1+8*v 2,5*v 1+4*v 2,v 1+2*v 2]

theorem binaryZfast (v : Fin 4→ZMod 16) : zeroT 2 4 v=Zfast v := funext (binaryZcoeff v)

theorem binary_digit_one_low (x : ZMod 16) (v : Fin 4→ZMod 16) :
    digitT 2 4 1 x v (by decide)=
      ![Zfast v 0+x+2*v 0,Zfast v 1+Zfast v 0,Zfast v 2+Zfast v 1,Zfast v 3+Zfast v 2] := by
  have h (i : Fin 4) : (zeroR 2 (lift v)).coeff i.val = Zfast v i :=
    congrFun (binaryZfast v) i
  unfold digitT
  rw [pow_one,binaryARone,binaryDRone,mul_one,mul_one,add_mul,one_mul]
  funext i
  fin_cases i <;> simp only [low,coeff_add,coeff_C,ite_true,coeff_X_mul,coeff_X_mul_zero] <;> norm_num
  · exact h 0
  · exact congrArg₂ (·+·) (h 1) (h 0)
  · exact congrArg₂ (·+·) (h 2) (h 1)
  · exact congrArg₂ (·+·) (h 3) (h 2)


def ZstateZero (s : BinLow) : BinLow := (s.1+mulLift 2 16 (s.2 0),Zfast s.2)
def ZstateOne (s : BinLow) : BinLow := (2*s.1+mulLift 2 16 (s.2 0),
    ![Zfast s.2 0+(s.1.val:ZMod 16)+2*s.2 0,Zfast s.2 1+Zfast s.2 0,
      Zfast s.2 2+Zfast s.2 1,Zfast s.2 3+Zfast s.2 2])

theorem reduce_val16 (x : ZMod 32) : reduce 2 16 x=(x.val:ZMod 16) := by
  obtain ⟨a,rfl⟩:=ZMod.natCast_zmod_surjective x
  rw [ZMod.val_natCast]
  simp only [reduce,map_natCast,ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_mod_of_dvd a (by decide : 16∣32)).symm

theorem step_zero_fast (s : BinLow) : step 2 16 4 0 (by decide) s=ZstateZero s := by
  apply Prod.ext
  · rw [step_zero_first]; rfl
  · rw [step_zero_second,binaryZfast]; rfl

theorem step_one_fast (s : BinLow) : step 2 16 4 1 (by decide) s=ZstateOne s := by
  apply Prod.ext
  · rfl
  · change digitT 2 4 1 (reduce 2 16 s.1) s.2 (by decide) = _
    rw [binary_digit_one_low,reduce_val16]
    rfl

def traceSeed : BinLow := (2,![1,0,0,0])
def traceV : BinLow := (10,![13,3,13,3])
def traceW : BinLow := (30,![11,5,11,5])

def fast1011 (s : BinLow) : BinLow := ZstateOne (ZstateOne (ZstateZero (ZstateOne s)))
def fast110 (s : BinLow) : BinLow := ZstateZero (ZstateOne (ZstateOne s))

theorem trace_seed_four : ZstateZero^[4] traceSeed=traceV := by decide
theorem trace_v_two : ZstateZero^[2] traceV=traceV := by decide
theorem trace_w_four : ZstateZero^[4] (fast1011 traceV)=traceW := by decide
theorem trace_w_two : ZstateZero^[2] traceW=traceW := by decide

theorem trace_terminal_values : traceV.1=10 ∧ (ZstateOne traceV).1=14 ∧
    (ZstateZero traceV).1=4 ∧ (fast110 traceV).1=12 := by decide

theorem trace_zero_iter {k : ℕ} (h : 2∣k) (s : BinLow) (hs : ZstateZero^[2] s=s) : ZstateZero^[k] s=s := by
  obtain ⟨j,rfl⟩:=h
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2*(j+1)=2+2*j by omega,Function.iterate_add_apply,ih,hs]

theorem trace_seed_N (N : ℕ) (hN : 8∣N) (hp : 4≤N) : ZstateZero^[N] traceSeed=traceV := by
  rw [show N=N-4+4 by omega,Function.iterate_add_apply,trace_seed_four]
  exact trace_zero_iter (by omega) _ trace_v_two

theorem trace_w_N (N : ℕ) (hN : 8∣N) (hp : 4≤N) : ZstateZero^[N] (fast1011 traceV)=traceW := by
  rw [show N=N-4+4 by omega,Function.iterate_add_apply,trace_w_four]
  exact trace_zero_iter (by omega) _ trace_w_two

end EvenAry.Truncated
