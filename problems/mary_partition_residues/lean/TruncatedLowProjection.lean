module

public import problems.mary_partition_residues.lean.TruncatedSmallState

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Polynomial Finset

def readPair (m d n : ℕ) (hn : 0<n) (s : State m d n) :
    ZMod (m*d) × ZMod d := (s.1,s.2 ⟨0,hn⟩)

def pairZero (m d : ℕ) (lam : ZMod d) (s : ZMod (m*d) × ZMod d) :
    ZMod (m*d) × ZMod d := (s.1+mulLift m d s.2,lam*s.2)

theorem pairZero_iterate (m d : ℕ) [NeZero d] (lam : ZMod d) (k : ℕ)
    (s : ZMod (m*d) × ZMod d) :
    (pairZero m d lam)^[k] s =
      (s.1+mulLift m d ((∑ i∈range k,lam^i)*s.2),lam^k*s.2) := by
  induction k with
  | zero => simp [mulLift_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [pairZero,sum_range_succ,add_mul,mulLift_add,pow_succ']
    rw [add_assoc,mul_assoc]

theorem pairZero_eight4 (m : ℕ) (lam : ZMod 4) (h : lam.val%2=1)
    (s : ZMod (m*4) × ZMod 4) : (pairZero m 4 lam)^[8] s=s := by
  have hh : ∀ l : ZMod 4, l.val%2=1 → (∑ i∈range 8,l^i)=0 ∧ l^8=1 := by decide
  obtain ⟨h0,h1⟩ := hh lam h
  rw [pairZero_iterate m 4 lam 8 s,h0,h1,zero_mul,mulLift_zero,add_zero,one_mul]

theorem pairZero_eight8 (m : ℕ) (lam : ZMod 8) (h : lam.val%2=1)
    (s : ZMod (m*8) × ZMod 8) : (pairZero m 8 lam)^[8] s=s := by
  have hh : ∀ l : ZMod 8, l.val%2=1 → (∑ i∈range 8,l^i)=0 ∧ l^8=1 := by decide
  obtain ⟨h0,h1⟩ := hh lam h
  rw [pairZero_iterate m 8 lam 8 s,h0,h1,zero_mul,mulLift_zero,add_zero,one_mul]

theorem readPair_zero4 (m n : ℕ) (hm : 2∣m) (hn : 1<n) (s : State m 4 n) :
    readPair m 4 n (by omega) (step m 4 n 0 (by omega) s)=
      pairZero m 4 (tri m:ZMod 4) (readPair m 4 n (by omega) s) := by
  unfold readPair pairZero
  rw [step_zero_first,step_zero_second,zeroT_mod4_const m n hm hn]

theorem readPair_zero4_iterate (m n : ℕ) (hm : 2∣m) (hn : 1<n)
    (s : State m 4 n) (N : ℕ) :
    readPair m 4 n (by omega) ((step m 4 n 0 (by omega))^[N] s)=
      (pairZero m 4 (tri m:ZMod 4))^[N] (readPair m 4 n (by omega) s) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',readPair_zero4 m n hm hn,ih]

theorem readPair_projection4 (m n N : ℕ) (hm : 2∣m) (hc : Odd (tri m))
    (hn : 1<n) (hN : 8∣N) (s : State m 4 n) :
    readPair m 4 n (by omega) ((step m 4 n 0 (by omega))^[N] s)=readPair m 4 n (by omega) s := by
  rw [readPair_zero4_iterate m n hm hn]
  have h : (tri m:ZMod 4).val%2=1 := by
    rw [ZMod.val_natCast]
    obtain ⟨k,hk⟩ := hc
    omega
  obtain ⟨k,rfl⟩ := hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 8*(k+1)=8+8*k by omega,Function.iterate_add_apply,ih,pairZero_eight4 m _ h]

/-- Mod 8, the parity relation P1=S is preserved by zero and is established after
every even actual digit (odd multiplier j). -/
def parityPair8 (n : ℕ) (hn : 1<n) (v : Fin n→ZMod 8) : Prop :=
  ZMod.castHom (by decide : 2∣8) (ZMod 2) (v ⟨1,hn⟩)=
    ZMod.castHom (by decide : 2∣8) (ZMod 2) (v ⟨0,by omega⟩)

theorem digit_parityPair8 (m n r : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hr : Even r) (hn : 1<n) (x : ZMod 8) (v : Fin n→ZMod 8) :
    parityPair8 n hn (digitT m n r x v (by omega)) := by
  unfold parityPair8
  let f := ZMod.castHom (by decide : 2∣8) (ZMod 2)
  have he := digitT_map f m n r (by omega) x v
  have h := digitT_char2_pair m n r hm hc hr hn (f x) (fun i=> f (v i))
  rw [← he] at h
  exact h

theorem step_parityPair8 (m n r : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hr : Even r) (hn : 1<n) (s : State m 8 n) :
    parityPair8 n hn (step m 8 n r (by omega) s).2 :=
  digit_parityPair8 m n r hm hc hr hn _ _

theorem iterate_zero_parityPair8 (m n N : ℕ) (hm : Even m) (hc : Odd (tri m))
    (hn : 1<n) (s : State m 8 n) (hp : parityPair8 n hn s.2) :
    parityPair8 n hn ((step m 8 n 0 (by omega))^[N] s).2 := by
  induction N with
  | zero => exact hp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact step_parityPair8 m n 0 hm hc (by decide) hn _

theorem readPair_zero8 (m n : ℕ) (hm : m%8=2) (hn : 1<n) (s : State m 8 n)
    (hp : parityPair8 n hn s.2) :
    readPair m 8 n (by omega) (step m 8 n 0 (by omega) s)=
      pairZero m 8 ((tri m:ZMod 8)+4) (readPair m 8 n (by omega) s) := by
  unfold readPair pairZero
  rw [step_zero_first,step_zero_second,zeroT_mod8_const m n hm hn _ hp]

theorem readPair_zero8_iterate (m n : ℕ) (hm : m%8=2) (hc : Odd (tri m))
    (hn : 1<n) (s : State m 8 n) (hp : parityPair8 n hn s.2) (N : ℕ) :
    readPair m 8 n (by omega) ((step m 8 n 0 (by omega))^[N] s)=
      (pairZero m 8 ((tri m:ZMod 8)+4))^[N] (readPair m 8 n (by omega) s) := by
  have he : Even m := by use m/2; omega
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      readPair_zero8 m n hm hn _ (iterate_zero_parityPair8 m n N he hc hn s hp),ih]

theorem readPair_projection8 (m n N : ℕ) (hm : m%8=2) (hc : Odd (tri m))
    (hn : 1<n) (hN : 8∣N) (s : State m 8 n) (hp : parityPair8 n hn s.2) :
    readPair m 8 n (by omega) ((step m 8 n 0 (by omega))^[N] s)=readPair m 8 n (by omega) s := by
  rw [readPair_zero8_iterate m n hm hc hn s hp]
  have h : ((tri m:ZMod 8)+4).val%2=1 := by
    rw [show (tri m:ZMod 8)+4=((tri m+4:ℕ):ZMod 8) by push_cast; rfl,ZMod.val_natCast]
    obtain ⟨k,hk⟩ := hc
    omega
  obtain ⟨k,rfl⟩ := hN
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 8*(k+1)=8+8*k by omega,Function.iterate_add_apply,ih,pairZero_eight8 m _ h]

/-- Exact projected odd digit action on the low pair modulo 8m and 8. -/
theorem projected_odd_digit8 (m n N r : ℕ) (hm : m%8=2) (hc : Odd (tri m))
    (hr : Even r) (hn : 1<n) (hN : 8∣N) (s : State m 8 n)
    (hp : parityPair8 n hn s.2) :
    readPair m 8 n (by omega)
       ((step m 8 n 0 (by omega))^[N] (step m 8 n r (by omega) s)) =
      (((r+1:ℕ):ZMod (m*8))*s.1 + mulLift m 8 (s.2 ⟨0,by omega⟩),
        (tri r:ZMod 8)*reduce m 8 s.1+
          ((tri m:ZMod 8)+4+(m:ZMod 8)*(r:ZMod 8))*s.2 ⟨0,by omega⟩) := by
  have he : Even m := by use m/2; omega
  rw [readPair_projection8 m n N hm hc hn hN _ (step_parityPair8 m n r he hc hr hn s)]
  unfold readPair step
  congr 1
  change digitT m n r (reduce m 8 s.1) s.2 (by omega) ⟨0,by omega⟩ = _
  rw [digitT_coeff_zero m n r hn]
  have hzero := zeroT_mod8_const m n hm hn s.2 hp
  unfold zeroT low at hzero
  rw [zeroR_coeff_zero_exact] at hzero
  have h0 := congrFun (low_lift s.2) ⟨0,by omega⟩
  have h1 := congrFun (low_lift s.2) ⟨1,hn⟩
  change (lift s.2).coeff 0=s.2 ⟨0,by omega⟩ at h0
  change (lift s.2).coeff 1=s.2 ⟨1,hn⟩ at h1
  rw [h0,h1] at hzero
  rw [add_comm ((tri m:ZMod 8)*s.2 ⟨0,by omega⟩),hzero]
  ring

end EvenAry.Truncated
