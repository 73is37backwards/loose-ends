module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Std

/-! Kernel-checked finite certificates: bounded denominators, positive polygon cases, and short integer normal directions. -/

@[expose] public section


namespace NearlyRamseyFinite
def ShortStep (q a b c : Nat) : Prop :=
  ∃ t : Fin q,
    ((0 < t.val*a % q ∧ 2*(t.val*a % q) < q) ∧
     (0 < t.val*b % q ∧ 2*(t.val*b % q) < q) ∧
     (0 < t.val*c % q ∧ 2*(t.val*c % q) < q))

def Listed (q a b c : Nat) : Prop :=
  2*c = q ∨ (q=7 ∧ a=1 ∧ b=2 ∧ c=4) ∨ (q=8 ∧ a=1 ∧ b=2 ∧ c=5) ∨
    (q=12 ∧ a=1 ∧ b=2 ∧ c=9) ∨ (q=12 ∧ a=2 ∧ b=3 ∧ c=7)

def Trial (q : Nat) : Prop :=
  ∀ a b : Fin q,
    let c := q-a.val-b.val
    0 < a.val → a.val ≤ b.val → b.val ≤ c → Nat.gcd (Nat.gcd a.val b.val) q = 1 →
    Listed q a b c ∨ ShortStep q a b c

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t0 : Trial 0 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t1 : Trial 1 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t2 : Trial 2 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t3 : Trial 3 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t4 : Trial 4 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t5 : Trial 5 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t6 : Trial 6 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t7 : Trial 7 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t8 : Trial 8 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t9 : Trial 9 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t10 : Trial 10 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t11 : Trial 11 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t12 : Trial 12 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t13 : Trial 13 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t14 : Trial 14 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t15 : Trial 15 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t16 : Trial 16 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t17 : Trial 17 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t18 : Trial 18 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t19 : Trial 19 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t20 : Trial 20 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t21 : Trial 21 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t22 : Trial 22 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t23 : Trial 23 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t24 : Trial 24 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t25 : Trial 25 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t26 : Trial 26 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t27 : Trial 27 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t28 : Trial 28 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t29 : Trial 29 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t30 : Trial 30 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t31 : Trial 31 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t32 : Trial 32 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t33 : Trial 33 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t34 : Trial 34 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t35 : Trial 35 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t36 : Trial 36 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t37 : Trial 37 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t38 : Trial 38 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t39 : Trial 39 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t40 : Trial 40 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t41 : Trial 41 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t42 : Trial 42 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t43 : Trial 43 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t44 : Trial 44 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t45 : Trial 45 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t46 : Trial 46 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t47 : Trial 47 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t48 : Trial 48 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t49 : Trial 49 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t50 : Trial 50 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t51 : Trial 51 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t52 : Trial 52 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t53 : Trial 53 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t54 : Trial 54 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t55 : Trial 55 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t56 : Trial 56 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t57 : Trial 57 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t58 : Trial 58 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t59 : Trial 59 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t60 : Trial 60 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t61 : Trial 61 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t62 : Trial 62 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t63 : Trial 63 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t64 : Trial 64 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t65 : Trial 65 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t66 : Trial 66 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t67 : Trial 67 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t68 : Trial 68 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t69 : Trial 69 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t70 : Trial 70 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t71 : Trial 71 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t72 : Trial 72 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t73 : Trial 73 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t74 : Trial 74 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t75 : Trial 75 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t76 : Trial 76 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t77 : Trial 77 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t78 : Trial 78 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t79 : Trial 79 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t80 : Trial 80 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t81 : Trial 81 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t82 : Trial 82 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t83 : Trial 83 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t84 : Trial 84 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t85 : Trial 85 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t86 : Trial 86 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t87 : Trial 87 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t88 : Trial 88 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t89 : Trial 89 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t90 : Trial 90 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t91 : Trial 91 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t92 : Trial 92 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t93 : Trial 93 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t94 : Trial 94 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t95 : Trial 95 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t96 : Trial 96 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t97 : Trial 97 := by unfold Trial Listed ShortStep; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem t98 : Trial 98 := by unfold Trial Listed ShortStep; decide +kernel

set_option maxHeartbeats 0 in
theorem bounded (q : Nat) (hq : q ≤ 98) : Trial q := by
  interval_cases q
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t8
  · exact t9
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · exact t14
  · exact t15
  · exact t16
  · exact t17
  · exact t18
  · exact t19
  · exact t20
  · exact t21
  · exact t22
  · exact t23
  · exact t24
  · exact t25
  · exact t26
  · exact t27
  · exact t28
  · exact t29
  · exact t30
  · exact t31
  · exact t32
  · exact t33
  · exact t34
  · exact t35
  · exact t36
  · exact t37
  · exact t38
  · exact t39
  · exact t40
  · exact t41
  · exact t42
  · exact t43
  · exact t44
  · exact t45
  · exact t46
  · exact t47
  · exact t48
  · exact t49
  · exact t50
  · exact t51
  · exact t52
  · exact t53
  · exact t54
  · exact t55
  · exact t56
  · exact t57
  · exact t58
  · exact t59
  · exact t60
  · exact t61
  · exact t62
  · exact t63
  · exact t64
  · exact t65
  · exact t66
  · exact t67
  · exact t68
  · exact t69
  · exact t70
  · exact t71
  · exact t72
  · exact t73
  · exact t74
  · exact t75
  · exact t76
  · exact t77
  · exact t78
  · exact t79
  · exact t80
  · exact t81
  · exact t82
  · exact t83
  · exact t84
  · exact t85
  · exact t86
  · exact t87
  · exact t88
  · exact t89
  · exact t90
  · exact t91
  · exact t92
  · exact t93
  · exact t94
  · exact t95
  · exact t96
  · exact t97
  · exact t98

end NearlyRamseyFinite

namespace NearlyRamseyFinite
abbrev Triple := Nat × Nat × Nat

def compatible (bits : Nat) (T : Triple) : Bool :=
  (((T.1==0)||(bits.testBit T.1==true)) &&
    ((T.2.1==0)||(bits.testBit T.2.1==true)) &&
    ((T.2.2==0)||(bits.testBit T.2.2==true))) ||
  (((T.1==0)||(bits.testBit T.1==false)) &&
    ((T.2.1==0)||(bits.testBit T.2.1==false)) &&
    ((T.2.2==0)||(bits.testBit T.2.2==false)))

def gap1_2_4 : List Triple := [
  (0,1,3), (0,1,5), (0,2,3), (0,2,6), (0,4,5), (0,4,6),
  (1,2,4), (1,2,6), (1,3,4), (1,5,6), (2,3,5), (2,4,5),
  (3,4,6), (3,5,6)
]

def gap1_2_5 : List Triple := [
  (0,1,3), (0,1,6), (0,2,3), (0,2,7), (0,5,6), (0,5,7),
  (1,2,4), (1,2,7), (1,3,4), (1,6,7), (2,3,5), (2,4,5),
  (3,4,6), (3,5,6), (4,5,7), (4,6,7)
]

def gap1_2_9 : List Triple := [
  (0,1,3), (0,1,10), (0,2,3), (0,2,11), (0,9,10), (0,9,11),
  (1,2,4), (1,2,11), (1,3,4), (1,10,11), (2,3,5), (2,4,5),
  (3,4,6), (3,5,6), (4,5,7), (4,6,7), (5,6,8), (5,7,8),
  (6,7,9), (6,8,9), (7,8,10), (7,9,10), (8,9,11), (8,10,11)
]

def gap2_3_7 : List Triple := [
  (0,2,5), (0,2,9), (0,3,5), (0,3,10), (0,7,9), (0,7,10),
  (1,3,6), (1,3,10), (1,4,6), (1,4,11), (1,8,10), (1,8,11),
  (2,4,7), (2,4,11), (2,5,7), (2,9,11), (3,5,8), (3,6,8),
  (4,6,9), (4,7,9), (5,7,10), (5,8,10), (6,8,11), (6,9,11)
]

end NearlyRamseyFinite


namespace NearlyRamseyFinite

def encode : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => (if f 0 then 1 else 0)+2*encode n (fun i => f (i+1))

theorem encode_bound (n : ℕ) (f : ℕ → Bool) : encode n f < 2^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n IH =>
    have e := IH (fun i => f (i+1))
    by_cases h : f 0 <;> simp [encode,h,pow_succ] <;> omega

theorem encode_bit (n : ℕ) (f : ℕ → Bool) (i : ℕ) (h : i < n) :
    (encode n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n IH =>
    cases i with
    | zero =>
      rw [encode,Nat.testBit_zero]
      by_cases h' : f 0
      · simp [h']
      · simp [h']
    | succ i =>
      rw [encode,Nat.testBit_succ]
      have E : ((if f 0 then 1 else 0)+2*encode n (fun i => f (i+1)))/2 =
          encode n (fun i => f (i+1)) := by split <;> omega
      rw [E]
      exact IH _ _ (by omega)

theorem doubled_bit (q : ℕ) (f : ℕ→Bool) (i : ℕ) (hi : 0 < i) (hq : i < q) :
    (2*encode (q-1) (fun j => f (j+1))).testBit i = f i := by
  cases i with
  | zero => omega
  | succ j =>
    rw [Nat.testBit_succ, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact encode_bit _ _ _ (by omega)

def GapNat (a b c u v w : ℕ) : Prop :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
  (u=b ∧ v=a ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨
  (u=c ∧ v=a ∧ w=b) ∨ (u=c ∧ v=b ∧ w=a)

def OkTriple (n a b c : ℕ) (U : Triple) : Prop :=
  U.1 < U.2.1 ∧ U.2.1 < U.2.2 ∧ U.2.2 < n ∧ GapNat a b c (U.2.1-U.1) (U.2.2-U.2.1) (n+U.1-U.2.2)

private theorem test_cert
    (n a b c : ℕ) (L : List Triple)
    (positive : ∀ bits : Fin (2^(n-1)), L.any (compatible (2*bits.val))=true)
    (shape : ∀ e : Fin L.length, OkTriple n a b c (L.get e)) (f : ℕ → Bool) :
    ∃ (T : Triple) (k : Bool), OkTriple n a b c T ∧
      (T.1=0 ∨ f T.1=k) ∧ (T.2.1=0 ∨ f T.2.1=k) ∧ (T.2.2=0 ∨ f T.2.2=k) := by
  let code := encode (n-1) (fun i => f (i+1))
  have ch := positive ⟨code,encode_bound _ _⟩
  obtain ⟨T,Ti,TC⟩ := List.any_eq_true.mp ch
  obtain ⟨i,I⟩ := List.mem_iff_get.mp Ti
  have E := shape i
  rw [I] at E
  obtain ⟨U,V,W,G⟩ := E
  have cap (j : ℕ) (k : Bool) (h : j < n)
      (A : ((j==0)||((2*code).testBit j==k))=true) : j=0 ∨ f j=k := by
    rcases Bool.or_eq_true_iff.mp A with z|c
    · exact Or.inl (by simpa using z)
    · by_cases e : j=0
      · exact Or.inl e
      · have d : 0 < j := by omega
        have v := doubled_bit n f j d h
        change (2*code).testBit j=f j at v
        rw [v] at c
        exact Or.inr (by simpa using c)
  obtain ⟨x,y,z⟩ := T
  change x < y at U
  change y < z at V
  change z < n at W
  simp only [compatible] at TC
  rcases Bool.or_eq_true_iff.mp TC with e|e
  · obtain ⟨⟨a0,b0⟩,c0⟩ := Bool.and_eq_true_iff.mp e |>.imp Bool.and_eq_true_iff.mp id
    exact ⟨(x,y,z),true,⟨U,V,W,G⟩,cap x true (by omega) a0,cap y true (by omega) b0,cap z true W c0⟩
  · obtain ⟨⟨a0,b0⟩,c0⟩ := Bool.and_eq_true_iff.mp e |>.imp Bool.and_eq_true_iff.mp id
    exact ⟨(x,y,z),false,⟨U,V,W,G⟩,cap x false (by omega) a0,cap y false (by omega) b0,cap z false W c0⟩

private theorem shape124 : ∀ e : Fin gap1_2_4.length,
    OkTriple 7 1 2 4 (gap1_2_4.get e) := by unfold OkTriple GapNat; decide +kernel
private theorem shape125 : ∀ e : Fin gap1_2_5.length,
    OkTriple 8 1 2 5 (gap1_2_5.get e) := by unfold OkTriple GapNat; decide +kernel
private theorem shape129 : ∀ e : Fin gap1_2_9.length,
    OkTriple 12 1 2 9 (gap1_2_9.get e) := by unfold OkTriple GapNat; decide +kernel
private theorem shape237 : ∀ e : Fin gap2_3_7.length,
    OkTriple 12 2 3 7 (gap2_3_7.get e) := by unfold OkTriple GapNat; decide +kernel

def Cert (n a b c : ℕ) : Prop :=
  ∀ f : ℕ → Bool, ∃ (T : Triple) (k : Bool), OkTriple n a b c T ∧
      (T.1=0 ∨ f T.1=k) ∧ (T.2.1=0 ∨ f T.2.1=k) ∧ (T.2.2=0 ∨ f T.2.2=k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert124 : Cert 7 1 2 4 :=
  test_cert 7 1 2 4 gap1_2_4 (by decide +kernel) shape124

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert125 : Cert 8 1 2 5 :=
  test_cert 8 1 2 5 gap1_2_5 (by decide +kernel) shape125

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert129 : Cert 12 1 2 9 :=
  test_cert 12 1 2 9 gap1_2_9 (by decide +kernel) shape129

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cert237 : Cert 12 2 3 7 :=
  test_cert 12 2 3 7 gap2_3_7 (by decide +kernel) shape237

end NearlyRamseyFinite


namespace NearlyRamseyLattice

def ExceptionalNormal (m n : ℤ) : Prop :=
  (m=0 ∧ (n=1 ∨ n=2 ∨ n= -1 ∨ n= -2)) ∨
    (n=0 ∧ (m=1 ∨ m=2 ∨ m= -1 ∨ m= -2)) ∨
    (m=n ∧ (m=1 ∨ m=2 ∨ m= -1 ∨ m= -2))

def GoodSlice (m n j : ℤ) (x y : ℝ) : Prop :=
  (m:ℝ)*x + (n:ℝ)*y = j ∧ x+|(n:ℝ)|/198 < 9/20 ∧
  y+|(m:ℝ)|/198 < 9/20 ∧ 11/20 < x+y-|(n:ℝ)-(m:ℝ)|/198

set_option maxHeartbeats 0 in
theorem normal_cert (m n : ℤ) (h : m^2+n^2 ≤ 29) (nz : m≠0 ∨ n≠0) :
    ExceptionalNormal m n ∨ ∃ (j : ℤ) (x y : ℝ), GoodSlice m n j x y := by
  have B (z : ℤ) (hz : z^2 ≤ 29) : -5 ≤ z ∧ z ≤ 5 := by
    constructor
    · by_contra! h'
      have h6 : -(6:ℤ)≥z := by omega
      have zz : (6:ℤ)^2 ≤ z^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : 0 ≤ (6:ℤ)), abs_of_nonpos (by omega : z ≤ 0)]; omega)
      norm_num at zz
      omega
    · by_contra! h'
      have h6 : (6:ℤ) ≤ z := by omega
      have zz : (6:ℤ)^2 ≤ z^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : 0 ≤ (6:ℤ)), abs_of_nonneg (by omega : 0 ≤ z)]; omega)
      norm_num at zz
      omega
  obtain ⟨m0,m1⟩ := B m (by nlinarith only [h,sq_nonneg n])
  obtain ⟨n0,n1⟩ := B n (by nlinarith only [h,sq_nonneg m])
  interval_cases m <;> interval_cases n
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · right; refine ⟨-2, 4/15, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 27/80, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 2/5, 3/10,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 11/40, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 12/35, 5/14,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · right; refine ⟨-2, 5/16, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 7/16, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 27/80, 7/20,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 5/12, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 3/7, 5/21,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · right; refine ⟨-2, 1/4, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 5/12, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 5/24, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 7/16, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 4/15, 2/5,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 11/28, 33/112,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · right; refine ⟨-2, 1/3, 4/15,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 3/8, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨-1, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨0, 5/24, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 2/5, 4/15,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 5/12, 5/24,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 5/14, 12/35,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 5/16, 27/80,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 1/4, 7/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 3/8, 5/24,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 5/12, 5/24,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 5/16, 7/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 7/20, 27/80,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 3/8, 11/40,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-2, 3/10, 2/5,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · left; norm_num [ExceptionalNormal]
  · exfalso; norm_num at nz
  · left; norm_num [ExceptionalNormal]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨1, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 2/5, 1/5,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 3/8, 11/40,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 7/20, 27/80,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 5/16, 7/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 5/12, 5/24,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨1, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 3/8, 5/24,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 1/4, 7/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 5/16, 27/80,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 5/14, 12/35,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨-1, 1/3, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 2/5, 4/15,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 5/24, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨1, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · left; norm_num [ExceptionalNormal]
  · right; refine ⟨2, 3/8, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 1/3, 4/15,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · right; refine ⟨-1, 5/21, 3/7,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 3/8, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 4/15, 2/5,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 7/16, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 5/24, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 5/12, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 1/3, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 1/4, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · right; refine ⟨0, 33/112, 11/28,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨0, 5/24, 5/12,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 27/80, 7/20,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 1/4, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 7/16, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 3/8, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 5/16, 1/4,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · right; refine ⟨1, 12/35, 5/14,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 11/40, 3/8,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨1, 1/5, 2/5,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 27/80, 5/16,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · right; refine ⟨2, 4/15, 1/3,?_⟩
    norm_num [GoodSlice,abs_of_nonneg,abs_of_nonpos]
  · exfalso; norm_num at h
  · exfalso; norm_num at h
  · exfalso; norm_num at h

end NearlyRamseyLattice
