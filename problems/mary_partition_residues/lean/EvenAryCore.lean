module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
namespace EvenAry

def Prefix (B : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, B i

def tri : ℕ → ℕ
  | 0 => 0
  | r+1 => tri r+(r+1)

theorem tri_mod (r : ℕ) : tri r%2 = if r%4=1 ∨ r%4=2 then 1 else 0 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [tri]
    split_ifs at ih ⊢ <;> omega

theorem tri_even_mod (v : ℕ) : tri (2*v) ≡ v [MOD 2] := by
  unfold Nat.ModEq
  rw [tri_mod]
  split_ifs <;> omega

variable {m : ℕ} {B : ℕ → ℕ}
variable (hm : 2≤m) (h0 : B 0 = 1) (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))

theorem prefix_succ (n : ℕ) : Prefix B (n+1)=Prefix B n+B n := by
  unfold Prefix
  rw [sum_range_succ]

include hm hstep

theorem add_digit (t r : ℕ) (hr : r<m) : B (m*t+r)=B (m*t)+r*B t := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r<m := by omega
    have hdiv : ((m*t+r)+1)/m=t := by
      rw [show m*t+r+1=m*t+(r+1) by omega,Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hr,add_zero]
    rw [show m*t+(r+1)=m*t+r+1 by omega,hstep,hdiv,ih hr']
    ring

theorem block_base (t : ℕ) : B (m*t)=m*Prefix B t+B t := by
  induction t with
  | zero => simp [Prefix]
  | succ t ih =>
    have hindex : m*(t+1)=(m*t+(m-1))+1 := by rw [Nat.mul_succ]; omega
    have hdiv : ((m*t+(m-1))+1)/m=t+1 := by
      rw [← hindex,Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]
    rw [hindex,hstep,hdiv,add_digit hm hstep t (m-1) (by omega),ih,prefix_succ]
    have hmul : B t+(m-1)*B t=m*B t := calc
      _ = (1+(m-1))*B t := by ring
      _ = _ := by rw [show 1+(m-1)=m by omega]
    rw [mul_add]
    omega

theorem digit (t r : ℕ) (hr : r<m) :
    B (m*t+r)=m*Prefix B t+(r+1)*B t := by
  rw [add_digit hm hstep t r hr,block_base hm hstep]
  ring

theorem prefix_digit (t r : ℕ) (hr : r≤m) :
    Prefix B (m*t+r)=Prefix B (m*t)+r*m*Prefix B t+tri r*B t := by
  induction r with
  | zero => simp [tri]
  | succ r ih =>
    have hr' : r<m := by omega
    rw [show m*t+(r+1)=m*t+r+1 by omega,prefix_succ,
        digit hm hstep t r hr',ih (by omega),tri]
    ring

theorem prefix_block (t : ℕ) :
    Prefix B (m*(t+1))=Prefix B (m*t)+m*m*Prefix B t+tri m*B t := by
  rw [Nat.mul_succ,prefix_digit hm hstep t m (by omega)]

omit hm hstep
variable {v : ℕ}
variable (hv : 1≤v) (hev : ∀ t, B (t+1)=B t+B ((t+1)/(2*v)))
include hv hev

theorem prefix_block_parity (t : ℕ) : Prefix B (2*v*t) ≡ v*Prefix B t [MOD 2] := by
  induction t with
  | zero => simp [Prefix,Nat.ModEq]
  | succ t ih =>
    rw [prefix_block (m:=2*v) (by omega) hev,prefix_succ]
    have hzero : (2*v)*(2*v)*Prefix B t ≡ 0 [MOD 2] := by
      rw [show (2*v)*(2*v)*Prefix B t = 2*(v*(2*v)*Prefix B t) by ring]
      simp [Nat.ModEq]
    have htri := (tri_even_mod v).mul_right (B t)
    have h := (ih.add hzero).add htri
    simpa [Nat.mul_add] using h

/-- State at an index, with residues modulo twice the base and modulo 2. -/
def State (v : ℕ) (B : ℕ→ℕ) (t a s : ℕ) : Prop :=
  B t ≡ a [MOD 4*v] ∧ Prefix B t ≡ s [MOD 2]

theorem state_digit {t a s j : ℕ} (ht:State v B t a s) (hj : 1≤j ∧ j≤2*v) :
    State v B (2*v*t+(j-1)) (j*a+2*v*s) (v*s+tri (j-1)*a) := by
  have hr : j-1<2*v := by omega
  have hjs : j-1+1=j := by omega
  unfold State at ht ⊢
  obtain ⟨hb,hs⟩ := ht
  have hs2 := hs.mul_left' (2*v)
  have hs2' : 2*v*Prefix B t ≡ 2*v*s [MOD 4*v] := by
    simpa [show 2*v*2=4*v by ring] using hs2
  have hb2 := hb.mul_left j
  constructor
  · rw [digit (m:=2*v) (by omega) hev t (j-1) hr,hjs]
    simpa [add_comm] using hb2.add hs2'
  · rw [prefix_digit (m:=2*v) (by omega) hev t (j-1) (by omega)]
    have h1 := (prefix_block_parity hv hev t).trans (hs.mul_left v)
    have h2 : (j-1)*(2*v)*Prefix B t ≡ 0 [MOD 2] := by
      rw [show (j-1)*(2*v)*Prefix B t=2*((j-1)*v*Prefix B t) by ring]
      simp [Nat.ModEq]
    have hb' : B t ≡ a [MOD 2] := hb.of_dvd ⟨2*v,by ring⟩
    have h3 := hb'.mul_left (tri (j-1))
    simpa using (h1.add h2).add h3

omit hv hev
theorem state_reduce {t a s a' s' : ℕ} (h : State v B t a s)
    (ha : a ≡ a' [MOD 4*v]) (hs : s ≡ s' [MOD 2]) : State v B t a' s' :=
  ⟨h.1.trans ha,h.2.trans hs⟩

end EvenAry
