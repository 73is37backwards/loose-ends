module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

namespace SullivanMean

def D : ℕ := 10^12

def phi (q : ℕ) : ℕ := ((List.range q).filter (fun r => r.gcd q = 1)).length

def ceilDiv (n d : ℕ) : ℕ := (n+d-1)/d

def entry (q : ℕ) : ℕ :=
  let p := phi q
  ((List.range 200).map (fun i =>
    let t := i+1
    ceilDiv (D*p) (q*q*(q*t)*(q*t+1)))).sum +
  ceilDiv (D*p) (q^4*200)

def chunk (start len : ℕ) : ℕ := ((List.range len).map fun i => entry (start+i)).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exact_upper : chunk 2 399 + D/(400^2) = 143868736128 := by decide

end SullivanMean
