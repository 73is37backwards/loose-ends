module

public import Lean

@[expose] public section
namespace EvenStride

def F : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => F (n+1) + F n

theorem rec (n : Nat) : F (n+2) = F (n+1) + F n := rfl
def L (n : Nat) : Int := 2 * F (n+1) - F n

theorem Lrec (n : Nat) : L (n+2) = L (n+1) + L n := by
  unfold L
  rw [show n+2+1=n+1+2 by omega, rec (n+1), rec n]
  omega

theorem Lperiod (n : Nat) : L (n+12) % 8 = L n % 8 ∧ L (n+13) % 8 = L (n+1) % 8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · exact ih.2
    · have h := Lrec (n+12)
      have h' := Lrec n
      rw [show n+1+13 = n+12+2 by omega, h, show n+12+1 = n+13 by omega,
          show n+1+1 = n+2 by omega, h']
      omega

theorem Lres (n : Nat) : L n % 8 = L (n%12) % 8 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 12
    · rw [Nat.mod_eq_of_lt h]
    · have h' : n-12 < n := by omega
      have hh := (Lperiod (n-12)).1
      rw [show n-12+12=n by omega] at hh
      rw [hh, ih _ h']
      congr 2
      omega

theorem Lpos (n : Nat) : 0 < L (n+1) ∧ L (n+1) ≤ L (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Lrec (n+1)
    rw [show n.succ+2=n+1+2 by omega, h]
    rw [show n.succ+1=n+2 by omega, show n+1+1=n+2 by omega]
    rw [show n+1+1=n+2 by omega] at *
    omega

theorem Lbig (n : Nat) (hn : 5 ≤ n) : 11 ≤ L n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=4
    · subst n
      decide
    · have h' := ih (by omega)
      have hh := (Lpos (n-1)).2
      rw [show n-1+1=n by omega, show n-1+2=n+1 by omega] at hh
      omega

theorem LoddOrFour (n : Nat) (hn : n%2=1) : L n % 2 = 1 ∨ L n % 8 = 4 := by
  have hh := Lres n
  have h : n%12=1 ∨ n%12=3 ∨ n%12=5 ∨ n%12=7 ∨ n%12=9 ∨ n%12=11 := by omega
  rcases h with h|h|h|h|h|h
  · rw [h] at hh
    change L n % 8 = 1 at hh
    omega
  · rw [h] at hh
    change L n % 8 = 4 at hh
    omega
  · rw [h] at hh
    change L n % 8 = 3 at hh
    omega
  · rw [h] at hh
    change L n % 8 = 5 at hh
    omega
  · rw [h] at hh
    change L n % 8 = 4 at hh
    omega
  · rw [h] at hh
    change L n % 8 = 7 at hh
    omega

theorem cassini (n : Nat) : F (n+1)*F (n+1)-F n*F (n+1)-F n*F n = if n%2=0 then 1 else -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+1=n+2 by omega, rec n]
    by_cases h : n%2=0
    · simp [h] at ih
      have h' : (n+1)%2 ≠ 0 := by omega
      simp only [ite_eq_right h']
      grind
    · simp [h] at ih
      have h' : (n+1)%2 = 0 := by omega
      simp only [ite_eq_left h']
      grind

theorem shift (u m : Nat) :
    F (u+m) = (F (m+1)-F m)*F u + F m*F (u+1) ∧
    F (u+m+1) = F m*F u+F (m+1)*F (u+1) := by
  induction m with
  | zero =>
    simp [F]
  | succ m ih =>
    constructor
    · rw [show u+m.succ = u+m+1 by omega, ih.2, show m.succ+1=m+2 by omega, rec m]
      grind
    · rw [show u+m.succ+1 = (u+m)+2 by omega, rec (u+m), ih.1, ih.2,
        show m.succ+1=m+2 by omega, rec m]
      grind

theorem doubleShift (u m : Nat) (hm : m%2=1) :
    F (u+2*m) = F u + L m * F (u+m) := by
  have hc := cassini m
  have h : m%2 ≠ 0 := by omega
  simp [h] at hc
  rw [show u+2*m = (u+m)+m by omega, (shift (u+m) m).1,
    (shift u m).2, (shift u m).1]
  unfold L
  grind

theorem existsOddDivisor (m : Nat) (hm : m%2=1) (hm5 : 5≤m) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ (q : Int) ∣ L m := by
  have hb := Lbig m hm5
  rcases LoddOrFour m hm with h|h
  · refine ⟨(L m).toNat, ?_, ?_, ?_⟩
    · omega
    · omega
    · exact ⟨1, by omega⟩
  · let t := L m / 4
    have ht : t%2=1 := by dsimp [t]; omega
    have ht' : 1<t := by dsimp [t]; omega
    refine ⟨t.toNat, by omega, by omega, ?_⟩
    refine ⟨4, ?_⟩
    dsimp [t] at *
    omega

theorem period (m : Nat) (hm : m%2=1) (hm5 : 5≤m) :
    ∃ q : Nat, q%2=1 ∧ 1<q ∧ ∀ u : Nat, F (u+2*m) % (q:Int) = F u % (q:Int) := by
  obtain ⟨q,hq,hq',⟨c,hc⟩⟩ := existsOddDivisor m hm hm5
  refine ⟨q,hq,hq',?_⟩
  intro u
  rw [doubleShift u m hm, hc, Int.add_emod, Int.mul_emod]
  simp

end EvenStride
