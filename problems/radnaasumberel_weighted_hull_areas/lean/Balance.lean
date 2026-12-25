module

public import Mathlib.Tactic

@[expose] public section


namespace Radnaasumberel

def balanced (n : ℕ) : ℕ := (n/3)*((n+1)/3)*((n+2)/3)

private lemma transfer_pair {x y : ℕ} (h : x+2≤y) :
    x*y ≤ (x+1)*(y-1) ∧ (x+1)*(x+1)+(y-1)*(y-1)<x*x+y*y := by
  have hy : y=(y-1)+1 := by omega
  let z := y-1
  have hz : x<z := by dsimp [z]; omega
  change x*y≤(x+1)*z ∧ (x+1)*(x+1)+z*z < x*x+y*y
  change y=z+1 at hy
  rw [hy]
  constructor <;> nlinarith

private theorem balance_measure (m a b c : ℕ) (hm : a*a+b*b+c*c=m) :
    a*b*c ≤ balanced (a+b+c) := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | ind m ih =>
    by_cases hab : a+2≤b
    · obtain ⟨hp,hs⟩ := transfer_pair hab
      have hs' : (a+1)*(a+1)+(b-1)*(b-1)+c*c<m := by omega
      have H := ih _ hs' (a+1) (b-1) c rfl
      have hsum : a+1+(b-1)+c=a+b+c := by omega
      rw [hsum] at H
      exact (Nat.mul_le_mul_right c hp).trans H
    by_cases hba : b+2≤a
    · obtain ⟨hp,hs⟩ := transfer_pair hba
      have hs' : (a-1)*(a-1)+(b+1)*(b+1)+c*c<m := by omega
      have H := ih _ hs' (a-1) (b+1) c rfl
      have hsum : a-1+(b+1)+c=a+b+c := by omega
      rw [hsum] at H
      have H' := Nat.mul_le_mul_right c hp
      calc a*b*c = b*a*c := by ring
           _ ≤ (b+1)*(a-1)*c := H'
           _ = (a-1)*(b+1)*c := by ring
           _ ≤ _ := H
    by_cases hac : a+2≤c
    · obtain ⟨hp,hs⟩ := transfer_pair hac
      have hs' : (a+1)*(a+1)+b*b+(c-1)*(c-1)<m := by omega
      have H := ih _ hs' (a+1) b (c-1) rfl
      have hsum : a+1+b+(c-1)=a+b+c := by omega
      rw [hsum] at H
      have H' := Nat.mul_le_mul_right b hp
      calc a*b*c = a*c*b := by ring
           _ ≤ (a+1)*(c-1)*b := H'
           _ = (a+1)*b*(c-1) := by ring
           _ ≤ _ := H
    by_cases hca : c+2≤a
    · obtain ⟨hp,hs⟩ := transfer_pair hca
      have hs' : (a-1)*(a-1)+b*b+(c+1)*(c+1)<m := by omega
      have H := ih _ hs' (a-1) b (c+1) rfl
      have hsum : a-1+b+(c+1)=a+b+c := by omega
      rw [hsum] at H
      have H' := Nat.mul_le_mul_right b hp
      calc a*b*c = c*a*b := by ring
           _ ≤ (c+1)*(a-1)*b := H'
           _ = (a-1)*b*(c+1) := by ring
           _ ≤ _ := H
    by_cases hbc : b+2≤c
    · obtain ⟨hp,hs⟩ := transfer_pair hbc
      have hs' : a*a+(b+1)*(b+1)+(c-1)*(c-1)<m := by omega
      have H := ih _ hs' a (b+1) (c-1) rfl
      have hsum : a+(b+1)+(c-1)=a+b+c := by omega
      rw [hsum] at H
      have H' := Nat.mul_le_mul_left a hp
      calc a*b*c = a*(b*c) := by ring
           _ ≤ a*((b+1)*(c-1)) := H'
           _ = a*(b+1)*(c-1) := by ring
           _ ≤ _ := H
    by_cases hcb : c+2≤b
    · obtain ⟨hp,hs⟩ := transfer_pair hcb
      have hs' : a*a+(b-1)*(b-1)+(c+1)*(c+1)<m := by omega
      have H := ih _ hs' a (b-1) (c+1) rfl
      have hsum : a+(b-1)+(c+1)=a+b+c := by omega
      rw [hsum] at H
      have H' := Nat.mul_le_mul_left a hp
      calc a*b*c = a*(c*b) := by ring
           _ ≤ a*((c+1)*(b-1)) := H'
           _ = a*(b-1)*(c+1) := by ring
           _ ≤ _ := H
    let n:=a+b+c
    let x:=n/3
    let y:=(n+1)/3
    let z:=(n+2)/3
    have H : (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨
        (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
        (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x) := by
      dsimp [x,y,z,n]
      omega
    change a*b*c≤x*y*z
    rcases H with H|H|H|H|H|H <;> rw [H.1,H.2.1,H.2.2] <;> nlinarith

/-- The maximum product of three nonnegative integers of fixed sum. -/
theorem product_le_balanced (a b c n : ℕ) (h : a+b+c=n) :
    a*b*c≤balanced n := by
  rw [← h]
  exact balance_measure _ _ _ _ rfl

lemma balanced_parts_sum (n:ℕ) : n/3+(n+1)/3+(n+2)/3=n := by omega

#print axioms product_le_balanced
#print axioms balanced_parts_sum
end Radnaasumberel
