module

public import problems.radnaasumberel_weighted_hull_areas.lean.BalancedCluster
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section


noncomputable section
set_option maxHeartbeats 1000000
open Finset
open scoped BigOperators
namespace Radnaasumberel

/-- Integer inclusion-exclusion expression for k-subsets meeting all of three disjoint parts. -/
def hitPoly (a b c k:ℕ) : ℤ :=
    Nat.choose (a+b+c) k - (Nat.choose (a+b) k:ℤ) - Nat.choose (a+c) k - Nat.choose (b+c) k +
      Nat.choose a k + Nat.choose b k + Nat.choose c k

private lemma choose_increment (x m:ℕ) : (Nat.choose (x+1) (m+1):ℤ) = Nat.choose x m + (Nat.choose x (m+1):ℤ) := by
  rw [Nat.choose_succ_succ',Nat.cast_add]

/-- Differences of binomial coefficients over intervals of equal length increase with the base. -/
lemma choose_diff_mono (x y b m:ℕ) (h:x≤y) :
    (Nat.choose (x+b) m:ℤ)-Nat.choose x m≤(Nat.choose (y+b) m:ℤ)-Nat.choose y m := by
  cases m with
  | zero => simp
  | succ m =>
    induction b with
    | zero => simp
    | succ b ih =>
      have H : (Nat.choose (x+b) m:ℤ)≤Nat.choose (y+b) m := by exact_mod_cast Nat.choose_le_choose m (by omega : x+b≤y+b)
      rw [show x+(b+1)=x+b+1 by omega,show y+(b+1)=y+b+1 by omega,choose_increment,choose_increment]
      linarith

lemma hit_transfer (a b c k:ℕ) (hab:a+2≤b) (hk:0<k) :
    hitPoly a b c k≤hitPoly (a+1) (b-1) c k := by
  cases k with
  | zero => omega
  | succ m =>
    let d:=b-1
    have hb:b=d+1:=by unfold d; omega
    change hitPoly a b c (m+1)≤hitPoly (a+1) d c (m+1)
    rw [hb]
    have he : a+(d+1)=(a+1)+d := by omega
    have hd:a≤d := by omega
    have HH:=choose_diff_mono a d c m hd
    unfold hitPoly
    rw [he,show d+1+c=d+c+1 by omega,show a+1+c=a+c+1 by omega]
    rw [choose_increment (d+c) m,choose_increment (a+c) m,choose_increment d m,choose_increment a m]
    linarith

lemma hit_swap12 (a b c k:ℕ) : hitPoly a b c k=hitPoly b a c k := by
  unfold hitPoly; rw [show a+b=b+a by omega]; ring
lemma hit_swap23 (a b c k:ℕ) : hitPoly a b c k=hitPoly a c b k := by
  unfold hitPoly
  rw [show a+b+c=a+c+b by omega,show b+c=c+b by omega]; ring

private lemma transfer_squares {x y:ℕ} (h:x+2≤y) :
    (x+1)*(x+1)+(y-1)*(y-1)<x*x+y*y := by
  have hy:y=(y-1)+1 := by omega
  let z:=y-1
  have hz:x<z:=by unfold z; omega
  change (x+1)*(x+1)+z*z < x*x+y*y
  change y=z+1 at hy
  rw [hy]; nlinarith

private theorem hit_balance_measure (k:ℕ) (hk:0<k) (m a b c:ℕ) (hm:a*a+b*b+c*c=m) :
    hitPoly a b c k ≤ hitPoly ((a+b+c)/3) ((a+b+c+1)/3) ((a+b+c+2)/3) k := by
  induction m using Nat.strong_induction_on generalizing a b c with
  | ind m ih =>
    let n:=a+b+c
    change hitPoly a b c k≤hitPoly (n/3) ((n+1)/3) ((n+2)/3) k
    by_cases hab:a+2≤b
    · have hp:=hit_transfer a b c k hab hk
      have hs:=transfer_squares hab
      have H := ih _ (by omega : (a+1)*(a+1)+(b-1)*(b-1)+c*c<m) (a+1) (b-1) c rfl
      have he:a+1+(b-1)+c=n:=by unfold n;omega
      rw [he] at H
      exact hp.trans H
    by_cases hba:b+2≤a
    · have hp:=hit_transfer b a c k hba hk
      have hs:=transfer_squares hba
      have H := ih _ (by omega : (b+1)*(b+1)+(a-1)*(a-1)+c*c<m) (b+1) (a-1) c rfl
      have he:b+1+(a-1)+c=n:=by unfold n;omega
      rw [he] at H
      exact (le_of_eq (hit_swap12 a b c k)).trans (hp.trans H)
    by_cases hac:a+2≤c
    · have hp:=hit_transfer a c b k hac hk
      have hs:=transfer_squares hac
      have H := ih _ (by omega : (a+1)*(a+1)+(c-1)*(c-1)+b*b<m) (a+1) (c-1) b rfl
      have he:a+1+(c-1)+b=n:=by unfold n;omega
      rw [he] at H
      exact (le_of_eq (hit_swap23 a b c k)).trans (hp.trans H)
    by_cases hca:c+2≤a
    · have hp:=hit_transfer c a b k hca hk
      have hs:=transfer_squares hca
      have H := ih _ (by omega : (c+1)*(c+1)+(a-1)*(a-1)+b*b<m) (c+1) (a-1) b rfl
      have he:c+1+(a-1)+b=n:=by unfold n;omega
      rw [he] at H
      exact (le_of_eq ((hit_swap23 a b c k).trans (hit_swap12 a c b k))).trans (hp.trans H)
    by_cases hbc:b+2≤c
    · have hp:=hit_transfer b c a k hbc hk
      have hs:=transfer_squares hbc
      have H := ih _ (by omega : (b+1)*(b+1)+(c-1)*(c-1)+a*a<m) (b+1) (c-1) a rfl
      have he:b+1+(c-1)+a=n:=by unfold n;omega
      rw [he] at H
      exact (le_of_eq ((hit_swap12 a b c k).trans (hit_swap23 b a c k))).trans (hp.trans H)
    by_cases hcb:c+2≤b
    · have hp:=hit_transfer c b a k hcb hk
      have hs:=transfer_squares hcb
      have H := ih _ (by omega : (c+1)*(c+1)+(b-1)*(b-1)+a*a<m) (c+1) (b-1) a rfl
      have he:c+1+(b-1)+a=n:=by unfold n;omega
      rw [he] at H
      exact (le_of_eq (((hit_swap12 a b c k).trans (hit_swap23 b a c k)).trans (hit_swap12 b c a k))).trans (hp.trans H)
    let x:=n/3
    let y:=(n+1)/3
    let z:=(n+2)/3
    have H : (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨
        (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
        (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x) := by
      dsimp [x,y,z,n]; omega
    change hitPoly a b c k≤hitPoly x y z k
    rcases H with H|H|H|H|H|H
    · rw [H.1,H.2.1,H.2.2]
    · rw [H.1,H.2.1,H.2.2,hit_swap23 x z y k]
    · rw [H.1,H.2.1,H.2.2,hit_swap12 y x z k]
    · rw [H.1,H.2.1,H.2.2,hit_swap23 y z x k,hit_swap12 y x z k]
    · rw [H.1,H.2.1,H.2.2,hit_swap12 z x y k,hit_swap23 x z y k]
    · rw [H.1,H.2.1,H.2.2,hit_swap12 z y x k,hit_swap23 y z x k,hit_swap12 y x z k]

/-- For every positive subset size, balanced integer part sizes maximize the hit expression. -/
theorem hitPoly_le_balanced (a b c k n:ℕ) (hk:0<k) (hs:a+b+c=n) :
    hitPoly a b c k ≤ hitPoly (n/3) ((n+1)/3) ((n+2)/3) k := by
  rw [← hs]; exact hit_balance_measure k hk _ a b c rfl

#print axioms hitPoly_le_balanced
end Radnaasumberel
