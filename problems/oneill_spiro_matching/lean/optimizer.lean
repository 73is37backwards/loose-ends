module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic

/-! Exact minimization of the window energy. -/

@[expose] public section




namespace GeometricMatchingOptimizer

-- An independent Pascal-recursive binomial coefficient. The bridge to
-- Mathlib's Nat.choose will use uniqueness of Pascal recursion.
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem choose_zero_left (k : Nat) : choose 0 (k+1) = 0 := rfl
theorem choose_succ_succ (n k : Nat) :
    choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [choose_succ_succ]
      have h' : k ≤ n := by omega
      have hp := ih h'
      omega

theorem choose_zero_above {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose_succ_succ, ih (by omega : n < k), ih (by omega : n < k+1)]
      

theorem choose_monotone_step (n k : Nat) : choose n k ≤ choose (n+1) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [choose_succ_succ]
    omega

theorem choose_monotone_top {a b k : Nat} (h : a ≤ b) : choose a k ≤ choose b k := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih hab) (choose_monotone_step b k)
    · have heq : a = b+1 := by omega
      subst a
      exact Nat.le_refl _

theorem choose_strict_top {a b k : Nat} (hab : a < b) (hk : 0 < k) (hkb : k ≤ b) :
    choose a k < choose b k := by
  cases b with
  | zero => omega
  | succ b =>
    cases k with
    | zero => omega
    | succ k =>
      have h := choose_monotone_top (k := k+1) (show a ≤ b by omega)
      have hp := choose_pos (show k ≤ b by omega)
      rw [choose_succ_succ]
      omega

def B (n k : Nat) : Int := choose n k

private theorem B_pascal (n k : Nat) :
    B (n+1) (k+1) = B n k + B n (k+1) := by
  unfold B
  rw [choose_succ_succ, Int.natCast_add]

private theorem B_second (n k : Nat) :
    B (n+2) (k+2) + B n (k+2) - 2*B (n+1) (k+2) = B n k := by
  have h₁ := B_pascal (n+1) (k+1)
  have h₂ := B_pascal n (k+1)
  have h₃ := B_pascal n k
  change B (n+2) (k+2) = B (n+1) (k+1) + B (n+1) (k+2) at h₁
  change B (n+1) (k+2) = B n (k+1) + B n (k+2) at h₂
  change B (n+1) (k+1) = B n k + B n (k+1) at h₃
  omega

/-- Single length-window contribution to the cost, as an integer. -/
def contribution (n r s : Nat) : Int :=
  B (s-1) r - B (n-s-1) r

theorem contribution_second (n r s : Nat)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hns : s+2 ≤ n) :
    contribution n r (s+1) + contribution n r (s-1) - 2*contribution n r s =
    B (s-2) (r-2) - B (n-s-2) (r-2) := by
  have hr' : r-2+2 = r := by omega
  have h₁ := B_second (s-2) (r-2)
  have h₂ := B_second (n-s-2) (r-2)
  rw [hr', show s-2+2 = s by omega, show s-2+1 = s-1 by omega] at h₁
  rw [hr', show n-s-2+2 = n-s by omega, show n-s-2+1 = n-s-1 by omega] at h₂
  unfold contribution
  rw [show s+1-1 = s by omega, show s-1-1 = s-2 by omega,
      show n-(s+1)-1 = n-s-2 by omega, show n-(s-1)-1 = n-s by omega]
  omega

def pairVariation (n r s t : Nat) : Int :=
  (contribution n r (s+1) + contribution n r (s-1) - 2*contribution n r s) +
  (contribution n r (t+1) + contribution n r (t-1) - 2*contribution n r t)

theorem pairVariation_negative {n r s t : Nat}
    (hr : 3 ≤ r) (hs : r-1 ≤ s) (ht : r-1 ≤ t) (hst : s+t < n) :
    pairVariation n r s t < 0 := by
  have h₁ := contribution_second n r s (by omega) (by omega) (by omega)
  have h₂ := contribution_second n r t (by omega) (by omega) (by omega)
  have h₃ : B (s-2) (r-2) < B (n-t-2) (r-2) := by
    unfold B
    exact Int.ofNat_lt.mpr (choose_strict_top (by omega) (by omega) (by omega))
  have h₄ : B (t-2) (r-2) < B (n-s-2) (r-2) := by
    unfold B
    exact Int.ofNat_lt.mpr (choose_strict_top (by omega) (by omega) (by omega))
  unfold pairVariation
  omega

structure AffectedPair (n r : Nat) where
  s : Nat
  t : Nat
  hs : r-1 ≤ s
  ht : r-1 ≤ t
  disjoint : s+t < n

def totalVariation (n r : Nat) (pairs : List (AffectedPair n r)) : Int :=
  (pairs.map fun p => pairVariation n r p.s p.t).sum

theorem totalVariation_nonpos {n r : Nat} (hr : 3 ≤ r)
    (pairs : List (AffectedPair n r)) : totalVariation n r pairs ≤ 0 := by
  induction pairs with
  | nil => simp [totalVariation]
  | cons p ps ih =>
    have hp := pairVariation_negative hr p.hs p.ht p.disjoint
    change pairVariation n r p.s p.t + totalVariation n r ps ≤ 0
    omega

theorem totalVariation_negative {n r : Nat} (hr : 3 ≤ r)
    (pairs : List (AffectedPair n r)) (hne : pairs ≠ []) : totalVariation n r pairs < 0 := by
  cases pairs with
  | nil => contradiction
  | cons p ps =>
    have hp := pairVariation_negative hr p.hs p.ht p.disjoint
    have hps := totalVariation_nonpos hr ps
    change pairVariation n r p.s p.t + totalVariation n r ps < 0
    omega

/-- Pure arithmetic transfer criterion: the accounting identity is provided by
the separate circular moving-window pairing lemma. -/
theorem one_transfer_improves {n r : Nat} (hr : 3 ≤ r)
    (pairs : List (AffectedPair n r)) (hne : pairs ≠ [])
    {current plus minus : Int}
    (haccount : plus + minus - 2*current = totalVariation n r pairs) :
    plus < current ∨ minus < current := by
  have h := totalVariation_negative hr pairs hne
  omega



/-- Triangular numbers, kept division-free. -/
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem tri_succ (n : Nat) : tri (n+1) = tri n + (n+1) := rfl

theorem tri_chunk_le (len t : Nat) : tri t ≤ tri (t-len) + len*t := by
  induction len generalizing t with
  | zero => simp
  | succ l ih =>
    cases t with
    | zero => simp [tri]
    | succ t =>
      have h := ih t
      rw [show t+1-(l+1)=t-l by omega, tri_succ]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem tri_chunk_strict {len t : Nat} (hlen : 1 < len) (ht : 0 < t) :
    tri t < tri (t-len) + len*t := by
  cases len with
  | zero => omega
  | succ len =>
    cases t with
    | zero => omega
    | succ t =>
      have h := tri_chunk_le len t
      rw [show t+1-(len+1)=t-len by omega, tri_succ]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem chunk_area_le {len t h : Nat} (hh : t ≤ h) :
    tri t ≤ tri (t-len) + len*h := by
  have hp := Nat.mul_le_mul_left len hh
  have hb := tri_chunk_le len t
  omega

theorem chunk_area_rigid {len t h : Nat}
    (hlen : 0 < len) (hh : 0 < h) (hth : t ≤ h)
    (heq : tri t = tri (t-len) + len*h) :
    len = 1 ∧ 0 < t := by
  have ht : 0 < t := by
    by_cases ht : 0 < t
    · exact ht
    · have hz : t = 0 := by omega
      subst t
      have hp := Nat.mul_pos hlen hh
      simp [tri] at heq
      omega
  have hl : len = 1 := by
    by_cases he : len = 1
    · exact he
    · have hs := tri_chunk_strict (show 1 < len by omega) ht
      have hp := Nat.mul_le_mul_left len hth
      omega
  exact ⟨hl, ht⟩

structure ColumnBlock where
  width : Nat
  height : Nat

def totalWidth : List ColumnBlock → Nat
  | [] => 0
  | b::bs => b.width + totalWidth bs

def totalArea : List ColumnBlock → Nat
  | [] => 0
  | b::bs => b.width*b.height + totalArea bs

def validBlocks (s : Nat) : List ColumnBlock → Prop
  | [] => True
  | b::bs => 0 < b.width ∧ 0 < b.height ∧ s-totalWidth bs ≤ b.height ∧ validBlocks s bs

theorem staircase_bound (s : Nat) (bs : List ColumnBlock) (hv : validBlocks s bs) :
    tri s ≤ tri (s-totalWidth bs) + totalArea bs := by
  induction bs with
  | nil => simp [totalArea, totalWidth]
  | cons b bs ih =>
    obtain ⟨hw, hh, hsh, hvs⟩ := hv
    have ht := ih hvs
    have hb := chunk_area_le (len := b.width) hsh
    change tri s ≤ tri (s-(b.width+totalWidth bs)) + (b.width*b.height+totalArea bs)
    rw [show s-(b.width+totalWidth bs)=s-totalWidth bs-b.width by omega]
    omega

/-- At minimum possible area, all horizontal widths are one. -/
theorem staircase_rigid (s : Nat) (bs : List ColumnBlock) (hv : validBlocks s bs)
    (heq : tri s = tri (s-totalWidth bs) + totalArea bs) :
    totalWidth bs = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hw, hh, hsh, hvs⟩ := hv
    have ht := staircase_bound s bs hvs
    have hb := chunk_area_le (len := b.width) hsh
    change tri s = tri (s-(b.width+totalWidth bs)) + (b.width*b.height+totalArea bs) at heq
    rw [show s-(b.width+totalWidth bs)=s-totalWidth bs-b.width by omega] at heq
    have hb' : tri (s-totalWidth bs) =
        tri (s-totalWidth bs-b.width) + b.width*b.height := by omega
    have ht' : tri s = tri (s-totalWidth bs) + totalArea bs := by omega
    have ⟨hone,_⟩ := chunk_area_rigid hw hh hsh hb'
    change b.width+totalWidth bs = bs.length+1
    rw [hone, ih hvs ht']
    omega

theorem staircase_strict_of_short (s : Nat) (bs : List ColumnBlock)
    (hv : validBlocks s bs) (hlen : bs.length < s) (hwidth : s ≤ totalWidth bs) :
    tri s < totalArea bs := by
  have hb := staircase_bound s bs hv
  rw [show s-totalWidth bs=0 by omega] at hb
  by_cases hn : tri s < totalArea bs
  · exact hn
  · have eq : tri s = tri (s-totalWidth bs) + totalArea bs := by
      rw [show s-totalWidth bs=0 by omega]
      change tri s = 0 + totalArea bs
      change tri s ≤ 0 + totalArea bs at hb
      omega
    have h := staircase_rigid s bs hv eq
    omega

theorem choose_two_is_tri (s : Nat) : choose (s+1) 2 = tri s := by
  have hone (n : Nat) : choose n 1 = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change choose (n+1) (0+1) = n+1
      rw [choose_succ_succ, choose_zero_right, ih]
      omega
  induction s with
  | zero => rfl
  | succ s ih =>
    change choose ((s+1)+1) (1+1) = tri (s+1)
    rw [choose_succ_succ, hone, ih, tri_succ]
    omega

theorem staircase_pairs_lower_strict {r : Nat} {bs : List ColumnBlock} (hr : 1 ≤ r)
    (hv : validBlocks (r-1) bs) (hlen : bs.length < r-1)
    (hwidth : r-1 ≤ totalWidth bs) : choose r 2 < totalArea bs := by
  have h := staircase_strict_of_short (r-1) bs hv hlen hwidth
  rw [← choose_two_is_tri, show r-1+1=r by omega] at h
  exact h


def smallFrame (ell v k : Nat) : Int :=
  B v (k+2) - (ell:Int)*B v (k+1)

def largeFrame (ell v k : Nat) : Int :=
  -B (v+1) (k+2) - (ell:Int)*B v (k+1)

private theorem smallFrame_step (ell v k : Nat) :
    smallFrame (ell+1) (v+1) k - smallFrame ell v k =
      -((ell:Int)+1)*B v k := by
  have h₁ := B_pascal v (k+1)
  have h₂ := B_pascal v k
  change B (v+1) (k+2) = B v (k+1)+B v (k+2) at h₁
  unfold smallFrame
  rw [h₁, h₂]
  simp only [Int.natCast_add, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.neg_mul]
  omega

private theorem largeFrame_step (ell v k : Nat) :
    largeFrame (ell+1) v k - largeFrame ell (v+1) k =
      ((ell:Int)+1)*B v k := by
  have h₁ := B_pascal (v+1) (k+1)
  have h₂ := B_pascal v k
  change B (v+2) (k+2) = B (v+1) (k+1)+B (v+1) (k+2) at h₁
  unfold largeFrame
  change -B (v+1) (k+2) - ((ell+1:Nat):Int)*B v (k+1) -
    (-B (v+2) (k+2) - (ell:Int)*B (v+1) (k+1)) = _
  rw [h₁, h₂]
  simp only [Int.natCast_add, Int.add_mul, Int.mul_add,
    Int.one_mul]
  omega

/-- Cost of the consecutive-core template. The window count module
identifies this expression with the cardinal of the corresponding family. -/
def consecutiveCost (n r ell : Nat) : Int :=
  B n r + smallFrame ell (ell-1) (r-2) + largeFrame ell (n-ell-2) (r-2)

theorem consecutive_cost_difference (n r ell : Nat)
    (hel : 1 ≤ ell) (hn : ell+3 ≤ n) :
    consecutiveCost n r (ell+1) - consecutiveCost n r ell =
      ((ell:Int)+1)*(B (n-ell-3) (r-2)-B (ell-1) (r-2)) := by
  have hs := smallFrame_step ell (ell-1) (r-2)
  have hl := largeFrame_step ell (n-ell-3) (r-2)
  rw [show ell-1+1=ell by omega] at hs
  rw [show n-ell-3+1=n-ell-2 by omega] at hl
  have he : ell+1-1=ell := by omega
  have hn' : n-(ell+1)-2=n-ell-3 := by omega
  unfold consecutiveCost
  rw [he, hn', Int.mul_sub]
  rw [Int.neg_mul] at hs
  omega

theorem consecutive_cost_strict {n r ell : Nat}
    (hr : 3 ≤ r) (hel : r-1 ≤ ell) (hn : 2*ell+3 ≤ n) :
    consecutiveCost n r ell < consecutiveCost n r (ell+1) := by
  have h := consecutive_cost_difference n r ell (by omega) (by omega)
  have hp : B (ell-1) (r-2) < B (n-ell-3) (r-2) := by
    unfold B
    exact Int.ofNat_lt.mpr (choose_strict_top (by omega) (by omega) (by omega))
  have hm : 0 < ((ell:Int)+1)*(B (n-ell-3) (r-2)-B (ell-1) (r-2)) :=
    Int.mul_pos (by omega) (by omega)
  omega

theorem consecutive_cost_canonical {n r : Nat} (hr : 3 ≤ r) (hn : r+1 ≤ n) :
    consecutiveCost n r (r-1) = B n r - B (n-r) r - ((r-1:Nat):Int)*B (n-r-1) (r-1) := by
  have hs : B (r-1-1) (r-2+2) = 0 := by
    unfold B
    simp [choose_zero_above (show r-1-1 < r-2+2 by omega)]
  have hs' : B (r-1-1) (r-2+1) = 0 := by
    unfold B
    simp [choose_zero_above (show r-1-1 < r-2+1 by omega)]
  unfold consecutiveCost smallFrame largeFrame
  rw [hs, hs', show n-(r-1)-2+1=n-r by omega, show n-(r-1)-2=n-r-1 by omega,
      show r-2+2=r by omega, show r-2+1=r-1 by omega]
  simp only [Int.mul_zero, Int.sub_zero]
  omega


theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose (n+1) (0+1) = n+1
    rw [choose_succ_succ, choose_zero_right, ih]
    omega

theorem choose_ratio (n k : Nat) :
    (k+1) * choose n (k+1) = (n-k) * choose n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp [choose_one]
    | succ k =>
      change (k+2) * choose (n+1) (k+2) = (n+1-(k+1))*choose (n+1) (k+1)
      change (k+2) * choose (n+1) ((k+1)+1) = (n+1-(k+1))*choose (n+1) (k+1)
      rw [choose_succ_succ n (k+1), choose_succ_succ n k,
          show n+1-(k+1) = n-k by omega, Nat.mul_add, Nat.mul_add]
      have hnext := ih (k+1)
      change (k+2)*choose n ((k+1)+1) = (n-(k+1))*choose n (k+1) at hnext
      rw [hnext, ← ih k, ← Nat.add_mul, ← Nat.add_mul]
      by_cases h : k < n
      · rw [show (k+2)+(n-(k+1))=(k+1)+(n-k) by omega]
      · rw [choose_zero_above (show n < k+1 by omega)]
        simp

/-- Deleting at most b points changes a binomial coefficient by
at most b times the adjacent lower coefficient. -/
theorem choose_deletion_loss (n b k : Nat) :
    choose n (k+1) ≤ choose (n-b) (k+1) + b*choose n k := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : b < n
    · have hPas := choose_succ_succ (n-(b+1)) k
      rw [show n-(b+1)+1=n-b by omega] at hPas
      have hm := choose_monotone_top (k := k) (show n-(b+1)≤n by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have he : n-(b+1)=n-b := by omega
      rw [he, Nat.add_mul, Nat.one_mul]
      omega

/-- Quantitative comparison at a general numeric threshold. Here the
proof does not assume any estimate on choose beyond Pascal's identity. -/
theorem choose_dominates_error (n b k e : Nat)
    (ht : (k+1)*(e+b) + k < n) :
    e * choose n k < choose (n-b) (k+1) := by
  have hp := choose_pos (show k ≤ n by omega)
  have hc : (k+1)*(e+b) < n-k := by omega
  have hm := Nat.mul_lt_mul_of_pos_right hc hp
  have hboth : (k+1)*((e+b)*choose n k) < (k+1)*choose n (k+1) := by
    rw [← Nat.mul_assoc, choose_ratio]
    exact hm
  have hscaled := Nat.lt_of_mul_lt_mul_left hboth
  rw [Nat.add_mul] at hscaled
  have hd := choose_deletion_loss n b k
  omega


theorem compare_small_candidate_core {n b m₀ k p es ec star canonical competitor : Nat}
    (ht : (k+1)*(p*b+es+ec+b)+k < n)
    (hlower : star+(p+1)*choose (n-b) (k+1) ≤ competitor+es*choose n k)
    (hupper : canonical ≤ star+p*choose (n-m₀) (k+1)+ec*choose n k) :
    canonical < competitor := by
  let c := choose n k
  let d := choose (n-b) (k+1)
  have he := choose_dominates_error n b k (p*b+es+ec) ht
  change (p*b+es+ec)*c < d at he
  rw [Nat.add_mul, Nat.add_mul] at he
  have hm := choose_monotone_top (k := k+1) (show n-m₀ ≤ n by omega)
  have hdel := choose_deletion_loss n b k
  have hpre : choose (n-m₀) (k+1) ≤ d+b*c := Nat.le_trans hm hdel
  have hmul := Nat.mul_le_mul_left p hpre
  rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
  change star+(p+1)*d ≤ competitor+es*c at hlower
  rw [Nat.add_mul, Nat.one_mul] at hlower
  change canonical ≤ star+p*choose (n-m₀) (k+1)+ec*c at hupper
  omega

theorem coarse_numeric_threshold {n r b p es ec : Nat}
    (hr : 3 ≤ r) (hn : 2*r^5 ≤ n) (herror : p*b+es+ec+b ≤ 2*r^4) :
    (r-2)*(p*b+es+ec+b)+(r-3) < n := by
  have hm := Nat.mul_le_mul_left (r-2) herror
  have hex : 2*r^5 = (r-2)*(2*r^4) + (2*r^4)*2 := by
    rw [show r^5=r^4*r from Nat.pow_succ r 4]
    calc
      2*(r^4*r) = r*(2*r^4) := by ac_rfl
      _ = ((r-2)+2)*(2*r^4) := by
        rw [show r-2+2=r by omega]
      _ = (r-2)*(2*r^4)+(2*r^4)*2 := by
        rw [Nat.add_mul, Nat.mul_comm 2 (2*r^4)]
  have hp : r ≤ r^4 := by
    have hpos : 0 < r^3 := Nat.pow_pos (by omega)
    rw [show r^4=r^3*r from Nat.pow_succ r 3]
    have hm := Nat.mul_le_mul_right r (show 1 ≤ r^3 by omega)
    simpa only [Nat.one_mul] using hm
  have hq : (2*r^4)*2 = 4*r^4 := by
    calc
      (2*r^4)*2 = (2*2)*r^4 := by ac_rfl
      _ = 4*r^4 := rfl
  omega


theorem twice_choose_two (n : Nat) : 2*choose n 2 = (n-1)*n := by
  have h := choose_ratio n 1
  rw [choose_one] at h
  exact h

theorem six_choose_three (n : Nat) : 6*choose n 3 = (n-2)*((n-1)*n) := by
  have h := choose_ratio n 2
  change 3*choose n 3 = (n-2)*choose n 2 at h
  calc
    6*choose n 3 = 2*(3*choose n 3) := by rw [← Nat.mul_assoc]
    _ = 2*((n-2)*choose n 2) := by rw [h]
    _ = (n-2)*(2*choose n 2) := by ac_rfl
    _ = (n-2)*((n-1)*n) := by rw [twice_choose_two]

theorem error_budget_le_power {r b : Nat} (hr : 3 ≤ r) (hb : b ≤ r^2) :
    choose r 2*b + choose (b-1) 2 + choose (2*r-2) 3 + b ≤ 2*r^4 := by
  have hpow : r^2*r^2=r^4 := by rw [← Nat.pow_add]
  have hrpow : r ≤ r^2 := by
    rw [show r^2=r*r from Nat.pow_two r]
    have h := Nat.mul_le_mul_right r (show 1 ≤ r by omega)
    simpa only [Nat.one_mul] using h
  have h₁ : 2*(choose r 2*b) ≤ r^4 := by
    rw [← Nat.mul_assoc, twice_choose_two, ← hpow]
    have h : (r-1)*r ≤ r^2 := by
      rw [show r^2=r*r from Nat.pow_two r]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.mul_le_mul h hb
  have h₂ : 2*choose (b-1) 2 ≤ r^4 := by
    rw [twice_choose_two, ← hpow]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : 2*choose (2*r-2) 3 ≤ r^4 := by
    have hmax : ((2*r-2)-2)*(((2*r-2)-1)*(2*r-2)) ≤ (2*r)*((2*r)*(2*r)) := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    have hright : (2*r)*((2*r)*(2*r)) = 8*r^3 := by
      rw [show 8=2*2*2 by decide, show r^3=r*(r*r) by
        rw [show r^3=r^2*r from Nat.pow_succ r 2, Nat.pow_two]; ac_rfl]
      ac_rfl
    have hp : 8*r^3 ≤ 3*r^4 := by
      rw [show r^4 = r^3*r from Nat.pow_succ r 3]
      have h := Nat.mul_le_mul_right (r^3) (show 8 ≤ 3*r by omega)
      have hrhs : (3*r)*r^3 = 3*(r^3*r) := by ac_rfl
      rw [hrhs] at h
      exact h
    rw [hright] at hmax
    have h6 := six_choose_three (2*r-2)
    omega
  have h₄ : 2*b ≤ r^4 := by
    rw [← hpow]
    exact Nat.mul_le_mul (by omega) hb
  omega

theorem compare_small_candidate_explicit {n r b m₀ star canonical competitor : Nat}
    (hr : 3 ≤ r) (hn : 2*r^5 ≤ n) (hb : b ≤ r^2)
    (hlower : star+(choose r 2+1)*choose (n-b) (r-2) ≤ competitor+choose (b-1) 2*choose n (r-3))
    (hupper : canonical ≤ star+choose r 2*choose (n-m₀) (r-2)+choose (2*r-2) 3*choose n (r-3)) :
    canonical < competitor := by
  have he := error_budget_le_power hr hb
  have ht := coarse_numeric_threshold hr hn he
  exact compare_small_candidate_core (n := n) (b := b) (m₀ := m₀) (k := r-3)
    (p := choose r 2) (es := choose (b-1) 2) (ec := choose (2*r-2) 3) (star := star)
    (by simpa only [show r-3+1=r-2 by omega] using ht)
    (by simpa only [show r-3+1=r-2 by omega] using hlower)
    (by simpa only [show r-3+1=r-2 by omega] using hupper)



open scoped BigOperators

theorem choose_eq_mathlib (n k : Nat) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [choose_succ_succ, Nat.choose_succ_succ, ih, ih]

/-- Membership of the cyclic length-ell width interval starting at i.
Both coordinates in applications are in [0,2*ell+1). -/
def Window (ell i x : Nat) : Prop :=
  (i ≤ x ∧ x < i+ell) ∨ x+(2*ell+1) < i+ell

instance (ell i x : Nat) : Decidable (Window ell i x) := by
  unfold Window
  infer_instance

def leftStart (ell j : Nat) : Nat := if j=ell then 0 else j+ell+1

theorem leftStart_lt {ell j : Nat} (hj : 1 ≤ j) (hje : j ≤ ell) :
    leftStart ell j < 2*ell+1 := by
  unfold leftStart
  split <;> omega

theorem leftStart_inj {ell j k : Nat}
    (hj : 1 ≤ j) (hje : j ≤ ell) (hk : 1 ≤ k) (hke : k ≤ ell)
    (he : leftStart ell j = leftStart ell k) : j=k := by
  unfold leftStart at he
  split at he <;> split at he <;> omega

theorem right_shape {ell j x : Nat} (hj : j ≤ ell) (_hx : x < 2*ell+1) :
    Window ell j x ↔ j ≤ x ∧ x < j+ell := by
  unfold Window
  omega

theorem left_shape {ell j x : Nat} (hj : 1 ≤ j) (_hje : j ≤ ell) (hx : x < 2*ell+1) :
    Window ell (leftStart ell j) x ↔ x < j ∨ j+ell < x := by
  unfold leftStart Window
  split <;> omega

theorem right_only {ell d i : Nat} (hd : 1 ≤ d) (hde : d ≤ ell) (hi : i < 2*ell+1) :
    (Window ell i d ∧ ¬Window ell i 0) ↔ 1 ≤ i ∧ i ≤ d := by
  unfold Window
  omega

theorem left_only {ell d i : Nat} (hd : 1 ≤ d) (hde : d ≤ ell) (hi : i < 2*ell+1) :
    (Window ell i 0 ∧ ¬Window ell i d) ↔
      ∃ j, 1 ≤ j ∧ j ≤ d ∧ i=leftStart ell j := by
  constructor
  · intro h
    unfold Window at h
    by_cases hz : i=0
    · have hdl : d=ell := by omega
      exact ⟨d,hd,le_rfl,by simp [leftStart, hz, hdl]⟩
    · let j := i-ell-1
      have hj : 1 ≤ j := by dsimp [j]; omega
      have hjd : j ≤ d := by dsimp [j]; omega
      have hjel : j ≠ ell := by dsimp [j]; omega
      exact ⟨j,hj,hjd,by simp only [leftStart, ite_eq_right hjel]; dsimp [j]; omega⟩
  · rintro ⟨j,hj,hjd,rfl⟩
    have h₀ := left_shape (x := 0) hj (by omega : j ≤ ell) (show 0<2*ell+1 by omega)
    have h₁ := left_shape (x := d) hj (by omega : j ≤ ell) (show d<2*ell+1 by omega)
    refine ⟨h₀.mpr (Or.inl (by omega)), ?_⟩
    intro hw
    rcases h₁.mp hw with hh | hh <;> omega

def movingSum (ell : Nat) (δ : Nat → Nat) (i : Nat) : Nat :=
  ∑ x ∈ Finset.range (2*ell+1), if Window ell i x then δ x else 0

theorem moving_pair_sum {ell j : Nat} (δ : Nat → Nat)
    (hj : 1 ≤ j) (hje : j ≤ ell) :
    movingSum ell δ (leftStart ell j) + movingSum ell δ j + δ (j+ell) =
      ∑ x ∈ Finset.range (2*ell+1), δ x := by
  have hm : j+ell ∈ Finset.range (2*ell+1) := Finset.mem_range.mpr (by omega)
  have he : (∑ x ∈ Finset.range (2*ell+1), if x=j+ell then δ x else 0) = δ (j+ell) := by
    simp [hm]
  rw [← he]
  unfold movingSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hxlt := Finset.mem_range.mp hx
  simp only [left_shape hj hje hxlt, right_shape hje hxlt]
  split <;> split <;> split <;> omega

theorem moving_pair_disjoint {ell j n : Nat} (δ : Nat → Nat)
    (hj : 1 ≤ j) (hje : j ≤ ell) (hpos : 0 < δ (j+ell))
    (hwidth : ∑ x ∈ Finset.range (2*ell+1), δ x = n) :
    movingSum ell δ (leftStart ell j) + movingSum ell δ j < n := by
  have hm := moving_pair_sum δ hj hje
  omega


def OnlyLeft (ell d i : Nat) : Prop := Window ell i 0 ∧ ¬ Window ell i d
def OnlyRight (ell d i : Nat) : Prop := Window ell i d ∧ ¬ Window ell i 0
instance (ell d i : Nat) : Decidable (OnlyLeft ell d i) := by unfold OnlyLeft; infer_instance
instance (ell d i : Nat) : Decidable (OnlyRight ell d i) := by unfold OnlyRight; infer_instance

theorem reindex_left_sum {ell d : Nat} (hd : 1 ≤ d) (hde : d ≤ ell) (f : Nat → Int) :
    (∑ i ∈ (Finset.range (2*ell+1)).filter (OnlyLeft ell d), f i) =
      ∑ j ∈ Finset.Icc 1 d, f (leftStart ell j) := by
  symm
  apply Finset.sum_bij (fun j _ => leftStart ell j)
  · intro j hj
    have ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    have hlt := leftStart_lt hl (show j≤ell by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
      (left_only hd hde hlt).mpr ⟨j,hl,hu,rfl⟩⟩
  · intro j hj k hk he
    have ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    have ⟨hl',hu'⟩ := Finset.mem_Icc.mp hk
    exact leftStart_inj hl (by omega) hl' (by omega) he
  · intro i hi
    have ⟨hs,ho⟩ := Finset.mem_filter.mp hi
    obtain ⟨j,hl,hu,he⟩ := (left_only hd hde (Finset.mem_range.mp hs)).mp ho
    exact ⟨j,Finset.mem_Icc.mpr ⟨hl,hu⟩,he.symm⟩
  · intro j hj
    rfl

theorem right_filter_eq {ell d : Nat} (hd : 1 ≤ d) (hde : d ≤ ell) :
    (Finset.range (2*ell+1)).filter (OnlyRight ell d) = Finset.Icc 1 d := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨hi,ho⟩
    exact (right_only hd hde hi).mp ho
  · intro h
    have hi : i < 2*ell+1 := by omega
    exact ⟨hi,(right_only hd hde hi).mpr h⟩

def rowVariation (n r s : Nat) : Int :=
  contribution n r (s+1) + contribution n r (s-1) - 2*contribution n r s

/-- Only-starts reindexing lemma for all circular windows of the transfer. -/
theorem sum_row_variation_negative {n r ell d : Nat} (δ : Nat → Nat)
    (hr : 3 ≤ r) (hd : 1 ≤ d) (hde : d ≤ ell)
    (hwidth : ∑ x ∈ Finset.range (2*ell+1), δ x = n)
    (hpos : ∀ i < 2*ell+1, 0 < δ i)
    (hvalid : ∀ i < 2*ell+1, r-1 ≤ movingSum ell δ i) :
    (∑ i ∈ (Finset.range (2*ell+1)).filter (OnlyLeft ell d),
      rowVariation n r (movingSum ell δ i)) +
    (∑ i ∈ (Finset.range (2*ell+1)).filter (OnlyRight ell d),
      rowVariation n r (movingSum ell δ i)) < 0 := by
  rw [reindex_left_sum hd hde, right_filter_eq hd hde, ← Finset.sum_add_distrib]
  apply Finset.sum_neg
  · intro j hj
    have ⟨hj₁,hjd⟩ := Finset.mem_Icc.mp hj
    have hjl : j ≤ ell := by omega
    have hsum := moving_pair_disjoint δ hj₁ hjl (hpos (j+ell) (by omega)) hwidth
    have hsl := hvalid (leftStart ell j) (leftStart_lt hj₁ hjl)
    have hsr := hvalid j (by omega)
    exact pairVariation_negative hr hsl hsr hsum
  · exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hd⟩⟩

def windowEnergy (n r ell : Nat) (s : Nat → Nat) : Int :=
  B n r + ∑ i ∈ Finset.range (2*ell+1), contribution n r (s i)

/-- Strict transfer for the full cost when given the pointwise update equations
on the two normalized sites (0,d). -/
theorem normalized_exchange_of_updates {n r ell d : Nat} (δ : Nat → Nat)
    (hr : 3 ≤ r) (hd : 1 ≤ d) (hde : d ≤ ell)
    (hwidth : ∑ x ∈ Finset.range (2*ell+1), δ x = n)
    (hpos : ∀ i < 2*ell+1, 0 < δ i)
    (hvalid : ∀ i < 2*ell+1, r-1 ≤ movingSum ell δ i)
    (plus minus : Nat → Nat)
    (hleft : ∀ i < 2*ell+1, OnlyLeft ell d i →
      plus i = movingSum ell δ i+1 ∧ minus i = movingSum ell δ i-1)
    (hright : ∀ i < 2*ell+1, OnlyRight ell d i →
      plus i = movingSum ell δ i-1 ∧ minus i = movingSum ell δ i+1)
    (hother : ∀ i < 2*ell+1, ¬OnlyLeft ell d i → ¬OnlyRight ell d i →
      plus i = movingSum ell δ i ∧ minus i = movingSum ell δ i) :
    windowEnergy n r ell plus + windowEnergy n r ell minus <
      2*windowEnergy n r ell (movingSum ell δ) := by
  let c := movingSum ell δ
  have hsum := sum_row_variation_negative δ hr hd hde hwidth hpos hvalid
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib] at hsum
  have heq : ∑ i ∈ Finset.range (2*ell+1),
      (contribution n r (plus i) + contribution n r (minus i) - 2*contribution n r (c i)) =
      ∑ i ∈ Finset.range (2*ell+1),
       ((if OnlyLeft ell d i then rowVariation n r (c i) else 0)+
        (if OnlyRight ell d i then rowVariation n r (c i) else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hb := Finset.mem_range.mp hi
    by_cases hl : OnlyLeft ell d i
    · have hnot : ¬OnlyRight ell d i := by
        intro hh
        exact hh.2 hl.1
      obtain ⟨hp,hm⟩ := hleft i hb hl
      rw [hp,hm,ite_eq_left hl,ite_eq_right hnot]
      simp [rowVariation,c]
    · by_cases hr' : OnlyRight ell d i
      · obtain ⟨hp,hm⟩ := hright i hb hr'
        rw [hp,hm,ite_eq_right hl,ite_eq_left hr']
        simp [rowVariation,c, add_comm]
      · obtain ⟨hp,hm⟩ := hother i hb hl hr'
        rw [hp,hm,ite_eq_right hl,ite_eq_right hr']
        simp [c, two_mul]
  rw [← heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold windowEnergy
  dsimp [c] at hsum
  omega


/-- Move one unit from coordinate q to coordinate p. The update lemmas
always require distinct coordinates and positive donating width. -/
def transferWidth (δ : Nat → Nat) (p q i : Nat) : Nat :=
  if i=p then δ i+1 else if i=q then δ i-1 else δ i

theorem transferWidth_cast (δ : Nat → Nat) {p q : Nat}
    (hne : p≠q) (hq : 0 < δ q) (i : Nat) :
    (transferWidth δ p q i : Int) = (δ i : Int)+(if i=p then 1 else 0)-(if i=q then 1 else 0) := by
  by_cases hp : i=p
  · subst i
    simp [transferWidth,hne]
  · by_cases hiq : i=q
    · subst i
      simp only [transferWidth, ite_eq_right hp, ite_true, Int.add_zero]
      omega
    · simp [transferWidth,hp,hiq]

theorem movingSum_transfer (δ : Nat → Nat) {ell p q : Nat}
    (hp : p < 2*ell+1) (hq : q < 2*ell+1) (hne : p≠q) (hqpos : 0 < δ q) (i : Nat) :
    (movingSum ell (transferWidth δ p q) i : Int) =
      (movingSum ell δ i : Int)+(if Window ell i p then 1 else 0)-(if Window ell i q then 1 else 0) := by
  unfold movingSum
  rw [Nat.cast_sum, Nat.cast_sum]
  let S := Finset.range (2*ell+1)
  change (∑ x ∈ S, ((if Window ell i x then transferWidth δ p q x else 0 : Nat) : Int)) =
    (∑ x ∈ S, ((if Window ell i x then δ x else 0 : Nat) : Int)) +
      (if Window ell i p then 1 else 0)-(if Window ell i q then 1 else 0)
  calc
    _ = ∑ x ∈ S, (((if Window ell i x then δ x else 0 : Nat) : Int) +
          (if x=p then (if Window ell i x then (1:Int) else 0) else 0) -
          (if x=q then (if Window ell i x then (1:Int) else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hw : Window ell i x
      · simp only [ite_eq_left hw]
        exact transferWidth_cast δ hne hqpos x
      · simp [hw]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [S, hp, hq]

theorem transferred_total (δ : Nat → Nat) {ell p q : Nat}
    (hp : p < 2*ell+1) (hq : q < 2*ell+1) (hne : p≠q) (hqpos : 0 < δ q) :
    ∑ i ∈ Finset.range (2*ell+1), transferWidth δ p q i =
      ∑ i ∈ Finset.range (2*ell+1), δ i := by
  have hc : ((∑ i ∈ Finset.range (2*ell+1), transferWidth δ p q i : Nat) : Int) =
       ((∑ i ∈ Finset.range (2*ell+1), δ i : Nat) : Int) := by
    push_cast
    simp only [transferWidth_cast δ hne hqpos, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [hp,hq]
  exact_mod_cast hc

theorem normalized_exchange {n r ell d : Nat} (δ : Nat → Nat)
    (hr : 3 ≤ r) (hd : 1 ≤ d) (hde : d ≤ ell)
    (hwidth : ∑ x ∈ Finset.range (2*ell+1), δ x = n)
    (hpos : ∀ i < 2*ell+1, 0 < δ i)
    (hvalid : ∀ i < 2*ell+1, r-1 ≤ movingSum ell δ i) :
    windowEnergy n r ell (movingSum ell (transferWidth δ 0 d)) +
      windowEnergy n r ell (movingSum ell (transferWidth δ d 0)) <
      2*windowEnergy n r ell (movingSum ell δ) := by
  have h₀ : 0 < 2*ell+1 := by omega
  have hd' : d < 2*ell+1 := by omega
  have a (i : Nat) := movingSum_transfer δ h₀ hd' (by omega : 0≠d) (hpos d hd') i
  have b (i : Nat) := movingSum_transfer δ hd' h₀ (by omega : d≠0) (hpos 0 h₀) i
  apply normalized_exchange_of_updates δ hr hd hde hwidth hpos hvalid
  · intro i hi hh
    obtain ⟨hl,hnr⟩ := hh
    have ha := a i
    have hb := b i
    simp only [ite_eq_left hl,ite_eq_right hnr] at ha hb
    omega
  · intro i hi hh
    obtain ⟨hr',hnl⟩ := hh
    have ha := a i
    have hb := b i
    simp only [ite_eq_left hr',ite_eq_right hnl] at ha hb
    omega
  · intro i hi hnl hnr
    have ha := a i
    have hb := b i
    unfold OnlyLeft at hnl
    unfold OnlyRight at hnr
    by_cases hw₀ : Window ell i 0 <;> by_cases hw₁ : Window ell i d
    · simp [hw₀,hw₁] at ha hb
      omega
    · exact (hnl ⟨hw₀,hw₁⟩).elim
    · exact (hnr ⟨hw₁,hw₀⟩).elim
    · simp [hw₀,hw₁] at ha hb
      omega


def windowSites (ell i : Nat) : Finset Nat :=
  (Finset.range (2*ell+1)).filter (Window ell i)

theorem movingSum_sites (ell : Nat) (δ : Nat → Nat) (i : Nat) :
    movingSum ell δ i = ∑ x ∈ windowSites ell i, δ x := by
  simp [movingSum,windowSites,Finset.sum_filter]

theorem windowSites_card {ell i : Nat} (hi : i < 2*ell+1) :
    (windowSites ell i).card = ell := by
  let m := 2*ell+1
  by_cases hn : i+ell ≤ m
  · have he : windowSites ell i = Finset.Ico i (i+ell) := by
      ext x
      simp only [windowSites,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,Window]
      dsimp [m] at hn
      omega
    rw [he,Nat.card_Ico]
    omega
  · have he : windowSites ell i =
        Finset.Ico i m ∪ Finset.range (i+ell-m) := by
      ext x
      simp only [windowSites,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_Ico,Window]
      dsimp [m] at *
      omega
    have hd : Disjoint (Finset.Ico i m) (Finset.range (i+ell-m)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
      have hw := Finset.mem_range.mp hy
      dsimp [m] at *
      omega
    rw [he,Finset.card_union_of_disjoint hd,Nat.card_Ico,Finset.card_range]
    dsimp [m] at *
    omega

theorem movingSum_atLeastEll {ell i : Nat} (δ : Nat → Nat)
    (hi : i < 2*ell+1) (hpos : ∀ x < 2*ell+1, 0 < δ x) :
    ell ≤ movingSum ell δ i := by
  rw [movingSum_sites]
  have hu : ∑ x ∈ windowSites ell i, (1:Nat) ≤ ∑ x ∈ windowSites ell i, δ x :=
    Finset.sum_le_sum (fun x hx => hpos x (Finset.mem_range.mp (Finset.mem_filter.mp hx).1))
  simpa [windowSites_card hi] using hu

theorem movingSum_marked_lower {ell i q : Nat} (δ : Nat → Nat)
    (hi : i < 2*ell+1) (hq : q < 2*ell+1) (hw : Window ell i q)
    (hpos : ∀ x < 2*ell+1, 0 < δ x) :
    δ q + (ell-1) ≤ movingSum ell δ i := by
  let S := windowSites ell i
  have hqm : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,hw⟩
  have hs : ∑ x ∈ S.erase q, δ x + δ q = ∑ x ∈ S, δ x :=
    Finset.sum_erase_add S δ hqm
  have hu : ∑ x ∈ S.erase q, (1:Nat) ≤ ∑ x ∈ S.erase q, δ x :=
    Finset.sum_le_sum (fun x hx => hpos x (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1))
  simp only [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one,
    Finset.card_erase_of_mem hqm, show S.card=ell from windowSites_card hi] at hu
  rw [movingSum_sites]
  change δ q+(ell-1) ≤ ∑ x ∈ S, δ x
  omega

def ValidWidth (n r ell : Nat) (δ : Nat → Nat) : Prop :=
  (∑ x ∈ Finset.range (2*ell+1), δ x = n) ∧
  (∀ i < 2*ell+1, 0 < δ i) ∧
  (∀ i < 2*ell+1, r-1 ≤ movingSum ell δ i)

def MinWidth (n r ell : Nat) (δ : Nat → Nat) : Prop :=
  ValidWidth n r ell δ ∧
  ∀ ε : Nat → Nat, ValidWidth n r ell ε →
    windowEnergy n r ell (movingSum ell δ) ≤ windowEnergy n r ell (movingSum ell ε)

theorem valid_width_transfer_of_donor {n r ell p q : Nat} {δ : Nat → Nat}
    (hel : 1 ≤ ell) (hp : p < 2*ell+1) (hq : q < 2*ell+1) (hne : p≠q)
    (hy : ValidWidth n r ell δ) (hbig : max 1 (r-ell) < δ q) :
    ValidWidth n r ell (transferWidth δ p q) := by
  obtain ⟨hs,hpos,hwin⟩ := hy
  refine ⟨(transferred_total δ hp hq hne (hpos q hq)).trans hs, ?_, ?_⟩
  · intro i hi
    have h := hpos i hi
    unfold transferWidth
    by_cases hip : i=p
    · simp [hip]
    · by_cases hiq : i=q
      · have hb : 1 < δ q := lt_of_le_of_lt (le_max_left ..) hbig
        simp only [ite_eq_right hip, ite_eq_left hiq]
        simpa [hiq] using (show 0<δ q-1 by omega)
      · simp [hip,hiq,h]
  · intro i hi
    have hh := movingSum_transfer δ hp hq hne (hpos q hq) i
    have hv := hwin i hi
    by_cases hq' : Window ell i q
    · have hmarked := movingSum_marked_lower δ hi hq hq' hpos
      have hb : r-ell < δ q := lt_of_le_of_lt (le_max_right ..) hbig
      by_cases hp' : Window ell i p <;> simp only [hp',hq',ite_true,ite_false] at hh <;> omega
    · by_cases hp' : Window ell i p <;> simp only [hp',hq',ite_true,ite_false] at hh <;> omega

theorem normalized_min_no_two_big {n r ell d : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hd : 1 ≤ d) (hde : d ≤ ell)
    (hm : MinWidth n r ell δ) :
    ¬(max 1 (r-ell) < δ 0 ∧ max 1 (r-ell) < δ d) := by
  rintro ⟨h0,h1⟩
  have hh₀ : 0 < 2*ell+1 := by omega
  have hhd : d < 2*ell+1 := by omega
  have hp := valid_width_transfer_of_donor (by omega) hh₀ hhd (by omega) hm.1 h1
  have hq := valid_width_transfer_of_donor (by omega) hhd hh₀ (by omega) hm.1 h0
  have hminp := hm.2 _ hp
  have hminm := hm.2 _ hq
  have hlt := normalized_exchange δ hr hd hde hm.1.1 hm.1.2.1 hm.1.2.2
  omega


/-- Addition of a rotation offset, with one wrap. -/
def spin (m a i : Nat) : Nat := if i+a<m then i+a else i+a-m

theorem spin_lt {m a i : Nat} (ha : a ≤ m) (hi : i < m) : spin m a i < m := by
  unfold spin
  split <;> omega

theorem spin_inverse {m a i : Nat} (ha : a ≤ m) (hi : i < m) :
    spin m (m-a) (spin m a i) = i := by
  unfold spin
  split <;> split <;> omega

theorem spin_zero {m a : Nat} (ha : a < m) : spin m a 0 = a := by
  unfold spin
  split <;> omega

theorem spin_inverse_other {m a i : Nat} (ha : a ≤ m) (hi : i < m) :
    spin m a (spin m (m-a) i) = i := by
  simpa only [show m-(m-a)=a by omega] using (spin_inverse (m := m) (a := m-a) (i := i) (by omega) hi)

theorem spin_window {ell a i j : Nat}
    (ha : a ≤ 2*ell+1) (hi : i < 2*ell+1) (hj : j < 2*ell+1) :
    Window ell (spin (2*ell+1) a i) (spin (2*ell+1) a j) ↔ Window ell i j := by
  unfold Window spin
  by_cases hp : i+a<2*ell+1 <;> by_cases hq : j+a<2*ell+1 <;> simp only [hp,hq,ite_true,ite_false] <;> omega

theorem sum_spin {α : Type} [AddCommMonoid α] {m a : Nat} (ha : a ≤ m) (f : Nat → α) :
    (∑ i ∈ Finset.range m, f (spin m a i)) = ∑ i ∈ Finset.range m, f i := by
  apply Finset.sum_nbij' (spin m a) (spin m (m-a))
  · intro i hi
    exact Finset.mem_range.mpr (spin_lt ha (Finset.mem_range.mp hi))
  · intro i hi
    exact Finset.mem_range.mpr (spin_lt (by omega) (Finset.mem_range.mp hi))
  · intro i hi
    exact spin_inverse ha (Finset.mem_range.mp hi)
  · intro i hi
    exact spin_inverse_other ha (Finset.mem_range.mp hi)
  · intro i hi
    rfl

def rotatedWidth (ell a : Nat) (δ : Nat → Nat) (i : Nat) : Nat :=
  δ (spin (2*ell+1) a i)

theorem movingSum_rotation (δ : Nat → Nat) {ell a i : Nat}
    (ha : a ≤ 2*ell+1) (hi : i < 2*ell+1) :
    movingSum ell (rotatedWidth ell a δ) i =
      movingSum ell δ (spin (2*ell+1) a i) := by
  unfold movingSum
  rw [← sum_spin ha (fun x => if Window ell (spin (2*ell+1) a i) x then δ x else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  have hh := spin_window ha hi (Finset.mem_range.mp hx)
  simp only [hh,rotatedWidth]

theorem energy_rotation (δ : Nat → Nat) {n r ell a : Nat} (ha : a ≤ 2*ell+1) :
    windowEnergy n r ell (movingSum ell (rotatedWidth ell a δ)) =
      windowEnergy n r ell (movingSum ell δ) := by
  unfold windowEnergy
  congr 1
  rw [← sum_spin ha (fun i => contribution n r (movingSum ell δ i))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [movingSum_rotation δ ha (Finset.mem_range.mp hx)]

theorem valid_width_rotation {n r ell a : Nat} {δ : Nat → Nat}
    (ha : a ≤ 2*ell+1) (hv : ValidWidth n r ell δ) :
    ValidWidth n r ell (rotatedWidth ell a δ) := by
  obtain ⟨hw,hp,hvalid⟩ := hv
  refine ⟨(sum_spin ha δ).trans hw, ?_, ?_⟩
  · intro i hi
    exact hp _ (spin_lt ha hi)
  · intro i hi
    rw [movingSum_rotation δ ha hi]
    exact hvalid _ (spin_lt ha hi)

theorem min_width_rotation {n r ell a : Nat} {δ : Nat → Nat}
    (ha : a ≤ 2*ell+1) (hm : MinWidth n r ell δ) :
    MinWidth n r ell (rotatedWidth ell a δ) := by
  refine ⟨valid_width_rotation ha hm.1, ?_⟩
  intro ε hv
  rw [energy_rotation δ ha]
  exact hm.2 ε hv

theorem positive_short_distance {ell p q : Nat}
    (hp : p < 2*ell+1) (hq : q < 2*ell+1) (hne : p≠q) :
    (∃ d, 1 ≤ d ∧ d ≤ ell ∧ spin (2*ell+1) p d=q) ∨
    (∃ d, 1 ≤ d ∧ d ≤ ell ∧ spin (2*ell+1) q d=p) := by
  unfold spin
  by_cases h : p<q
  · by_cases hh : q-p ≤ ell
    · left
      exact ⟨q-p,by omega,hh,by split <;> omega⟩
    · right
      exact ⟨p+(2*ell+1)-q,by omega,by omega,by split <;> omega⟩
  · by_cases hh : p-q ≤ ell
    · right
      exact ⟨p-q,by omega,hh,by split <;> omega⟩
    · left
      exact ⟨q+(2*ell+1)-p,by omega,by omega,by split <;> omega⟩

/-- At each rank there can be at most one oversized gap in any minimizer. -/
theorem min_no_two_big {n r ell p q : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hp : p < 2*ell+1) (hq : q < 2*ell+1) (hne : p≠q)
    (hm : MinWidth n r ell δ) :
    ¬(max 1 (r-ell) < δ p ∧ max 1 (r-ell) < δ q) := by
  rintro ⟨hpb,hqb⟩
  rcases positive_short_distance hp hq hne with ⟨d,hd,hde,hrot⟩ | ⟨d,hd,hde,hrot⟩
  · have hm' := min_width_rotation (show p≤2*ell+1 by omega) hm
    have hh := normalized_min_no_two_big hr hd hde hm'
    apply hh
    simpa only [rotatedWidth,spin_zero hp,hrot] using And.intro hpb hqb
  · have hm' := min_width_rotation (show q≤2*ell+1 by omega) hm
    have hh := normalized_min_no_two_big hr hd hde hm'
    apply hh
    simpa only [rotatedWidth,spin_zero hq,hrot] using And.intro hqb hpb




def consecutiveWidth (n ell i : Nat) : Nat := if i=0 then n-2*ell else 1

theorem movingSum_consecutive {n ell i : Nat} (hel : 1 ≤ ell)
    (hn : 2*ell+1 ≤ n) (hi : i < 2*ell+1) :
    movingSum ell (consecutiveWidth n ell) i =
      if Window ell i 0 then n-ell-1 else ell := by
  rw [movingSum_sites]
  let S := windowSites ell i
  have hc : S.card=ell := windowSites_card hi
  by_cases hw : Window ell i 0
  · have hm : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hw⟩
    have hs := Finset.sum_erase_add S (consecutiveWidth n ell) hm
    have hsmall : ∑ x ∈ S.erase 0, consecutiveWidth n ell x = ell-1 := by
      have h := Finset.sum_const_nat (s := S.erase 0) (m := 1)
        (f := consecutiveWidth n ell) (fun x hx => by
          simp [consecutiveWidth,(Finset.mem_erase.mp hx).1])
      simpa [hc,Finset.card_erase_of_mem hm] using h
    rw [hsmall] at hs
    have hz : consecutiveWidth n ell 0=n-2*ell := by simp [consecutiveWidth]
    rw [hz] at hs
    rw [ite_eq_left hw]
    change ∑ x ∈ S, consecutiveWidth n ell x = _
    omega
  · have hs : ∑ x ∈ S, consecutiveWidth n ell x=ell := by
      have h := Finset.sum_const_nat (s := S) (m := 1) (f := consecutiveWidth n ell)
        (fun x hx => by
          have hxw := (Finset.mem_filter.mp (show x ∈ windowSites ell i from hx)).2
          have hne : x≠0 := by
            intro he
            subst x
            exact hw hxw
          simp [consecutiveWidth,hne])
      simpa [hc] using h
    simpa [ite_eq_right hw, S] using hs

theorem consecutive_affected_count {ell : Nat} (hel : 1 ≤ ell) :
    ((Finset.range (2*ell+1)).filter (fun i => Window ell i 0)).card = ell := by
  have he : (Finset.range (2*ell+1)).filter (fun i => Window ell i 0) =
      insert 0 (Finset.Ico (ell+2) (2*ell+1)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hl,hw⟩ := Finset.mem_filter.mp hx
      have hl' := Finset.mem_range.mp hl
      unfold Window at hw
      rw [Finset.mem_insert,Finset.mem_Ico]
      omega
    · intro hx
      rw [Finset.mem_insert,Finset.mem_Ico] at hx
      have hl : x < 2*ell+1 := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,?_⟩
      unfold Window
      omega
  rw [he,Finset.card_insert_of_notMem (by simp),Nat.card_Ico]
  omega

theorem consecutive_unaffected_count {ell : Nat} (hel : 1 ≤ ell) :
    ((Finset.range (2*ell+1)).filter (fun i => ¬Window ell i 0)).card = ell+1 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2*ell+1))
    (fun i => Window ell i 0)
  rw [consecutive_affected_count hel,Finset.card_range] at h
  omega

theorem consecutive_window_energy {n r ell : Nat}
    (hel : 1 ≤ ell) (hr : 2 ≤ r) (hn : 2*ell+1 ≤ n) :
    windowEnergy n r ell (movingSum ell (consecutiveWidth n ell)) = consecutiveCost n r ell := by
  unfold windowEnergy
  have he : ∑ i ∈ Finset.range (2*ell+1), contribution n r (movingSum ell (consecutiveWidth n ell) i) =
      ∑ i ∈ Finset.range (2*ell+1),
        if Window ell i 0 then contribution n r (n-ell-1) else contribution n r ell := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [movingSum_consecutive hel hn (Finset.mem_range.mp hi)]
    split <;> rfl
  rw [he,Finset.sum_ite,Finset.sum_const,Finset.sum_const,
      consecutive_affected_count hel,consecutive_unaffected_count hel]
  simp only [nsmul_eq_mul, Int.natCast_add, Nat.cast_one]
  have hs := B_pascal (ell-1) (r-1)
  have hl := B_pascal (n-ell-2) (r-1)
  rw [show ell-1+1=ell by omega, show r-1+1=r by omega] at hs
  rw [show n-ell-2+1=n-ell-1 by omega, show r-1+1=r by omega] at hl
  unfold consecutiveCost contribution smallFrame largeFrame
  rw [show n-(n-ell-1)-1=ell by omega,
      show n-ell-2+1=n-ell-1 by omega,
      show n-ell-1-1=n-ell-2 by omega,
      show r-2+2=r by omega, show r-2+1=r-1 by omega]
  rw [hs,hl]
  ring

theorem movingSum_congr_on_range (ell : Nat) {δ ε : Nat → Nat}
    (h : ∀ i < 2*ell+1, δ i=ε i) (j : Nat) :
    movingSum ell δ j = movingSum ell ε j := by
  unfold movingSum
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem width_energy_congr_on_range (n r ell : Nat) {δ ε : Nat → Nat}
    (h : ∀ i < 2*ell+1, δ i=ε i) :
    windowEnergy n r ell (movingSum ell δ) = windowEnergy n r ell (movingSum ell ε) := by
  unfold windowEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [movingSum_congr_on_range ell h i]

theorem min_large_consecutive {n r ell : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hel : r-1 ≤ ell) (hm : MinWidth n r ell δ) :
    ∃ a < 2*ell+1, ∀ i < 2*ell+1, rotatedWidth ell a δ i = consecutiveWidth n ell i := by
  have hex : ∃ a < 2*ell+1, ∀ i < 2*ell+1, i≠a → δ i=1 := by
    by_cases h : ∃ a < 2*ell+1, 1 < δ a
    · obtain ⟨a,hal,ha⟩ := h
      refine ⟨a,hal,?_⟩
      intro i hil hne
      have hs := hm.1.2.1 i hil
      have ht := min_no_two_big hr hal hil (Ne.symm hne) hm
      rw [show max 1 (r-ell)=1 by omega] at ht
      omega
    · refine ⟨0,by omega,?_⟩
      intro i hil hne
      have hp := hm.1.2.1 i hil
      by_cases hh : 1 < δ i
      · exact (h ⟨i,hil,hh⟩).elim
      · omega
  obtain ⟨a,ha,ha'⟩ := hex
  let ε := rotatedWidth ell a δ
  have ho : ∀ i < 2*ell+1, i≠0 → ε i=1 := by
    intro i hi hne
    apply ha' _ (spin_lt (by omega) hi)
    intro he
    have h₀ := spin_zero ha
    have ht := spin_inverse (show a≤2*ell+1 by omega) hi
    have ht₀ := spin_inverse (i := 0) (show a≤2*ell+1 by omega) (by omega)
    rw [he] at ht
    rw [h₀] at ht₀
    omega
  have hv := valid_width_rotation (show a≤2*ell+1 by omega) hm.1
  let S := Finset.range (2*ell+1)
  have hzero : 0 ∈ S := Finset.mem_range.mpr (by omega)
  have hsum : ∑ i ∈ S.erase 0, ε i = 2*ell := by
    have h := Finset.sum_const_nat (s := S.erase 0) (m := 1) (f := ε)
      (fun i hi => ho i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1)
    simpa [Finset.card_erase_of_mem hzero,S] using h
  have ht := Finset.sum_erase_add S ε hzero
  have hw : (∑ i ∈ S, ε i) = n := hv.1
  rw [hsum,hw] at ht
  have ha0 : ε 0=n-2*ell := by omega
  refine ⟨a,ha,?_⟩
  intro i hi
  change ε i = consecutiveWidth n ell i
  by_cases hz : i=0
  · subst i
    simpa [consecutiveWidth] using ha0
  · simpa [consecutiveWidth,hz] using ho i hi hz

theorem min_large_energy {n r ell : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hel : r-1 ≤ ell) (hn : 2*ell+1 ≤ n) (hm : MinWidth n r ell δ) :
    windowEnergy n r ell (movingSum ell δ) = consecutiveCost n r ell := by
  obtain ⟨a,ha,hw⟩ := min_large_consecutive hr hel hm
  rw [← energy_rotation δ (show a≤2*ell+1 by omega),
    width_energy_congr_on_range n r ell hw]
  exact consecutive_window_energy (by omega) (by omega) hn



theorem movingSum_nowrap {ell j : Nat} (δ : Nat → Nat) (hj : j ≤ ell) :
    movingSum ell δ j = ∑ x ∈ Finset.range ell, δ (j+x) := by
  rw [movingSum_sites]
  have hs : windowSites ell j=Finset.Ico j (j+ell) := by
    ext x
    simp only [windowSites,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,Window]
    omega
  rw [hs]
  symm
  apply Finset.sum_nbij' (fun x => j+x) (fun x => x-j)
  · intro x hx
    have hh := Finset.mem_range.mp hx
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro x hx
    have ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_range.mpr (by omega)
  · intro x hx
    omega
  · intro x hx
    have ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hx
    omega
  · intro x hx
    rfl

theorem movingSum_blocks {ell j : Nat} (δ : Nat → Nat) (hj : j ≤ ell) :
    movingSum ell δ j = (∑ x ∈ Finset.range (ell-j), δ (j+x)) +
      (∑ y ∈ Finset.range j, δ (ell+y)) := by
  rw [movingSum_nowrap δ hj]
  conv_lhs => rw [show ell=ell-j+j from (Nat.sub_add_cancel hj).symm,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show j+(ell-j+i)=ell+i by omega]

/-- Staircase for a short core whose single giant width was rotated
to core index 2*ell. -/
def blocksFrom (ell : Nat) (δ : Nat → Nat) (i : Nat) : Nat → List ColumnBlock
  | 0 => []
  | k+1 =>
    ⟨δ i, ∑ j ∈ Finset.range (i+1), δ (ell+j)⟩ :: blocksFrom ell δ (i+1) k

theorem blocksFrom_length (ell i k : Nat) (δ : Nat → Nat) :
    (blocksFrom ell δ i k).length=k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change (blocksFrom ell δ (i+1) k).length+1=k+1
    rw [ih]

theorem blocksFrom_width (ell i k : Nat) (δ : Nat → Nat) :
    totalWidth (blocksFrom ell δ i k) = ∑ j ∈ Finset.range k, δ (i+j) := by
  induction k generalizing i with
  | zero => simp [blocksFrom,totalWidth]
  | succ k ih =>
    change δ i+totalWidth (blocksFrom ell δ (i+1) k) = ∑ j ∈ Finset.range (k+1), δ (i+j)
    rw [ih,Finset.sum_range_succ']
    simp [Nat.add_comm,Nat.add_left_comm]

theorem blocksFrom_valid {n r ell i k : Nat} {δ : Nat → Nat}
    (hv : ValidWidth n r ell δ) (hend : i+k=ell) :
    validBlocks (r-1) (blocksFrom ell δ i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    have hile : i+1≤ell := by omega
    have he : ell-(i+1)=k := by omega
    have hh := hv.2.2 (i+1) (by omega)
    rw [movingSum_blocks δ hile,he] at hh
    change 0<δ i ∧ 0 < (∑ j ∈ Finset.range (i+1), δ (ell+j)) ∧
      r-1-totalWidth (blocksFrom ell δ (i+1) k) ≤ (∑ j ∈ Finset.range (i+1), δ (ell+j)) ∧
      validBlocks (r-1) (blocksFrom ell δ (i+1) k)
    refine ⟨hv.2.1 i (by omega), ?_, ?_, ih (by omega)⟩
    · have hpos := hv.2.1 ell (by omega)
      have hsum : δ ell ≤ ∑ j ∈ Finset.range (i+1), δ (ell+j) := by
        simpa using (Finset.single_le_sum (f := fun j=>δ (ell+j)) (fun _ _=>Nat.zero_le _)
          (Finset.mem_range.mpr (show 0 < i + 1 by omega)))
      omega
    · rw [blocksFrom_width]
      omega

def staircasePairCount (ell : Nat) (δ : Nat → Nat) : Nat :=
  totalArea (blocksFrom ell δ 0 ell)

theorem short_core_pair_count {n r ell : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hel : ell < r-1) (hv : ValidWidth n r ell δ) :
    choose r 2 < staircasePairCount ell δ := by
  have hb : (blocksFrom ell δ 0 ell).length < r-1 := by rw [blocksFrom_length]; exact hel
  have hw : r-1 ≤ totalWidth (blocksFrom ell δ 0 ell) := by
    rw [blocksFrom_width,← movingSum_nowrap δ (show 0≤ell by omega)]
    exact hv.2.2 0 (by omega)
  exact staircase_pairs_lower_strict (by omega) (blocksFrom_valid hv (Nat.zero_add _)) hb hw

theorem min_short_region {n r ell : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (_hel : 1 ≤ ell) (hshort : ell < r-1) (hm : MinWidth n r ell δ) :
    ∃ a ≤ 2*ell+1, let ε := rotatedWidth ell a δ
      MinWidth n r ell ε ∧ (∀ i < 2*ell, ε i≤r-ell) ∧
      1+(∑ i ∈ Finset.range (2*ell), ε i) ≤ r^2 := by
  have hex : ∃ a < 2*ell+1, ∀ i < 2*ell+1, i≠a → δ i≤r-ell := by
    by_cases h : ∃ a < 2*ell+1, r-ell < δ a
    · obtain ⟨a,hal,ha⟩ := h
      refine ⟨a,hal,?_⟩
      intro i hil hne
      have ht := min_no_two_big hr hal hil (Ne.symm hne) hm
      rw [show max 1 (r-ell)=r-ell by omega] at ht
      omega
    · refine ⟨0,by omega,?_⟩
      intro i hil hne
      by_cases hh : r-ell < δ i
      · exact (h ⟨i,hil,hh⟩).elim
      · omega
  obtain ⟨a,ha,ha'⟩ := hex
  let ε := rotatedWidth ell (a+1) δ
  have hspin : spin (2*ell+1) (a+1) (2*ell)=a := by
    unfold spin
    split <;> omega
  have he : ∀ i < 2*ell, ε i≤r-ell := by
    intro i hi
    apply ha' _ (spin_lt (by omega) (by omega))
    intro hisame
    have hi' := spin_inverse (m := 2*ell+1) (a := a+1) (i := i) (by omega) (by omega)
    have hlast := spin_inverse (m := 2*ell+1) (a := a+1) (i := 2*ell) (by omega) (by omega)
    rw [hisame] at hi'
    rw [hspin] at hlast
    omega
  refine ⟨a+1,by omega,min_width_rotation (by omega) hm,he,?_⟩
  have hsum : (∑ i ∈ Finset.range (2*ell), ε i) ≤ (2*ell)*(r-ell) := by
    have hu : ∑ i ∈ Finset.range (2*ell), ε i ≤ ∑ i ∈ Finset.range (2*ell), (r-ell) :=
      Finset.sum_le_sum (fun i hi => he i (Finset.mem_range.mp hi))
    simpa [nsmul_eq_mul] using hu
  have hsq : 2*((2*ell)*(r-ell)) ≤ r^2 := by
    zify [show ell ≤ r by omega]
    nlinarith [sq_nonneg ((r:Int)-2*(ell:Int))]
  have hr2 : 2 ≤ r^2 := by nlinarith
  change 1+(∑ i ∈ Finset.range (2*ell), ε i) ≤ r^2
  omega


theorem consecutive_width_valid {n r ell : Nat}
    (hel : r-1 ≤ ell) (hn : 2*ell+1 ≤ n) :
    ValidWidth n r ell (consecutiveWidth n ell) := by
  let S := Finset.range (2*ell+1)
  have hz : 0 ∈ S := Finset.mem_range.mpr (by omega)
  have hsmall : ∑ i ∈ S.erase 0, consecutiveWidth n ell i = 2*ell := by
    have hh := Finset.sum_const_nat (s := S.erase 0) (m := 1) (f := consecutiveWidth n ell)
      (fun x hx => by simp [consecutiveWidth,(Finset.mem_erase.mp hx).1])
    simpa [S,Finset.card_erase_of_mem hz] using hh
  have hw := Finset.sum_erase_add S (consecutiveWidth n ell) hz
  rw [hsmall] at hw
  have ht : ∑ x ∈ S, consecutiveWidth n ell x=n := by
    have h₀ : consecutiveWidth n ell 0=n-2*ell := by simp [consecutiveWidth]
    omega
  have hp : ∀ i < 2*ell+1, 0 < consecutiveWidth n ell i := by
    intro i hi
    unfold consecutiveWidth
    split <;> omega
  refine ⟨ht,hp,?_⟩
  intro i hi
  exact le_trans hel (movingSum_atLeastEll _ hi hp)

theorem consecutive_cost_rank_order {n r lo hi : Nat}
    (hr : 3 ≤ r) (hlo : r-1 ≤ lo) (hord : lo < hi) (hhi : 2*hi+1 ≤ n) :
    consecutiveCost n r lo < consecutiveCost n r hi := by
  induction hi with
  | zero => omega
  | succ hi ih =>
    by_cases h : lo=hi
    · subst lo
      exact consecutive_cost_strict hr hlo (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (consecutive_cost_strict hr (by omega) (by omega))

theorem compare_small_candidate_int {n r b m₀ : Nat} {star canonical competitor : Int}
    (hr : 3 ≤ r) (hn : 2*r^5 ≤ n) (hb : b ≤ r^2)
    (hlower : star+((choose r 2+1)*choose (n-b) (r-2) : Nat) ≤
      competitor+(choose (b-1) 2*choose n (r-3) : Nat))
    (hupper : canonical ≤ star+(choose r 2*choose (n-m₀) (r-2) : Nat)+
      (choose (2*r-2) 3*choose n (r-3) : Nat)) :
    canonical < competitor := by
  let k := r-3
  let p := choose r 2
  let es := choose (b-1) 2
  let ec := choose (2*r-2) 3
  let c := choose n k
  let d := choose (n-b) (k+1)
  have hk : k+1=r-2 := by dsimp [k]; omega
  have he := error_budget_le_power hr hb
  have ht : (k+1)*(p*b+es+ec+b)+k<n := by
    rw [hk]
    exact coarse_numeric_threshold hr hn he
  have herr := choose_dominates_error n b k (p*b+es+ec) ht
  change (p*b+es+ec)*c<d at herr
  rw [Nat.add_mul,Nat.add_mul] at herr
  have herr' : ((p*b)*c:Nat)+(es*c:Nat)+(ec*c:Nat) < (d:Int) := by exact_mod_cast herr
  have hdel := choose_deletion_loss n b k
  have hm := choose_monotone_top (k := k+1) (show n-m₀≤n by omega)
  have hmul := Nat.mul_le_mul_left p (Nat.le_trans hm hdel)
  rw [Nat.mul_add,← Nat.mul_assoc] at hmul
  have hmul' : ((p*choose (n-m₀) (k+1) : Nat):Int) ≤ ((p*d : Nat):Int) + (((p*b)*c : Nat):Int) := by
    simpa only [Nat.cast_add] using (show (↑(p*choose (n-m₀) (k+1)):Int) ≤ ↑(p*d+(p*b)*c) by exact_mod_cast hmul)
  rw [← hk] at hlower hupper
  change star+((p+1)*d:Nat) ≤ competitor+(es*c:Nat) at hlower
  rw [Nat.add_mul,Nat.one_mul,Nat.cast_add] at hlower
  change canonical ≤ star+(p*choose (n-m₀) (k+1):Nat)+(ec*c:Nat) at hupper
  omega

def GlobalMinWidth (n r ell : Nat) (δ : Nat → Nat) : Prop :=
  ValidWidth n r ell δ ∧
  ∀ l : Nat, 1 ≤ l → ∀ ε : Nat → Nat, ValidWidth n r l ε →
    windowEnergy n r ell (movingSum ell δ) ≤ windowEnergy n r l (movingSum l ε)

/-- Numeric conclusion. The two displayed cardinal estimates are the only
remaining geometric inputs beyond the width representation and exact energy. -/
theorem global_min_width_with_geometric_bounds {n r ell : Nat} {δ : Nat → Nat}
    (hr : 3 ≤ r) (hsize : 2*r^5 ≤ n) (hel : 1 ≤ ell) (hm : GlobalMinWidth n r ell δ)
    (shortLower : ∀ ε : Nat→Nat, ValidWidth n r ell ε → ell < r-1 →
      let b := 1+∑ i ∈ Finset.range (2*ell), ε i
      b ≤ r^2 → choose r 2 < staircasePairCount ell ε →
      (choose (n-1) (r-1) : Int)+((choose r 2+1)*choose (n-b) (r-2):Nat) ≤
        windowEnergy n r ell (movingSum ell ε)+(choose (b-1) 2*choose n (r-3):Nat))
    (canonicalUpper : windowEnergy n r (r-1) (movingSum (r-1) (consecutiveWidth n (r-1))) ≤
      (choose (n-1) (r-1) : Int) + (choose r 2*choose (n-(2*r-1)) (r-2):Nat) +
      (choose (2*r-2) 3*choose n (r-3):Nat)) :
    ell=r-1 ∧
    (∃ a < 2*ell+1, ∀ i < 2*ell+1, rotatedWidth ell a δ i = consecutiveWidth n ell i) ∧
    windowEnergy n r ell (movingSum ell δ) =
      B n r - B (n-r) r - ((r-1:Nat):Int)*B (n-r-1) (r-1) := by
  have hpow : r ≤ r^5 := Nat.le_self_pow (by decide : (5:Nat) ≠ 0) r
  have hcanN : 2*(r-1)+1 ≤ n := by omega
  have hcanV := consecutive_width_valid (n := n) (r := r) (ell := r-1) le_rfl hcanN
  have hg := hm.2 (r-1) (by omega) (consecutiveWidth n (r-1)) hcanV
  have hlN : 2*ell+1 ≤ n := by
    have hs : ∑ i ∈ Finset.range (2*ell+1), (1:Nat) ≤ ∑ i ∈ Finset.range (2*ell+1), δ i :=
      Finset.sum_le_sum (fun i hi => hm.1.2.1 i (Finset.mem_range.mp hi))
    simpa [hm.1.1] using hs
  have hlocal : MinWidth n r ell δ := ⟨hm.1, hm.2 ell hel⟩
  have hlarge : r-1 ≤ ell := by
    by_contra! hh
    obtain ⟨a,ha,hm',_,hb⟩ := min_short_region hr hel hh hlocal
    let ε := rotatedWidth ell a δ
    let b := 1+∑ i ∈ Finset.range (2*ell), ε i
    have hshort := shortLower ε hm'.1 hh hb (short_core_pair_count hr hh hm'.1)
    have hlt : windowEnergy n r (r-1) (movingSum (r-1) (consecutiveWidth n (r-1))) <
        windowEnergy n r ell (movingSum ell ε) :=
      compare_small_candidate_int (b := b) hr hsize hb hshort canonicalUpper
    rw [energy_rotation δ ha] at hlt
    omega
  have hbig := min_large_energy hr hlarge hlN hlocal
  rw [hbig,consecutive_window_energy (by omega) (by omega) hcanN] at hg
  have he : ell=r-1 := by
    by_contra! hh
    have hh' : r-1<ell := by omega
    have hlt := consecutive_cost_rank_order hr (le_refl (r-1)) hh' hlN
    omega
  refine ⟨he,min_large_consecutive hr hlarge hlocal,?_⟩
  rw [hbig,he]
  exact consecutive_cost_canonical hr (by omega)



/-- Public boundary between geometric counting and the optimizer. -/
theorem windowEnergy_eq_mathlib (n r ell : Nat) (s : Nat → Nat) :
    windowEnergy n r ell s =
      (n.choose r : Int) + ∑ i ∈ Finset.range (2*ell+1),
        ((((s i-1).choose r : Nat) : Int)-((n-s i-1).choose r : Nat)) := by
  unfold windowEnergy contribution B
  simp only [choose_eq_mathlib]

theorem consecutive_canonical_eq_mathlib {n r : Nat} (hr : 3 ≤ r) (hn : r+1 ≤ n) :
    consecutiveCost n r (r-1) =
      (n.choose r : Int)-((n-r).choose r : Nat)-((r-1:Nat):Int)*((n-r-1).choose (r-1) : Nat) := by
  rw [consecutive_cost_canonical hr hn]
  simp only [B, choose_eq_mathlib]

end GeometricMatchingOptimizer

