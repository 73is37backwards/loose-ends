module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace ErdosStrausProducts
open Finset
open scoped BigOperators

/-- Compare finite sets by matching their common elements and bounding the
    products of the two differences by powers of a separating threshold. -/
theorem prod_le_of_card_ge_threshold (A S : Finset ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hcard : A.card ≤ S.card)
    (hA : ∀ a ∈ A \ S, a ≤ M) (hS : ∀ a ∈ S \ A, M ≤ a) :
    (∏ a ∈ A, a) ≤ ∏ a ∈ S, a := by
  have hcard' : (A \ S).card ≤ (S \ A).card := card_sdiff_le_card_sdiff_iff.2 hcard
  have hdiff : (∏ a ∈ A \ S, a) ≤ ∏ a ∈ S \ A, a := calc
    (∏ a ∈ A \ S, a) ≤ ∏ _a ∈ A \ S, M := prod_le_prod hA
    _ = M ^ (A \ S).card := prod_const M
    _ ≤ M ^ (S \ A).card := Nat.pow_le_pow_right (by omega) hcard'
    _ = ∏ _a ∈ S \ A, M := (prod_const M).symm
    _ ≤ ∏ a ∈ S \ A, a := prod_le_prod hS
  calc
    (∏ a ∈ A, a) = (∏ a ∈ A \ S, a) * (∏ a ∈ A ∩ S, a) := by
      rw [← prod_union (disjoint_sdiff_inter A S), sdiff_union_inter]
    _ ≤ (∏ a ∈ S \ A, a) * (∏ a ∈ A ∩ S, a) := Nat.mul_le_mul_right _ hdiff
    _ = ∏ a ∈ S, a := by
      rw [inter_comm A S, ← prod_union (disjoint_sdiff_inter S A), sdiff_union_inter]

/-- Among at least s distinct integers at least k, the consecutive initial
    interval gives a lower bound for their product. -/
theorem prod_interval_le_of_card_ge (k s : ℕ) (S : Finset ℕ) (hk : 1 ≤ k)
    (hc : s ≤ S.card) (hg : ∀ a ∈ S, k ≤ a) :
    (∏ a ∈ Ico k (k+s), a) ≤ ∏ a ∈ S, a := by
  apply prod_le_of_card_ge_threshold _ _ (k+s)
  · omega
  · simpa using hc
  · intro a ha
    exact (mem_Ico.mp (mem_sdiff.mp ha).1).2.le
  · intro a ha
    obtain ⟨haS,haI⟩ := mem_sdiff.mp ha
    have H := hg a haS
    simp only [mem_Ico] at haI
    omega

def exceptional (k : ℕ) : Prop := k = 20 ∨ k = 24 ∨ k = 110 ∨ k = 114 ∨ k = 115
instance (k : ℕ) : Decidable (exceptional k) := by unfold exceptional; infer_instance

def survivors (k : ℕ) : ℕ := k - ((range k).filter Nat.Prime).card

/-- A bounded trial-divisor test with a proof of equivalence to primality. -/
def fastPrime (k : ℕ) : Bool :=
  if k < 2048 then decide (2 ≤ k) &&
    (List.range 46).all (fun m => decide (m < 2 ∨ k ≤ m ∨ ¬ m ∣ k))
  else decide (Nat.Prime k)

theorem fastPrime_iff (k : ℕ) : fastPrime k = true ↔ Nat.Prime k := by
  by_cases hk : k < 2048
  · simp only [fastPrime, ite_eq_left hk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    rw [Nat.prime_def_le_sqrt]
    constructor
    · rintro ⟨hk2,H⟩
      refine ⟨hk2, ?_⟩
      intro m hm hms
      have hm2 := Nat.le_sqrt.mp hms
      have hm46 : m < 46 := by
        by_contra! h
        have : 46*46 ≤ m*m := Nat.mul_le_mul h h
        omega
      have hmk := lt_of_le_of_lt hms (Nat.sqrt_lt_self hk2)
      rcases H m (List.mem_range.mpr hm46) with h | h | h
      · omega
      · omega
      · exact h
    · rintro ⟨hk2,H⟩
      refine ⟨hk2, ?_⟩
      intro m _
      by_cases hm : m < 2
      · exact Or.inl hm
      by_cases hmk : k ≤ m
      · exact Or.inr (Or.inl hmk)
      exact Or.inr (Or.inr ((Nat.prime_def_lt'.mp (Nat.prime_def_le_sqrt.mpr ⟨hk2,H⟩)).2 m (by omega) (by omega)))
  · simp only [fastPrime, ite_eq_right hk, decide_eq_true_eq]

def primeCount (k : ℕ) : ℕ := ((range k).filter Nat.Prime).card

def upperIndex (k : ℕ) : ℕ := k + survivors k - 1

def nextCount (k pc : ℕ) : ℕ := pc + if fastPrime k then 1 else 0

def nextFactor (k pc : ℕ) : ℕ :=
  let t := k + (k-pc) - 1
  if fastPrime k then t+1 else (t+1)*(t+2)

/-- The factor 10^6 and cap 10^30 are exact integer constants, not floating
    approximations. The recursive certificate stores a rounded-down *lower*
    bound for 10^6 times the ratio of the two factorial products. -/
def ratioScale : ℕ := 1000000

def nextRatio (k pc r : ℕ) : ℕ := min (10^30) (r * nextFactor k pc / k^2)

def checkOrdinary : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | l+1, k, pc, r => decide (exceptional k ∨ ratioScale < r) &&
      checkOrdinary l (k+1) (nextCount k pc) (nextRatio k pc r)

theorem primeCount_succ (k : ℕ) : primeCount (k+1) = nextCount k (primeCount k) := by
  unfold primeCount nextCount
  rw [range_add_one]
  by_cases hp : Nat.Prime k
  · have hf : fastPrime k = true := (fastPrime_iff k).2 hp
    simp [filter_insert, hp, hf]
  · have hf : fastPrime k = false := Bool.eq_false_iff.mpr (mt (fastPrime_iff k).1 hp)
    simp [filter_insert, hp, hf]

theorem upperIndex_succ (k : ℕ) (hk : 1 ≤ k) :
    upperIndex (k+1) = upperIndex k + if fastPrime k then 1 else 2 := by
  have hc : primeCount k ≤ k := by unfold primeCount; simpa using card_le_card (filter_subset Nat.Prime (range k))
  unfold upperIndex survivors
  change (k+1)+(k+1-primeCount (k+1))-1 = k+(k-primeCount k)-1 + if fastPrime k then 1 else 2
  rw [primeCount_succ]
  unfold nextCount
  cases h : fastPrime k <;> simp <;> omega

theorem numerator_succ (k : ℕ) (hk : 1 ≤ k) :
    Nat.factorial (upperIndex (k+1)) = Nat.factorial (upperIndex k) * nextFactor k (primeCount k) := by
  rw [upperIndex_succ k hk]
  unfold nextFactor
  change Nat.factorial (upperIndex k + if fastPrime k then 1 else 2) =
    Nat.factorial (upperIndex k) * (if fastPrime k then upperIndex k+1 else (upperIndex k+1)*(upperIndex k+2))
  cases h : fastPrime k <;> simp [Nat.factorial_succ] <;> ring

theorem denominator_succ (k : ℕ) (hk : 1 ≤ k) :
    Nat.factorial ((k+1)-1)^2 = k^2 * Nat.factorial (k-1)^2 := by
  have h : k = (k-1)+1 := by omega
  calc
    Nat.factorial ((k+1)-1)^2 = Nat.factorial k ^ 2 := by simp
    _ = (k * Nat.factorial (k-1))^2 := by congr 1; nth_rw 1 [h]; rw [Nat.factorial_succ, ← h]
    _ = _ := by ring

def ratioInvariant (k r : ℕ) : Prop :=
  r * Nat.factorial (k-1)^2 ≤ ratioScale * Nat.factorial (upperIndex k)

theorem ratioInvariant_step (k r : ℕ) (hk : 1 ≤ k) (hinv : ratioInvariant k r) :
    ratioInvariant (k+1) (nextRatio k (primeCount k) r) := by
  unfold ratioInvariant at *
  rw [denominator_succ k hk, numerator_succ k hk]
  have hdiv : nextRatio k (primeCount k) r * k^2 ≤ r * nextFactor k (primeCount k) := by
    unfold nextRatio
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  calc
    nextRatio k (primeCount k) r * (k^2 * Nat.factorial (k-1)^2) =
      (nextRatio k (primeCount k) r * k^2) * Nat.factorial (k-1)^2 := by ring
    _ ≤ (r * nextFactor k (primeCount k)) * Nat.factorial (k-1)^2 := Nat.mul_le_mul_right _ hdiv
    _ = (r * Nat.factorial (k-1)^2) * nextFactor k (primeCount k) := by ring
    _ ≤ (ratioScale * Nat.factorial (upperIndex k)) * nextFactor k (primeCount k) := Nat.mul_le_mul_right _ hinv
    _ = _ := by ring

/-- Every checked nonexceptional index has a strictly positive factorial ratio
    margin. The recurrence invariant proves correctness of the evaluator. -/
theorem checkOrdinary_sound (l k pc r : ℕ) (hk : 1 ≤ k) (hpc : pc = primeCount k)
    (hinv : ratioInvariant k r) (hc : checkOrdinary l k pc r = true)
    (i : ℕ) (hki : k ≤ i) (hil : i < k+l) :
    exceptional i ∨ Nat.factorial (i-1)^2 < Nat.factorial (upperIndex i) := by
  induction l generalizing k pc r with
  | zero => omega
  | succ l ih =>
    subst pc
    simp only [checkOrdinary, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : i=k
    · subst i
      rcases hc.1 with hE | hr
      · exact Or.inl hE
      · right
        unfold ratioInvariant at hinv
        have hpos : 0 < Nat.factorial (k-1)^2 := pow_pos (Nat.factorial_pos _) _
        exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right hr hpos).trans_le hinv)
    · exact ih (k+1) _ _ (by omega) (primeCount_succ k).symm
        (ratioInvariant_step k r hk hinv) hc.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ordinary_certificate : checkOrdinary 2042 6 3 2800000 = true := by decide

theorem finite_ordinary_compare (k : ℕ) (hk : 6 ≤ k) (hk' : k < 2048) :
    exceptional k ∨ Nat.factorial (k-1)^2 < Nat.factorial (upperIndex k) := by
  have hstart : ratioInvariant 6 2800000 := by unfold ratioInvariant; decide
  have hcount : 3 = primeCount 6 := by decide
  exact checkOrdinary_sound 2042 6 3 2800000 (by decide) hcount hstart ordinary_certificate k hk hk'

/-- Finite initial interval of composites, sufficient for all five exceptional
    lengths since each surviving factor must divide (k-1)! and be at least k. -/
def compSet (k M : ℕ) : Finset ℕ := (Icc k M).filter (fun a => fastPrime a = false)

theorem not_prime_of_mem_product_dvd (k : ℕ) (S : Finset ℕ)
    (hg : ∀ a ∈ S, k ≤ a) (hd : (∏ a ∈ S, a) ∣ Nat.factorial (k-1))
    (a : ℕ) (ha : a ∈ S) (hk : 1 ≤ k) : ¬Nat.Prime a := by
  intro hp
  have haD : a ∣ Nat.factorial (k-1) := (dvd_prod_of_mem id ha).trans hd
  have := hp.dvd_factorial.mp haD
  have := hg a ha
  omega

theorem exceptional_composite_comparison (k M : ℕ) (hk : 1 ≤ k) (hM : 1 ≤ M) (S : Finset ℕ)
    (hc : survivors k ≤ S.card) (hg : ∀ a ∈ S, k ≤ a)
    (hsize : (compSet k M).card = survivors k)
    (hprod : Nat.factorial (k-1) < ∏ a ∈ compSet k M, a) :
    ¬ (∏ a ∈ S, a) ∣ Nat.factorial (k-1) := by
  intro hd
  have H := prod_le_of_card_ge_threshold (compSet k M) S M hM (by rw [hsize]; exact hc)
    (fun a ha => (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2) ?_
  · exact (not_lt_of_ge ((Nat.le_of_dvd (Nat.factorial_pos _) hd))) (hprod.trans_le H)
  · intro a ha
    obtain ⟨haS,haC⟩ := mem_sdiff.mp ha
    have hnp := not_prime_of_mem_product_dvd k S hg hd a haS hk
    have hf : fastPrime a = false := Bool.eq_false_iff.mpr (mt (fastPrime_iff a).1 hnp)
    by_contra! h
    apply haC
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hg a haS,h.le⟩,hf⟩

-- Small explicit integer certificates, checked using ordinary kernel reduction.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exception24_cert : (compSet 24 42).card = survivors 24 ∧
    Nat.factorial 23 < ∏ a ∈ compSet 24 42, a := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exception110_cert : (compSet 110 207).card = survivors 110 ∧
    Nat.factorial 109 < ∏ a ∈ compSet 110 207, a := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exception114_cert : (compSet 114 214).card = survivors 114 ∧
    Nat.factorial 113 < ∏ a ∈ compSet 114 214, a := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exception115_cert : (compSet 115 216).card = survivors 115 ∧
    Nat.factorial 114 < ∏ a ∈ compSet 115 216, a := by decide

private def base20 : Finset ℕ := compSet 20 33
private def full20 : Finset ℕ := compSet 20 35

private theorem base20_sub_full : base20 ⊆ full20 := by
  intro a ha
  obtain ⟨hm,hp⟩ := mem_filter.mp ha
  obtain ⟨ha20,ha33⟩ := mem_Icc.mp hm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha20,by omega⟩,hp⟩

private theorem full20_card : full20.card = 13 := by decide
private theorem mem33_full20 : 33 ∈ full20 := by decide
private theorem survivors20 : survivors 20 = 12 := by decide
private theorem ref20_prod : Nat.factorial 19 < ∏ a ∈ full20.erase 33, a := by decide
private theorem three20_subset : ({20,25,30} : Finset ℕ) ⊆ base20 := by decide
private theorem three20_not_dvd : ¬ (∏ a ∈ ({20,25,30} : Finset ℕ), a) ∣ Nat.factorial 19 := by decide

/-- The remaining exceptional case k=20 forces the initial eleven composites;
    their included factors 20,25,30 already have too large 5-adic valuation. -/
theorem exception20_excludes (S : Finset ℕ) (hc : survivors 20 ≤ S.card)
    (hg : ∀ a ∈ S, 20 ≤ a) : ¬ (∏ a ∈ S, a) ∣ Nat.factorial 19 := by
  intro hd
  have hbase : base20 ⊆ S := by
    intro x hx
    by_contra hxS
    let A := full20.erase 33
    let B := full20.erase x
    have hxF := base20_sub_full hx
    have hcardA : A.card = 12 := by dsimp [A]; rw [card_erase_of_mem mem33_full20, full20_card]
    have hcardB : B.card = 12 := by dsimp [B]; rw [card_erase_of_mem hxF, full20_card]
    have hAB : (∏ a ∈ A, a) ≤ ∏ a ∈ B, a := by
      apply prod_le_of_card_ge_threshold A B 33 (by decide) (by omega)
      · intro a ha
        obtain ⟨haA,haB⟩ := mem_sdiff.mp ha
        have haF := (mem_erase.mp haA).2
        have hax : a = x := by
          by_contra h
          exact haB (mem_erase.mpr ⟨h,haF⟩)
        rw [hax]
        exact (mem_Icc.mp (mem_filter.mp hx).1).2
      · intro a ha
        obtain ⟨haB,haA⟩ := mem_sdiff.mp ha
        have haF := (mem_erase.mp haB).2
        have hax : a = 33 := by
          by_contra h
          exact haA (mem_erase.mpr ⟨h,haF⟩)
        omega
    have hBS : (∏ a ∈ B, a) ≤ ∏ a ∈ S, a := by
      apply prod_le_of_card_ge_threshold B S 35 (by decide) (by rw [hcardB]; rwa [survivors20] at hc)
      · intro a ha
        exact (mem_Icc.mp (mem_filter.mp (mem_erase.mp (mem_sdiff.mp ha).1).2).1).2
      · intro a ha
        obtain ⟨haS,haB⟩ := mem_sdiff.mp ha
        have hnp : ¬Nat.Prime a := not_prime_of_mem_product_dvd 20 S hg hd a haS (by decide)
        have hf : fastPrime a = false := Bool.eq_false_iff.mpr (mt (fastPrime_iff a).1 hnp)
        by_contra! h
        have haF : a ∈ full20 := mem_filter.mpr ⟨mem_Icc.mpr ⟨hg a haS,h.le⟩,hf⟩
        exact haB (mem_erase.mpr ⟨fun hax => hxS (hax ▸ haS),haF⟩)
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd)) (ref20_prod.trans_le (hAB.trans hBS))
  exact three20_not_dvd ((prod_dvd_prod_of_subset _ _ id (three20_subset.trans hbase)).trans hd)

theorem interval_prod_times_factorial (k s : ℕ) (hk : 1 ≤ k) :
    (∏ a ∈ Ico k (k+s), a) * Nat.factorial (k-1) = Nat.factorial (k+s-1) := by
  have h1 := prod_Ico_id_eq_factorial (k-1)
  have he1 : k-1+1=k := by omega
  rw [he1] at h1
  have h2 := prod_Ico_id_eq_factorial (k+s-1)
  have he2 : k+s-1+1=k+s := by omega
  rw [he2] at h2
  calc
    (∏ a ∈ Ico k (k+s), a) * Nat.factorial (k-1) =
        Nat.factorial (k-1) * (∏ a ∈ Ico k (k+s), a) := mul_comm _ _
    _ = Nat.factorial (k+s-1) := by
      rw [← h1]
      exact (prod_Ico_consecutive (fun a : ℕ => a) hk (Nat.le_add_right k s)).trans h2


/-- Exact finite range used in the small-part theorem. All exceptional lengths
    are checked explicitly and the other lengths use the certified recurrence. -/
theorem finite_product_excludes (k : ℕ) (hk : 6 ≤ k) (hk' : k < 2048) (S : Finset ℕ)
    (hcard : k-((range k).filter Nat.Prime).card ≤ S.card)
    (hge : ∀ a ∈ S, k ≤ a) : ¬ (∏ a ∈ S, a) ∣ Nat.factorial (k-1) := by
  rcases finite_ordinary_compare k hk hk' with hE | hCmp
  · unfold exceptional at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact exception20_excludes S hcard hge
    · exact exceptional_composite_comparison 24 42 (by decide) (by decide) S hcard hge exception24_cert.1 exception24_cert.2
    · exact exceptional_composite_comparison 110 207 (by decide) (by decide) S hcard hge exception110_cert.1 exception110_cert.2
    · exact exceptional_composite_comparison 114 214 (by decide) (by decide) S hcard hge exception114_cert.1 exception114_cert.2
    · exact exceptional_composite_comparison 115 216 (by decide) (by decide) S hcard hge exception115_cert.1 exception115_cert.2
  · intro hd
    have H := prod_interval_le_of_card_ge k (survivors k) S (by omega) hcard hge
    have HL := H.trans (Nat.le_of_dvd (Nat.factorial_pos _) hd)
    have HM := Nat.mul_le_mul_right (Nat.factorial (k-1)) HL
    rw [interval_prod_times_factorial k (survivors k) (by omega)] at HM
    exact (not_le_of_gt hCmp) (by simpa [pow_two,upperIndex] using HM)

end ErdosStrausProducts
