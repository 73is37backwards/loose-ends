module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic

@[expose] public section


open scoped BigOperators
open Finset

namespace CrootRestriction

def paritySign (j : ℕ) : ℤ := (-1)^j

def posWeight (m j : ℕ) : ℤ := max 0 ((2*m : ℤ) - 2*j)

lemma positive_second_difference (m j : ℕ) :
    posWeight (m+1) j - 2*posWeight (m+1) (j+1) +
      posWeight (m+1) (j+2) = if j=m then 2 else 0 := by
  unfold posWeight
  by_cases h : j = m
  · subst j
    rw [ite_eq_left rfl]
    push_cast
    omega
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have h1 : 0 ≤ (2 * (m+1:ℕ) : ℤ) - 2*j := by omega
      have h2 : 0 ≤ (2 * (m+1:ℕ) : ℤ) - 2*(j+1:ℕ) := by omega
      have h3 : 0 ≤ (2 * (m+1:ℕ) : ℤ) - 2*(j+2:ℕ) := by omega
      rw [max_eq_right h1,max_eq_right h2,max_eq_right h3]
      push_cast
      ring
    · have h1 : (2 * (m+1:ℕ) : ℤ) - 2*j ≤ 0 := by omega
      have h2 : (2 * (m+1:ℕ) : ℤ) - 2*(j+1:ℕ) ≤ 0 := by omega
      have h3 : (2 * (m+1:ℕ) : ℤ) - 2*(j+2:ℕ) ≤ 0 := by omega
      rw [max_eq_left h1,max_eq_left h2,max_eq_left h3]
      ring

lemma signed_second_difference (m j : ℕ) :
    paritySign j * posWeight (m+1) j +
    paritySign (j+1) * posWeight (m+1) (j+1) +
    paritySign (j+1) * posWeight (m+1) (j+1) +
    paritySign (j+2) * posWeight (m+1) (j+2) =
      if j=m then 2*paritySign m else 0 := by
  calc
    _ = paritySign j * (posWeight (m+1) j - 2*posWeight (m+1) (j+1) +
        posWeight (m+1) (j+2)) := by
      simp only [paritySign,pow_succ]
      ring
    _ = _ := by
      rw [positive_second_difference]
      split_ifs with h
      · subst j; ring
      · ring

theorem parity_majority_signed_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (a b : α) (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (m : ℕ) (hs : s.card = 2*m) :
    ∑ t ∈ (insert a (insert b s)).powerset,
      paritySign t.card * posWeight (m+1) t.card =
      2 * paritySign m * ((2*m).choose m : ℤ) := by
  have ha' : a ∉ insert b s := by simp [hab,ha]
  rw [sum_powerset_insert ha', sum_powerset_insert hb, sum_powerset_insert hb]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ t ∈ s.powerset, if t.card=m then 2*paritySign m else 0 := by
      apply sum_congr rfl
      intro t ht
      have hta : a ∉ t := fun h => ha ((mem_powerset.mp ht) h)
      have htb : b ∉ t := fun h => hb ((mem_powerset.mp ht) h)
      have hta' : a ∉ insert b t := by simp [hab,hta]
      simp only [card_insert_of_notMem hta,card_insert_of_notMem htb,
        card_insert_of_notMem hta']
      convert signed_second_difference m t.card using 1; ring
    _ = _ := by
      rw [← sum_filter]
      simp [sum_const, ← powersetCard_eq_filter, card_powersetCard, hs,
        mul_comm]

theorem central_choose_lower (m : ℕ) :
    2^(2*m) ≤ (2*m+1)*((2*m).choose m) := by
  calc
    2^(2*m) = ∑ j ∈ range (2*m+1), (2*m).choose j := (Nat.sum_range_choose _).symm
    _ ≤ ∑ _j ∈ range (2*m+1), (2*m).choose m := by
      apply sum_le_sum
      intro j _
      have h := Nat.choose_le_middle j (2*m)
      rw [show (2*m)/2=m by omega] at h
      exact h
    _ = _ := by simp


def weight {d : ℕ} (b : Fin d → Bool) : ℕ := (Finset.univ.filter fun i => b i = true).card
def parity {d : ℕ} (b : Fin d → Bool) : ℤ := (-1)^weight b
def majorityScore {d : ℕ} (b : Fin d → Bool) : ℤ := (d:ℤ)-2*(weight b:ℤ)

def bitEquiv (d : ℕ) : Fin (2^d) ≃ (Fin d → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finTwoEquiv)

def bitIndex {d : ℕ} (b : Fin d → Bool) : ℕ := ((bitEquiv d).symm b).val

theorem bitIndex_lt {d : ℕ} (b : Fin d → Bool) : bitIndex b < 2^d :=
  ((bitEquiv d).symm b).isLt

theorem bitIndex_eq_sum {d : ℕ} (b : Fin d → Bool) :
    bitIndex b = ∑ j : Fin d, if b j then 2^(j:ℕ) else 0 := by
  unfold bitIndex bitEquiv
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finFunctionFinEquiv_apply]
  apply sum_congr rfl
  intro j _
  simp [Equiv.piCongrRight, finTwoEquiv]
  cases b j <;> simp

theorem bitEquiv_apply_testBit {d : ℕ} (x : Fin (2^d)) (j : Fin d) :
    bitEquiv d x j = Nat.testBit x.val j.val := by
  simp [bitEquiv, Equiv.piCongrRight, finTwoEquiv, finFunctionFinEquiv,
    Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]


def boolSetEquiv (d : ℕ) : (Fin d → Bool) ≃ Finset (Fin d) where
  toFun b := univ.filter fun i => b i = true
  invFun s i := decide (i ∈ s)
  left_inv b := by
    funext i
    cases h : b i <;> simp [h]
  right_inv s := by ext i; simp

lemma weight_eq_card {d : ℕ} (b : Fin d → Bool) : weight b = (boolSetEquiv d b).card := rfl

theorem cube_signed_corr (m : ℕ) :
    ∑ b : Fin (2*(m+1)) → Bool, parity b * max 0 (majorityScore b) =
      2 * paritySign m * ((2*m).choose m : ℤ) := by
  let d := 2*(m+1)
  let a : Fin d := ⟨0, by dsimp [d]; omega⟩
  let b : Fin d := ⟨1, by dsimp [d]; omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; contradiction
  let s : Finset (Fin d) := (univ.erase a).erase b
  have ha : a ∉ s := by simp [s]
  have hb : b ∉ s := by simp [s]
  have hba : b ∈ (univ : Finset (Fin d)).erase a := by simp [Ne.symm hab]
  have hs : s.card = 2*m := by
    rw [show s = (univ.erase a).erase b by rfl, card_erase_of_mem hba,
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    dsimp [d]
    omega
  have hfull : insert a (insert b s) = (univ : Finset (Fin d)) := by
    rw [show s = (univ.erase a).erase b by rfl, insert_erase hba, insert_erase (mem_univ a)]
  calc
    _ = ∑ t : Finset (Fin d), paritySign t.card * posWeight (m+1) t.card := by
      apply Fintype.sum_equiv (boolSetEquiv d)
      intro v
      rfl
    _ = ∑ t ∈ (insert a (insert b s)).powerset, paritySign t.card * posWeight (m+1) t.card := by
      rw [hfull]
      congr
    _ = _ := parity_majority_signed_sum s a b ha hb hab m hs

theorem cube_signed_corr_odd (m : ℕ) (hm : Odd m) :
    ∑ b : Fin (2*m) → Bool, parity b * max 0 (majorityScore b) =
      2 * ((2*m-2).choose (m-1) : ℤ) := by
  have hmpos : 0 < m := hm.pos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  have he : Even k := by
    obtain ⟨q,hq⟩ := hm
    exact ⟨q, by omega⟩
  have hc := cube_signed_corr k
  have hp : paritySign k = 1 := by simp [paritySign, he.neg_one_pow]
  rw [hp, mul_one] at hc
  have h1 : 2*k.succ-2 = 2*k := by omega
  have h2 : k.succ-1 = k := by omega
  rw [h1,h2]
  exact hc


def flipEquiv (d : ℕ) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun b i := ! b i
  invFun b i := ! b i
  left_inv b := by funext i; simp
  right_inv b := by funext i; simp

lemma weight_flip {d : ℕ} (b : Fin d → Bool) :
    weight b + weight (flipEquiv d b) = d := by
  unfold weight
  simpa [flipEquiv] using (card_filter_add_card_filter_not
    (s := (univ : Finset (Fin d))) (fun i => b i = true))

lemma parity_flip_even (m : ℕ) (b : Fin (2*m) → Bool) :
    parity (flipEquiv (2*m) b) = parity b := by
  have he : weight (flipEquiv (2*m) b) % 2 = weight b % 2 := by
    have := weight_flip b
    omega
  unfold parity
  calc
    _ = (-1:ℤ)^(weight (flipEquiv (2*m) b) % 2) := neg_one_pow_eq_pow_mod_two _
    _ = (-1:ℤ)^(weight b % 2) := by rw [he]
    _ = _ := (neg_one_pow_eq_pow_mod_two _).symm

lemma score_flip {d : ℕ} (b : Fin d → Bool) :
    majorityScore (flipEquiv d b) = -majorityScore b := by
  unfold majorityScore
  have := weight_flip b
  omega

theorem cube_score_sum_zero (d : ℕ) :
    ∑ b : Fin d → Bool, majorityScore b = 0 := by
  have h := (flipEquiv d).sum_comp (majorityScore (d := d))
  simp_rw [score_flip, sum_neg_distrib] at h
  omega

theorem cube_parity_sum_zero (d : ℕ) (hd : 0 < d) :
    ∑ b : Fin d → Bool, parity b = 0 := by
  calc
    _ = ∑ t : Finset (Fin d), (-1:ℤ)^t.card := by
      apply Fintype.sum_equiv (boolSetEquiv d)
      intro v
      rfl
    _ = ∑ t ∈ (univ : Finset (Fin d)).powerset, (-1:ℤ)^t.card := by congr
    _ = 0 := sum_powerset_neg_one_pow_card_of_nonempty
      ⟨⟨0,hd⟩,mem_univ _⟩

def fIndicator {d : ℕ} (b : Fin d → Bool) : ℤ := if parity b = 1 then 1 else 0
def gIndicator {d : ℕ} (b : Fin d → Bool) : ℤ := if parity b = -1 then 1 else 0
def hIndicator {d : ℕ} (b : Fin d → Bool) : ℤ :=
  if parity b = 1 ∧ 0 < majorityScore b then 1 else 0

def hNegIndicator {d : ℕ} (b : Fin d → Bool) : ℤ :=
  if parity b = 1 ∧ majorityScore b < 0 then 1 else 0

lemma indicators_add {d : ℕ} (b : Fin d → Bool) :
    fIndicator b + gIndicator b = 1 := by
  by_cases h : Even (weight b) <;> simp [fIndicator,gIndicator,parity,neg_one_pow_eq_ite,h]

lemma indicators_sub {d : ℕ} (b : Fin d → Bool) :
    fIndicator b - gIndicator b = parity b := by
  by_cases h : Even (weight b) <;> simp [fIndicator,gIndicator,parity,neg_one_pow_eq_ite,h]

theorem cube_fg_mass (d : ℕ) (hd : 0 < d) :
    2 * (∑ b : Fin d → Bool, fIndicator b) = (2:ℤ)^d ∧
    2 * (∑ b : Fin d → Bool, gIndicator b) = (2:ℤ)^d := by
  have h1 : (∑ b : Fin d → Bool, fIndicator b) + (∑ b : Fin d → Bool, gIndicator b) = (2:ℤ)^d := by
    rw [← sum_add_distrib]
    simp_rw [indicators_add]
    simp
  have h2 : (∑ b : Fin d → Bool, fIndicator b) - (∑ b : Fin d → Bool, gIndicator b) = 0 := by
    rw [← sum_sub_distrib]
    simp_rw [indicators_sub]
    exact cube_parity_sum_zero d hd
  constructor <;> omega

lemma no_middle_f (m : ℕ) (hm : Odd m) (b : Fin (2*m) → Bool)
    (hf : parity b = 1) : majorityScore b ≠ 0 := by
  intro hz
  have hw : weight b = m := by unfold majorityScore at hz; omega
  unfold parity at hf
  rw [hw, hm.neg_one_pow] at hf
  norm_num at hf

lemma h_split (m : ℕ) (hm : Odd m) (b : Fin (2*m) → Bool) :
    hIndicator b + hNegIndicator b = fIndicator b := by
  by_cases hf : parity b=1
  · have hn := no_middle_f m hm b hf
    rcases lt_or_gt_of_ne hn with h | h <;> simp [hIndicator,hNegIndicator,fIndicator,hf,h,
      not_lt_of_gt h]
  · simp [hIndicator,hNegIndicator,fIndicator,hf]

lemma h_flip (m : ℕ) (b : Fin (2*m) → Bool) :
    hIndicator (flipEquiv (2*m) b) = hNegIndicator b := by
  simp [hIndicator,hNegIndicator,parity_flip_even,score_flip]

theorem cube_h_mass (m : ℕ) (hm : Odd m) :
    2 * (∑ b : Fin (2*m) → Bool, hIndicator b) =
      ∑ b : Fin (2*m) → Bool, fIndicator b := by
  have h := (flipEquiv (2*m)).sum_comp (hIndicator (d := 2*m))
  simp_rw [h_flip] at h
  have hs : (∑ b : Fin (2*m) → Bool, hIndicator b) +
      (∑ b : Fin (2*m) → Bool, hNegIndicator b) = ∑ b : Fin (2*m) → Bool, fIndicator b := by
    rw [← sum_add_distrib]
    simp_rw [h_split m hm]
  omega


theorem cube_competitor_gap (m : ℕ) (hm : Odd m)
    (h0 : (Fin (2*m) → Bool) → ℝ)
    (h0lo : ∀ b, 0 ≤ h0 b) (h0hi : ∀ b, h0 b ≤ (gIndicator b : ℝ)) :
    2 * ((2*m-2).choose (m-1) : ℝ) ≤
      ∑ b : Fin (2*m) → Bool, (majorityScore b : ℝ) * ((hIndicator b : ℝ)-h0 b) := by
  have hc := cube_signed_corr_odd m hm
  have hcr : (∑ b : Fin (2*m) → Bool, (parity b : ℝ) * max 0 (majorityScore b : ℝ)) =
      2 * ((2*m-2).choose (m-1) : ℝ) := by exact_mod_cast hc
  rw [← hcr]
  apply sum_le_sum
  intro b _
  by_cases hp : 0 < majorityScore b
  · have hpr : 0 ≤ (majorityScore b : ℝ) := by exact_mod_cast hp.le
    rw [max_eq_right hpr, mul_comm (parity b : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hpr
    have hh : hIndicator b = fIndicator b := by simp [hIndicator,fIndicator,hp]
    rw [hh, ← indicators_sub, Int.cast_sub]
    linarith [h0hi b]
  · have hpr : (majorityScore b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hp)
    rw [max_eq_left hpr, mul_zero, show hIndicator b = 0 by simp [hIndicator,hp], Int.cast_zero,
      zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos hpr (neg_nonpos.mpr (h0lo b))

theorem cube_competitor_gap_scaled (m : ℕ) (hm : Odd m)
    (h0 : (Fin (2*m) → Bool) → ℝ)
    (h0lo : ∀ b, 0 ≤ h0 b) (h0hi : ∀ b, h0 b ≤ (gIndicator b : ℝ)) :
    (2:ℝ)^(2*m) ≤ 2*(2*(m:ℝ)-1) *
      ∑ b : Fin (2*m) → Bool, (majorityScore b : ℝ) * ((hIndicator b : ℝ)-h0 b) := by
  have hmpos : 0 < m := hm.pos
  have hc := central_choose_lower (m-1)
  have he1 : 2*(m-1) = 2*m-2 := by omega
  have he2 : 2*(m-1)+1 = 2*m-1 := by omega
  rw [he2, he1] at hc
  have hcr :
      (2:ℝ)^(2*m-2) ≤ (2*(m:ℝ)-1)*((2*m-2).choose (m-1) : ℝ) := by
    have hcr' : (2:ℝ)^(2*m-2) ≤ ((2*m-1:ℕ):ℝ)*((2*m-2).choose (m-1) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)] at hcr'
    push_cast at hcr'
    exact hcr'
  have hgap := cube_competitor_gap m hm h0 h0lo h0hi
  have hnonneg : 0 ≤ 2*(m:ℝ)-1 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast (Nat.one_le_of_lt hmpos)
    linarith
  calc
    (2:ℝ)^(2*m) = 4*(2:ℝ)^(2*m-2) := by
      conv_lhs => rw [show 2*m = (2*m-2)+2 by omega, pow_add]
      ring
    _ ≤ 4*((2*(m:ℝ)-1)*((2*m-2).choose (m-1) : ℝ)) := by gcongr
    _ = (2*(2*(m:ℝ)-1))*(2*((2*m-2).choose (m-1) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)


theorem testBit_square_wave (x j : ℕ) :
    Nat.testBit x j = true ↔ 2^j ≤ x % (2*2^j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    ← Nat.mod_mul_left_div_self x (2^j) 2]
  have hpos : 0 < 2^j := Nat.two_pow_pos _
  have hlt : x % (2*2^j) < 2*2^j := Nat.mod_lt _ (by positivity)
  rw [Nat.div_eq_iff hpos]
  omega

end CrootRestriction






