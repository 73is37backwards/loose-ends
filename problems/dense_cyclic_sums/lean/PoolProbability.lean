module
public import problems.dense_cyclic_sums.lean.PoolCounting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace DenseCyclicSums

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The actual mass of a subset under independent Bernoulli bits. -/
noncomputable def bernoulliWeight (p : ℝ) (P : Finset I) : ℝ :=
  p ^ P.card * (1-p) ^ (Fintype.card I - P.card)

noncomputable def bernoulliExpect (p : ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑ P : Finset I, bernoulliWeight p P * f P

noncomputable def bernoulliProb (p : ℝ) (E : Finset I → Prop) : ℝ := by
  classical
  exact ∑ P : Finset I, if E P then bernoulliWeight p P else 0

/-- Ordinary finite Bernoulli identities and McDiarmid's bounded differences inequality.
The latter is stated for arbitrary real functions on the entire product space.
No candidate counts or problem-specific events are assumed. -/
structure BernoulliInputs (I : Type*) [Fintype I] [DecidableEq I] (p : ℝ) : Prop where
  total : ∑ P : Finset I, bernoulliWeight p P = 1
  one : ∀ i : I, bernoulliProb p (fun P => i ∈ P) = p
  three : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
    bernoulliProb p (fun P => a ∈ P ∧ b ∈ P ∧ c ∉ P) = p^2*(1-p)
  lowerTail : ∀ (f : Finset I → ℝ) (C t : ℝ), 0 < C → 0 < t →
    (∀ P Q d, OneCoordinate P Q d → |f P - f Q| ≤ C) →
    bernoulliProb p (fun P => f P ≤ bernoulliExpect p f - t) ≤
      Real.exp (-(2*t^2)/((Fintype.card I : ℝ)*C^2))

omit [DecidableEq I] in
private theorem bernoulliWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset I) :
    0 ≤ bernoulliWeight p P := by
  unfold bernoulliWeight
  positivity

omit [DecidableEq I] in
theorem bernoulliProb_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {E F : Finset I → Prop} (h : ∀ P, E P → F P) :
    bernoulliProb p E ≤ bernoulliProb p F := by
  classical
  unfold bernoulliProb
  apply Finset.sum_le_sum
  intro P _
  by_cases he : E P
  · simp [he, h P he]
  · simp only [he, ite_false]
    split_ifs with hf
    · exact bernoulliWeight_nonneg hp hp1 P
    · rfl

omit [DecidableEq I] in
theorem bernoulliProb_or_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E F : Finset I → Prop) :
    bernoulliProb p (fun P => E P ∨ F P) ≤ bernoulliProb p E + bernoulliProb p F := by
  classical
  unfold bernoulliProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro P _
  have hw := bernoulliWeight_nonneg hp hp1 P
  by_cases he : E P <;> by_cases hf : F P <;> simp [he, hf, hw]

omit [DecidableEq I] in
theorem bernoulliProb_exists_le {J : Type*} [Fintype J] {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : J → Finset I → Prop) :
    bernoulliProb p (fun P => ∃ j, E j P) ≤ ∑ j : J, bernoulliProb p (E j) := by
  classical
  unfold bernoulliProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro P _
  have hw := bernoulliWeight_nonneg hp hp1 P
  by_cases h : ∃ j, E j P
  · obtain ⟨j,hj⟩ := h
    rw [ite_eq_left ⟨j,hj⟩]
    calc
      bernoulliWeight p P = (if E j P then bernoulliWeight p P else 0) := by rw [ite_eq_left hj]
      _ ≤ ∑ j : J, if E j P then bernoulliWeight p P else 0 :=
        Finset.single_le_sum (f := fun i : J => if E i P then bernoulliWeight p P else 0)
          (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ j)
  · rw [ite_eq_right h]
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> positivity

/-- Expectation of the number of selected coordinates uses only one-bit marginals. -/
theorem bernoulliExpect_card {p : ℝ} (B : BernoulliInputs I p) :
    bernoulliExpect p (fun P : Finset I => P.card) = p * (Fintype.card I : ℝ) := by
  classical
  have hcard (P : Finset I) : (P.card : ℝ) = ∑ i : I, if i ∈ P then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  unfold bernoulliExpect
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_ite, mul_one, mul_zero]
  have hh (i : I) : (∑ P : Finset I, if i ∈ P then bernoulliWeight p P else 0) = p := by
    calc
      _ = bernoulliProb p (fun P => i ∈ P) := by
        unfold bernoulliProb
        apply Finset.sum_congr rfl
        intro P _
        by_cases h : i ∈ P <;> simp [h]
      _ = p := B.one i
  simp_rw [hh]
  simp [mul_comm]

/-- Markov's inequality at twice the expected pool size, proved directly by summation. -/
theorem bernoulliProb_large {p : ℝ} (B : BernoulliInputs I p) (hp : 0 < p) (hp1 : p ≤ 1)
    (hn : 0 < Fintype.card I) :
    bernoulliProb p (fun P : Finset I => 2*p*(Fintype.card I : ℝ) < P.card) ≤ 1/2 := by
  classical
  let c : ℝ := 2*p*(Fintype.card I : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hm : c * bernoulliProb p (fun P : Finset I => c < P.card) ≤
      bernoulliExpect p (fun P : Finset I => P.card) := by
    unfold bernoulliProb bernoulliExpect
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P _
    have hw := bernoulliWeight_nonneg hp.le hp1 P
    split_ifs with h
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left h.le hw
    · simp [mul_nonneg hw (Nat.cast_nonneg P.card)]
  rw [bernoulliExpect_card B] at hm
  have hm' : bernoulliProb p (fun P : Finset I => c < P.card) ≤ (p * (Fintype.card I : ℝ))/c :=
    (le_div_iff₀ hc).2 (by simpa [mul_comm] using hm)
  have hdiv : (p * (Fintype.card I : ℝ))/c = 1/2 := by
    unfold c
    field_simp [ne_of_gt hp, ne_of_gt (show (0:ℝ)<(Fintype.card I : ℝ) by exact_mod_cast hn)]
  rw [hdiv] at hm'
  exact hm'

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- Independence of exactly three distinct symbols gives the expectation of the reserve count. -/
theorem bernoulliExpect_poolGood {p : ℝ} (B : BernoulliInputs G p)
    (S Y : Finset G) (x y : G) :
    bernoulliExpect p (fun P => ((poolGood P S Y x y).card : ℝ)) =
      ((poolValid S Y x y).card : ℝ) * (p^2*(1-p)) := by
  classical
  have hcard (P : Finset G) : ((poolGood P S Y x y).card : ℝ) =
      ∑ ab ∈ poolValid S Y x y,
        if ab.1 + y ∈ P ∧ x + ab.2 ∈ P ∧ ab.1 + ab.2 ∉ P then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [poolGood]
  unfold bernoulliExpect
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_ite, mul_one, mul_zero]
  have hh (ab : G × G) (hab : ab ∈ poolValid S Y x y) :
      (∑ P : Finset G, if ab.1+y∈P ∧ x+ab.2∈P ∧ ab.1+ab.2∉P then bernoulliWeight p P else 0) = p^2*(1-p) := by
    obtain ⟨_,_,ha,hb,hc⟩ := mem_poolValid.mp hab
    have h₁ : ab.1 + y ≠ ab.1 + ab.2 := fun he => hb (add_left_cancel he).symm
    have h₂ : x + ab.2 ≠ ab.1 + ab.2 := fun he => ha (add_right_cancel he).symm
    calc
      _ = bernoulliProb p (fun P => ab.1+y∈P ∧ x+ab.2∈P ∧ ab.1+ab.2∉P) := by
        unfold bernoulliProb
        apply Finset.sum_congr rfl
        intro P _
        by_cases h : ab.1+y∈P ∧ x+ab.2∈P ∧ ab.1+ab.2∉P <;> simp [h]
      _ = _ := B.three (ab.1+y) (x+ab.2) (ab.1+ab.2) hc h₁ h₂
  rw [Finset.sum_congr rfl hh]
  simp

/-- Dense host sets give the promised lower bound on the expected count. -/
theorem poolGood_expect_lower {p : ℝ} (B : BernoulliInputs G p) (hp : 0 < p) (hp4 : p ≤ 1/4)
    (S Y : Finset G) (x y : G) (hS : (Fintype.card G : ℝ)/2 ≤ S.card)
    (hY : (Fintype.card G : ℝ)/2 ≤ Y.card) (hn : 48 ≤ Fintype.card G) :
    p^2*(Fintype.card G : ℝ)^2/8 ≤ bernoulliExpect p (fun P => ((poolGood P S Y x y).card : ℝ)) := by
  rw [bernoulliExpect_poolGood B]
  have hN : (48:ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hn
  have hprod : (Fintype.card G : ℝ)^2/4 ≤ (S.card : ℝ)*(Y.card : ℝ) := by
    nlinarith [mul_le_mul hS hY (by positivity : 0 ≤ (Fintype.card G : ℝ)/2)
      (by positivity : 0 ≤ (S.card : ℝ))]
  have hcount : (S.card : ℝ) * (Y.card : ℝ) ≤ ((poolValid S Y x y).card : ℝ) + 3*(Fintype.card G : ℝ) := by
    exact_mod_cast poolValid_card S Y x y
  have hvalid : 3*(Fintype.card G : ℝ)^2/16 ≤ ((poolValid S Y x y).card : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show (0:ℝ) ≤ Fintype.card G by positivity)]
  have hpcoef : 3*p^2/4 ≤ p^2*(1-p) := by
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp4)]
  have hm := mul_le_mul hvalid hpcoef (by positivity : 0 ≤ 3*p^2/4)
    (by positivity : 0 ≤ ((poolValid S Y x y).card : ℝ))
  nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg (Fintype.card G : ℝ))]

/-- Actual lower-tail estimate, obtained by the generic bounded-differences theorem. -/
theorem poolGood_bad_prob {p : ℝ} (B : BernoulliInputs G p) (hp : 0 < p) (hp4 : p ≤ 1/4)
    (S Y : Finset G) (x y : G) (hS : (Fintype.card G : ℝ)/2 ≤ S.card)
    (hY : (Fintype.card G : ℝ)/2 ≤ Y.card) (hn : 48 ≤ Fintype.card G) :
    bernoulliProb p (fun P => ((poolGood P S Y x y).card : ℝ) < p^2*(Fintype.card G : ℝ)^2/16) ≤
      Real.exp (-(p^4*(Fintype.card G : ℝ)/1152)) := by
  let n : ℝ := Fintype.card G
  let f : Finset G → ℝ := fun P => ((poolGood P S Y x y).card : ℝ)
  let t : ℝ := p^2*n^2/16
  have hn' : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card G by omega)
  have ht : 0 < t := by unfold t; positivity
  have hμ : 2*t ≤ bernoulliExpect p f := by
    have H := poolGood_expect_lower B hp hp4 S Y x y hS hY hn
    unfold t n f
    linarith
  have hsub : ∀ P, f P < t → f P ≤ bernoulliExpect p f - t := by
    intro P hP
    linarith
  have hdiff : ∀ P Q d, OneCoordinate P Q d → |f P - f Q| ≤ 3*n := by
    intro P Q d h
    exact poolGood_boundedDiff h
  have htail := B.lowerTail f (3*n) t (by positivity) ht hdiff
  have hcoef : -(2*t^2)/((Fintype.card G : ℝ)*(3*n)^2) = -(p^4*n/1152) := by
    change -(2*t^2)/(n*(3*n)^2) = _
    unfold t
    field_simp [ne_of_gt hn']; ring
  rw [hcoef] at htail
  exact le_trans (bernoulliProb_mono hp.le (by linarith) hsub) htail

/-- An explicit finite threshold gives enough room for a union bound. -/
theorem pool_threshold (p : ℝ) (hp : 0 < p) :
    ∃ N : ℕ, 48 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n:ℝ)^2 * Real.exp (-(p^4*(n:ℝ)/1152)) < 1/2 := by
  let c : ℝ := p^4/1152
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (48:ℝ) (12/c^3))
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast (show (48:ℝ) ≤ (N:ℝ) from (le_max_left _ _).trans hN.le)
  intro n hn
  have hnr : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith [le_max_left (48:ℝ) (12/c^3)]
  have hgt : 12/c^3 < (n:ℝ) := lt_of_lt_of_le ((le_max_right _ _).trans_lt hN) hnr
  have hx : 0 ≤ c*(n:ℝ) := mul_nonneg hc.le hnpos.le
  have hpow : (c*(n:ℝ))^3/6 ≤ Real.exp (c*(n:ℝ)) := by
    have hs := Real.sum_le_exp_of_nonneg hx 4
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hs
    norm_num at hs
    nlinarith [sq_nonneg (c*(n:ℝ)), pow_nonneg hx 1]
  have hbig : 12 < c^3*(n:ℝ) := by
    have hh := (div_lt_iff₀ (pow_pos hc 3)).1 hgt
    simpa [mul_comm] using hh
  have hExp : 2*(n:ℝ)^2 < Real.exp (c*(n:ℝ)) := by
    apply lt_of_lt_of_le _ hpow
    have hh := mul_lt_mul_of_pos_right hbig (sq_pos_of_pos hnpos)
    nlinarith only [hh]
  have heq : p^4*(n:ℝ)/1152 = c*(n:ℝ) := by unfold c; ring
  rw [heq, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).2 (by linarith)

/-- Existence of a reserve pool, simultaneously good for every external pair. -/
theorem exists_pool {p : ℝ} (B : BernoulliInputs G p) (hp : 0 < p) (hp4 : p ≤ 1/4)
    (S Y : Finset G) (hS : (Fintype.card G : ℝ)/2 ≤ S.card)
    (hY : (Fintype.card G : ℝ)/2 ≤ Y.card) (hn : 48 ≤ Fintype.card G)
    (htail : (Fintype.card G : ℝ)^2 * Real.exp (-(p^4*(Fintype.card G : ℝ)/1152)) < 1/2) :
    ∃ P : Finset G, PoolWitness p P S Y := by
  classical
  let big : Finset G → Prop := fun P => 2*p*(Fintype.card G : ℝ) < P.card
  let bad : G × G → Finset G → Prop := fun xy P =>
    ((poolGood P S Y xy.1 xy.2).card : ℝ) < p^2*(Fintype.card G : ℝ)^2/16
  have hp1 : p ≤ 1 := by linarith
  have hbig : bernoulliProb p big ≤ 1/2 := bernoulliProb_large B hp hp1 (by omega)
  have hbad : bernoulliProb p (fun P => ∃ xy, bad xy P) ≤
      (Fintype.card G : ℝ)^2 * Real.exp (-(p^4*(Fintype.card G : ℝ)/1152)) := by
    apply le_trans (bernoulliProb_exists_le hp.le hp1 bad)
    calc
      (∑ xy : G×G, bernoulliProb p (bad xy)) ≤
          ∑ _ : G×G, Real.exp (-(p^4*(Fintype.card G : ℝ)/1152)) := by
        apply Finset.sum_le_sum
        intro xy _
        exact poolGood_bad_prob B hp hp4 S Y xy.1 xy.2 hS hY hn
      _ = _ := by simp [Fintype.card_prod, pow_two]
  have hu := bernoulliProb_or_le hp.le hp1 big (fun P => ∃ xy, bad xy P)
  have hfail : bernoulliProb p (fun P => big P ∨ ∃ xy, bad xy P) < 1 := by linarith
  by_contra hnone
  have hall (P : Finset G) : big P ∨ ∃ xy, bad xy P := by
    by_contra h
    push Not at h
    exact hnone ⟨P, ⟨le_of_not_gt h.1, fun x y => le_of_not_gt (h.2 (x,y))⟩⟩
  apply (not_lt_of_ge (show 1 ≤ bernoulliProb p (fun P => big P ∨ ∃ xy, bad xy P) from ?_)) hfail
  unfold bernoulliProb
  simp_rw [ite_eq_left (hall _)]
  rw [B.total]

end DenseCyclicSums
