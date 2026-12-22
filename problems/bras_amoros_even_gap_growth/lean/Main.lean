module

public import problems.bras_amoros_even_gap_growth.lean.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section


open Filter

namespace EvenGapGrowth

theorem all_gaps_bounded {G : Finset ℕ} (h : ValidGaps G) {t : ℕ} (ht : t∈G) :
    t+1≤2*G.card := by
  let H := G ∪ G.image (fun x => t-x)
  have hc : Finset.range (t+1) ⊆ H := by
    intro x hx
    have hxt := Finset.mem_range.mp hx
    have hs : x+(t-x)=t := by omega
    rcases h.2 x (t-x) (by rw [hs]; exact ht) with hh | hh
    · exact Finset.mem_union_left _ hh
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t-x,hh,by omega⟩)
  have hi : (G.image (fun x => t-x)).card ≤ G.card := Finset.card_image_le
  calc
    t+1 = (Finset.range (t+1)).card := by simp
    _ ≤ H.card := Finset.card_le_card hc
    _ ≤ G.card + (G.image (fun x => t-x)).card := Finset.card_union_le _ _
    _ ≤ 2*G.card := by omega

theorem population_iff {g : ℕ} {G : Finset ℕ} :
    G ∈ population g ↔ ValidGaps G ∧ G.card=3*g ∧
      (G.filter (fun x => x%2=0)).card=g := by
  classical
  simp only [population,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    intro t ht
    have hb := all_gaps_bounded h.1 ht
    rw [h.2.1] at hb
    rw [Finset.mem_range]
    omega

noncomputable def phi2 : ℝ := ((1+Real.sqrt 5)/2)^2

theorem lower_rate (g : ℕ) : (8/3:ℝ)^g/2 ≤ (lower g:ℝ) := by
  induction g using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n h0 h1 =>
    have hpow : 0 ≤ (8/3:ℝ)^n := by positivity
    rw [lower_step]
    push_cast
    rw [pow_succ,pow_succ]
    rw [pow_succ] at h1
    nlinarith

noncomputable def alpha : ℝ := 1+Real.sqrt 3

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity

theorem alpha_sq : alpha^2=2*alpha+2 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold alpha
  nlinarith

theorem lower_sharp_rate (g : ℕ) : alpha^g/2 ≤ (lower g:ℝ) := by
  induction g using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
    have hnn := Real.sqrt_nonneg (3:ℝ)
    have h : Real.sqrt 3 < 2 := by nlinarith
    norm_num [alpha]
    linarith
  | more n h0 h1 =>
    have hpow : 0 ≤ alpha^n := pow_nonneg alpha_pos.le _
    rw [lower_step]
    push_cast
    rw [show alpha^(n+2)=alpha^n*(2*alpha+2) by rw [pow_add,alpha_sq]]
    rw [pow_succ] at h1
    nlinarith

theorem count_sharp_rate (g : ℕ) : alpha^g/2 ≤ (count g:ℝ) := by
  exact (lower_sharp_rate g).trans (by exact_mod_cast lower_bound g)

theorem phi2_pos : 0 < phi2 := by
  unfold phi2
  positivity

theorem phi2_lt : phi2 < (8/3:ℝ) := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hnn := Real.sqrt_nonneg (5:ℝ)
  have h : Real.sqrt 5 < (7/3:ℝ) := by nlinarith
  unfold phi2
  nlinarith

theorem count_rate (g : ℕ) : (8/3:ℝ)^g/2 ≤ (count g:ℝ) := by
  exact (lower_rate g).trans (by exact_mod_cast lower_bound g)

theorem divergence : Tendsto (fun g : ℕ => (count g:ℝ)/phi2^g) atTop atTop := by
  have hbase : 1 < (8/3:ℝ)/phi2 := (lt_div_iff₀ phi2_pos).mpr (by simpa using phi2_lt)
  have hpow : Tendsto (fun g : ℕ => ((8/3:ℝ)/phi2)^g) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  refine tendsto_atTop_mono ?_ (Filter.Tendsto.atTop_div_const (by norm_num : (0:ℝ)<2) hpow)
  intro g
  have hp : 0 < phi2^g := pow_pos phi2_pos g
  rw [div_pow]
  apply (le_div_iff₀ hp).mpr
  have h := count_rate g
  calc
    ((8/3:ℝ)^g / phi2^g / 2)*phi2^g = (8/3:ℝ)^g/2 := by field_simp
    _ ≤ count g := h

#print axioms population_iff
#print axioms lower_bound
#print axioms lower_step
#print axioms count_sharp_rate
#print axioms count_rate
#print axioms divergence

end EvenGapGrowth
