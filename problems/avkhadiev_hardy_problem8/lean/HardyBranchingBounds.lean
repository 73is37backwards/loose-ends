module
public import problems.avkhadiev_hardy_problem8.lean.HardyBranchingCertificate

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace HardyBranchingBounds
set_option maxRecDepth 3000
set_option exponentiation.threshold 1024
open HardyBranchingCertificate HardyRetainedPrisms
noncomputable section

local instance : Finite I := normalIndices_finite
local instance : Fintype I := Fintype.ofFinite _
local instance : Finite Site :=
  retained_sites_finite inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero inwardNormal_zero
local instance : Fintype Site := Fintype.ofFinite _

theorem log_two_lt : Real.log 2<7/10 := by
  have h := Real.sum_le_exp_of_nonneg (x:=(7/10:ℝ)) (by norm_num) 4
  have hsum : (2:ℝ)<∑ i∈Finset.range 4, (7/10:ℝ)^i/(i.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ]
  rw [← Real.exp_lt_exp,Real.exp_log (by norm_num)]
  exact hsum.trans_le h

theorem log_two_ge : (1/2:ℝ)≤Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1:ℝ)) (by norm_num)
  norm_num at h
  exact (by norm_num : (1/2:ℝ)≤2/3).trans h

theorem log_five_four_ge : (1/5:ℝ)≤Real.log (5/4) := by
  have h := Real.le_log_one_add_of_nonneg (x := (1/4:ℝ)) (by norm_num)
  norm_num at h
  exact (by norm_num : (1/5:ℝ)≤2/9).trans h

theorem lambda_log : Real.log (1/lambda)=256*Real.log 2 := by
  unfold lambda
  rw [one_div,Real.log_inv,Real.log_zpow]
  norm_num

theorem cost_ge_log (j : Site) : Real.log (1/lambda)≤siteCost j := by
  unfold siteCost
  cases h : j.val.1 with
  | none => simp only [labelCost]; linarith [show 0≤(2:ℝ)^(-20:ℤ) by positivity]
  | some i =>
    by_cases hi : inwardNormal i 2≤4/5
    · simp only [labelCost,hi,ite_true]
      norm_num
      linarith [log_five_four_ge]
    · simp only [labelCost,hi,ite_false,sub_zero]
      linarith [log_five_four_ge,show 0≤(2:ℝ)^(-20:ℤ) by positivity]

theorem cost_bounds (j : Site) : 0≤siteCost j ∧ siteCost j≤180 := by
  have hl := log_two_lt
  have hl' := log_two_ge
  have hlog := Real.log_le_sub_one_of_pos (x := (5/4:ℝ)) (by norm_num)
  constructor
  · have h := cost_ge_log j
    rw [lambda_log] at h
    linarith
  · unfold siteCost
    cases h : j.val.1 with
    | none =>
      simp only [labelCost]
      rw [lambda_log]
      norm_num
      linarith
    | some i =>
      by_cases hi : inwardNormal i 2≤4/5
      · simp only [labelCost,hi,ite_true]
        rw [lambda_log]
        norm_num
        linarith
      · simp only [labelCost,hi,ite_false,sub_zero]
        rw [lambda_log]
        norm_num
        linarith

theorem retained_coord_bound (j : Site) (i : Fin 2) : |j.val.2 i|≤2^259 := by
  have h := retained_index_bound inwardNormal inwardNormal_unit inwardNormal_pos normalIndexZero inwardNormal_zero j.property i
  have hnum : 6/mesh≤(2:ℝ)^259 := by norm_num [mesh]
  have h' := h.trans hnum
  exact_mod_cast h'

/-- Conservative cardinality bound for all actual retained sites. -/
theorem site_card_bound : Fintype.card Site≤2^577 := by
  let S : Finset ℤ := Finset.Icc (-(2^259:ℤ)) (2^259:ℤ)
  let f : Site → Option I × (Fin 2 → ↥S) := fun j =>
    ⟨j.val.1,fun i => ⟨j.val.2 i,Finset.mem_Icc.mpr (abs_le.mp (retained_coord_bound j i))⟩⟩
  have hinj : Function.Injective f := by
    intro j k h
    apply Subtype.ext
    apply Prod.ext
    · change (f j).1=(f k).1
      exact congrArg Prod.fst h
    · funext i
      exact congrArg (fun z : Option I × (Fin 2 → ↥S) => (z.2 i).val) h
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_pi_const,Fintype.card_coe] at hc
  have hs : S.card=2^260+1 := by
    dsimp [S]
    rw [Int.card_Icc]
    norm_num
  rw [hs] at hc
  have hn := HardyTemplateStrips.normal_count_bound
  have hbound : (Fintype.card I+1)*(2^260+1)^2≤2^577 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn 1))
    norm_num
  exact hc.trans hbound

theorem actualZ_upper : actualZ≤(2:ℝ)^65 := by
  have hl : 0<lambda := by unfold lambda; positivity
  have hterm (j : Site) : lambda*Real.exp (-(siteCost j))≤lambda^2 := by
    have hc := cost_ge_log j
    have h := Real.exp_le_exp.mpr (neg_le_neg hc)
    have he : Real.exp (-Real.log (1/lambda))=lambda := by
      rw [Real.exp_neg,Real.exp_log (by positivity)]
      simp
    rw [he] at h
    simpa [pow_two] using mul_le_mul_of_nonneg_left h hl.le
  unfold actualZ
  calc
    _ ≤ ∑ _j : Site, lambda^2 := Finset.sum_le_sum (fun j _ => hterm j)
    _ = (Fintype.card Site:ℝ)*lambda^2 := by simp
    _ ≤ (2:ℝ)^577*lambda^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast site_card_bound) (by positivity)
    _ = _ := by norm_num [lambda]

theorem actualZ_log_upper : Real.log actualZ≤180 := by
  have hz : 0<actualZ := by linarith [literal_branching_gain,show 0<(2:ℝ)^(-13:ℤ) by positivity]
  have h := Real.log_le_log hz actualZ_upper
  rw [Real.log_pow] at h
  norm_num at h
  linarith [log_two_lt]

#print axioms log_two_lt
#print axioms cost_ge_log
#print axioms cost_bounds
#print axioms site_card_bound
#print axioms actualZ_upper
#print axioms actualZ_log_upper
end
end HardyBranchingBounds

end AvkhadievHardyProblem8
