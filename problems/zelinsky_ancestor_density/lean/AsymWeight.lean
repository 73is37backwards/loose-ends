module

public import problems.zelinsky_ancestor_density.lean.Weighted
public import problems.zelinsky_ancestor_density.lean.Tail

@[expose] public section

open Nat Real Finset
namespace ZelinskyAncestor
theorem weighted_total (t a b N : ℕ) (l K : ℝ) (ht : 2≤t)
    (ha : t^16≤a) (hab : b-a≤t^12) (hl : (t:ℝ)^16≤l) (hK : l≤K*(t:ℝ)^16)
    (hKpos : 0 < K)
    (hwindow : ∀ e:ℕ, ¬e+1∈Icc a b → (t:ℝ)^12/4≤|(e:ℝ)-l|)
    (d s : ℕ→ℕ) (hdec : ∀ e, 0 < d e ∧ e+1=d e*(s e)^2) :
    ∑ e∈range N, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤
      (3+36*(64*K)^3)/(t:ℝ)^18 := by
  let C := (range N).filter (fun e => e+1∈Icc a b)
  let F := (range N).filter (fun e => ¬e+1∈Icc a b)
  let H := (t:ℝ)^12/4
  have htR : (2:ℝ)≤t := by exact_mod_cast ht
  have hlpos : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hH : 0 < H := by dsimp [H]; positivity
  have hsmall : H≤l/2 := by
    have hh := pow_le_pow_right₀ (show (1:ℝ)≤t by linarith) (show 12≤16 by decide)
    dsimp [H]
    linarith
  have hT := wpm_two_tails hlpos hH hsmall N F (filter_subset _ _) (fun e he=>hwindow e (mem_filter.mp he).2)
  have hc := weighted_center t a b N l ht ha hab hl d s hdec
  change (∑ e∈C, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ)) ≤ _ at hc
  have hF : ∑ e∈F, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤ 6*Real.exp (-(H^2/(4*l))) := by
    apply (sum_le_sum (fun e he => ?_)).trans hT
    have hd : (1:ℝ)≤d e := by exact_mod_cast (hdec e).1
    have he1 : (1:ℝ)≤((e+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos e)
    rw [div_div]
    exact (div_le_div_of_nonneg_left (wpm_nonneg hlpos.le e) (by norm_num : (0:ℝ) < 1)
      (by nlinarith : (1:ℝ)≤((e+1:ℕ):ℝ)*(d e:ℝ))).trans_eq (div_one _)
  let z := (t:ℝ)^8/(64*K)
  have hz : 0 < z := by dsimp [z]; positivity
  have hzle : z≤H^2/(4*l) := by
    dsimp [z,H]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (t:ℝ)^8*(4*(K*(t:ℝ)^16)) := by gcongr
      _ = _ := by ring
  have he : Real.exp (- (H^2/(4*l))) ≤ 6/z^3 := by
    apply (Real.exp_le_exp.mpr (neg_le_neg hzle)).trans
    rw [Real.exp_neg]
    have h := Real.pow_div_factorial_le_exp z hz.le 3
    norm_num at h
    have hh := one_div_le_one_div_of_le (show 0<z^3/6 by positivity) h
    rw [one_div,one_div,inv_div] at hh
    exact hh
  have hF' := hF.trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤6))
  have hzid : 6*(6/z^3)=36*(64*K)^3/(t:ℝ)^24 := by
    dsimp [z]
    field_simp
    ring
  rw [hzid] at hF'
  have hF'' : ∑ e∈F, wpm l e / ((e+1:ℕ):ℝ) / (d e:ℝ) ≤ 36*(64*K)^3/(t:ℝ)^18 := by
    apply hF'.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide : 18≤24))
  rw [←sum_filter_add_sum_filter_not (range N) (fun e=>e+1∈Icc a b) _]
  change (∑ e∈C, _) + (∑ e∈F, _) ≤ _
  exact (add_le_add hc hF'').trans_eq (by ring)
#print axioms weighted_total
end ZelinskyAncestor
