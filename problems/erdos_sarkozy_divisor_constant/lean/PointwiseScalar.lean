module
public import problems.erdos_sarkozy_divisor_constant.lean.DilationCore
public import problems.erdos_sarkozy_divisor_constant.lean.LowerRecords
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

/-- The uniform analytic estimate required by the scalar optimization.
For each K>1 it is sufficient to control s uniformly near zero and n on a tail. -/
def PointwiseExpGate (δ:ℝ) : Prop :=
  ∀ K>1,∃ s0:ℝ,0<s0 ∧ ∃ n0:ℕ,∀ n≥n0,∀ A:Set ℕ,1<H A n→
    ∀ s:ℝ,0<s→s≤s0→
      log (H A n)-log 8+(log (H A n)-log 2-K/s)/s≤log (D A (dilate δ n):ℝ)

theorem pointwise_lower_from_gate {δ:ℝ} (hgate:PointwiseExpGate δ) : PointwiseLower δ (1/4) := by
  intro b hb
  let b' := max b (1/8)
  have hb' : b'<1/4 := max_lt hb (by norm_num)
  have hbpos : 0<b' := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (le_max_right _ _)
  have hK0 : 1<1/(4*b') := by
    apply (lt_div_iff₀ (show 0<4*b' by positivity)).mpr
    linarith
  obtain ⟨K,hK1,hKb⟩:=exists_between hK0
  have hKpos : 0<K := by linarith
  have hgap : 0<1/(4*K)-b' := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ (show 0<4*K by positivity)).mpr
    have H := (lt_div_iff₀ (show 0<4*b' by positivity)).mp hKb
    nlinarith
  obtain ⟨s0,hs0,n0,hg⟩:=hgate K hK1
  let T := max (max (2*K/s0) (log 8/(1/(4*K)-b'))) 1
  let R := max (exp T) (1+log (n0:ℝ))
  have hT : 1≤T := le_max_right _ _
  have hR : 1<R := lt_of_lt_of_le (by
    rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)) (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  intro n A hn hH
  have hn0 : n0≤n := by
    by_contra! h
    have hlog : log (n:ℝ)≤log (n0:ℝ) := log_le_log (by positivity) (by exact_mod_cast h.le)
    have hBound := H_log_bound A n
    have hR0 : 1+log (n0:ℝ)≤R := le_max_right _ _
    linarith
  have hH1 : 1<H A n := hR.trans hH
  let h:=log (H A n)
  have hh : T<h := by
    have H := log_lt_log (exp_pos T) (lt_of_le_of_lt (le_max_left _ _) hH)
    rwa [log_exp] at H
  have hhp : 0<h := by linarith
  let s:=2*K/h
  have hs : 0<s := by dsimp [s]; positivity
  have hs' : s≤s0 := by
    dsimp [s]
    apply (div_le_iff₀ hhp).mpr
    have hT1 : 2*K/s0≤T := (le_max_left _ _).trans (le_max_left _ _)
    have H := (div_le_iff₀ hs0).mp (hT1.trans hh.le)
    nlinarith
  have hLower:=hg n hn0 A hH1 s hs hs'
  change h-log 8+(h-log 2-K/s)/s≤_ at hLower
  have hEq : h-log 8+(h-log 2-K/s)/s = h^2/(4*K)+h*(1-log 2/(2*K))-log 8 := by
    dsimp [s]
    field_simp
    ring
  rw [hEq] at hLower
  have hlog2 : log (2:ℝ)≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlin : 0≤h*(1-log 2/(2*K)) := by
    apply mul_nonneg hhp.le
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (show 0<2*K by positivity)).mpr
    linarith
  have hTL : log 8/(1/(4*K)-b')≤T := (le_max_right _ _).trans (le_max_left _ _)
  have hL : log 8≤(1/(4*K)-b')*h := by
    have H := (div_le_iff₀ hgap).mp (hTL.trans hh.le)
    nlinarith
  have hquad : log 8≤(1/(4*K)-b')*h^2 := by
    have h1 : 1≤h := hT.trans hh.le
    have H := mul_le_mul_of_nonneg_left h1 (mul_nonneg hgap.le hhp.le)
    nlinarith
  have hcoef : b*h^2≤b'*h^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  calc
    b*(log (H A n))^2 = b*h^2 := rfl
    _≤b'*h^2 := hcoef
    _≤log (D A (dilate δ n):ℝ) := by
      have H : b'*h^2+log 8≤h^2/(4*K) := by
        calc
          _≤b'*h^2+(1/(4*K)-b')*h^2:=by linarith only [hquad]
          _=h^2/(4*K):=by ring
      linarith

#print axioms pointwise_lower_from_gate
end ErdosSarkozySharp
