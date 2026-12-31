module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Tactic
public import problems.erdos_0983.lean.Core
public import problems.erdos_0983.lean.Rate
public import problems.erdos_0983.lean.Parameters
@[expose] public section

open Filter Real
open scoped Topology
namespace Erdos983Intermediate.Param
noncomputable def tail (b : ℝ) (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun j => ⌊b*L n⌋₊ < j.primeFactors.card)).card
/-- Erdős–Nicolas (1981), Proposition 3 (p. 19). For fixed b>1, the
rate is I(b)=b log b-b+1; the bounded positive prefactor and sqrt(loglog n)
are absorbed by exp(±e loglog n). For 0<b<1 the lower-tail density tends to zero. -/
def PublishedLD : Prop :=
  (∀ b:ℝ, 1<b → ∀ e:ℝ, 0<e → ∀ᶠ n:ℕ in atTop,
    (n:ℝ)*exp (-(rate b+e)*L n) ≤ tail b n ∧
    (tail b n:ℝ) ≤ n*exp (-(rate b-e)*L n)) ∧
  (∀ b:ℝ, 0<b → b<1 → Tendsto (fun n:ℕ => (tail b n:ℝ)/n) atTop (𝓝 1))
end Erdos983Intermediate.Param

open Filter Real
open scoped Topology
namespace Erdos983Intermediate
open Param

def excess (n k : ℕ) : ℕ := k - n.primeCounting

noncomputable def exponent (n k : ℕ) : ℝ := Real.log ((n:ℝ)/(excess n k:ℝ)) / L n

theorem excess_pos {n k : ℕ} (h : n.primeCounting < k) : 0 < excess n k := by
  unfold excess
  omega

theorem excess_exp_eq {n k : ℕ} (hn : 0 < n) (ht : 0 < excess n k) (hL : 0 < L n) :
    (excess n k:ℝ) = n*exp (-(exponent n k)*L n) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have htR : (0:ℝ) < excess n k := by exact_mod_cast ht
  have hdiv : 0 < (n:ℝ)/(excess n k:ℝ) := div_pos hnR htR
  unfold exponent
  rw [neg_mul, div_mul_cancel₀ _ hL.ne', Real.exp_neg, Real.exp_log hdiv]
  field_simp

theorem high_tail_small {F : Filter ℕ} {N k : ℕ → ℕ} {α β : ℝ}
    (ld : PublishedLD) (hN : Tendsto N F atTop)
    (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (ha : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 α))
    (hβ : 1 < β) (hr : α < rate β) :
    Tendsto (fun i => (tail β (N i):ℝ)/(excess (N i) (k i):ℝ)) F (𝓝 0) := by
  let δ := (rate β-α)/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hL := L_tendsto.comp hN
  have hdecay : Tendsto (fun i => exp (-δ*L (N i))) F (𝓝 0) :=
    tendsto_exp_atBot.comp ((hL.const_mul_atTop_of_neg (neg_neg_of_pos hδ)))
  apply squeeze_zero' (Eventually.of_forall (fun i => by positivity)) ?_ hdecay
  filter_upwards [hN.eventually_gt_atTop 0,hk,hL.eventually_gt_atTop 0,
    ha.eventually (gt_mem_nhds (show α < α+δ by linarith)),
    hN.eventually (ld.1 β hβ δ hδ)] with i hiN hik hiL hia hil
  have ht := excess_pos hik
  have htR : (0:ℝ) < excess (N i) (k i) := by exact_mod_cast ht
  rw [div_le_iff₀ htR]
  have H := excess_exp_eq hiN ht hiL
  rw [H]
  calc
    (tail β (N i):ℝ) ≤ N i * exp (-(rate β-δ)*L (N i)) := hil.2
    _ ≤ exp (-δ*L (N i))*(N i * exp (-(exponent (N i) (k i))*L (N i))) := by
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.mpr
      have hc : -(rate β-δ) ≤ -δ-exponent (N i) (k i) := by
        dsimp [δ] at hia ⊢
        linarith
      change 0 < L (N i) at hiL
      nlinarith [mul_le_mul_of_nonneg_right hc hiL.le]

theorem enough_high_tail {F : Filter ℕ} {N k : ℕ → ℕ} {α β : ℝ}
    (ld : PublishedLD) (hN : Tendsto N F atTop)
    (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (ha : Tendsto (fun i => exponent (N i) (k i)) F (𝓝 α))
    (hβ : 1 < β) (hr : rate β < α) :
    ∀ᶠ i in F, excess (N i) (k i) ≤ tail β (N i) := by
  let δ := (α-rate β)/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hL := L_tendsto.comp hN
  filter_upwards [hN.eventually_gt_atTop 0,hk,hL.eventually_gt_atTop 0,
    ha.eventually (lt_mem_nhds (show α-δ < α by linarith)),
    hN.eventually (ld.1 β hβ δ hδ)] with i hiN hik hiL hia hil
  have H := excess_exp_eq hiN (excess_pos hik) hiL
  have Hreal : (excess (N i) (k i):ℝ) ≤ tail β (N i) := by
    rw [H]
    apply le_trans _ hil.1
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    have hc : -exponent (N i) (k i) ≤ -(rate β+δ) := by
      dsimp [δ] at hia ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hc hiL.le
  exact_mod_cast Hreal

theorem enough_normal_tail {F : Filter ℕ} {N k : ℕ → ℕ} {β : ℝ}
    (ld : PublishedLD) (hN : Tendsto N F atTop)
    (hsmall : Tendsto (fun i => (k i:ℝ)/(N i:ℝ)) F (𝓝 0))
    (hβ : 0 < β) (hβ' : β < 1) :
    ∀ᶠ i in F, excess (N i) (k i) ≤ tail β (N i) := by
  have ht := (ld.2 β hβ hβ').comp hN
  filter_upwards [hN.eventually_gt_atTop 0,
    hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with i hiN hik hit
  have hin : (0:ℝ) < N i := by exact_mod_cast hiN
  have H : (k i:ℝ)/(N i:ℝ) < (tail β (N i):ℝ)/(N i:ℝ) := hik.trans hit
  have H' := (div_lt_div_iff_of_pos_right hin).mp H
  have hk : k i ≤ tail β (N i) := by exact_mod_cast H'.le
  exact (Nat.sub_le _ _).trans hk

theorem eventual_lower_beta {F : Filter ℕ} {N k : ℕ → ℕ} {β : ℝ}
    (hN : Tendsto N F atTop) (hk : ∀ᶠ i in F, (N i).primeCounting < k i)
    (hβ : 0 < β) (hEnough : ∀ᶠ i in F, excess (N i) (k i) ≤ tail β (N i)) :
    ∀ᶠ i in F, β < (f (k i) (N i):ℝ) / L (N i) := by
  have hL := L_tendsto.comp hN
  have hbig := (hL.const_mul_atTop hβ).eventually_ge_atTop 1
  filter_upwards [hk,hEnough,hL.eventually_gt_atTop 0,hbig] with i hik hie hiL hbig
  have hfloor : 1 ≤ ⌊β*L (N i)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_one,Function.comp_apply] using hbig
  have hl := lower_bound hik hfloor hie
  have H : (⌊β*L (N i)⌋₊:ℝ)+1 ≤ (f (k i) (N i):ℝ) := by exact_mod_cast hl
  have H' := Nat.lt_floor_add_one (β*L (N i))
  change 0 < L (N i) at hiL
  rw [lt_div_iff₀ hiL]
  linarith

end Erdos983Intermediate
