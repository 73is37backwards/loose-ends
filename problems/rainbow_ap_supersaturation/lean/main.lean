module

public import problems.rainbow_ap_supersaturation.lean.Scale
public import problems.rainbow_ap_supersaturation.lean.Numeric
public import problems.rainbow_ap_supersaturation.lean.Translation
public import problems.rainbow_ap_supersaturation.lean.AFComplete

@[expose] public section

namespace RainbowAmplification
open Finset
set_option exponentiation.threshold 512
theorem conjecture_2003 (H : finiteRainbowTheorem) :
    ∀ n : ℕ, 2^400≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n≤(rainbows 0 (3*n) c).card := by
  intro n hn c hc
  obtain ⟨j,hj,hlo,hhi⟩ := choose_dyadic n 20 (by simpa using hn)
  let B : ℕ := 2^j
  have hB : 2^20≤B := Nat.pow_le_pow_right (by decide) hj
  have hb : 4096≤B := (show 4096≤2^20 by norm_num).trans hB
  have hnlo : B^20≤n := by dsimp [B]; rw [←pow_mul,Nat.mul_comm]; exact hlo
  have hnhi : n≤B^21 := by
    have hh : n < B^20*2^20 := by
      change n < (2^j)^20*2^20
      rw [←pow_mul,←pow_add]
      convert hhi using 2; ring
    exact hh.le.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hB)
  let Q : ℕ := B^12
  let R : ℕ := B^11
  let L : ℕ := B^28
  let k : ℕ := 24
  let M : ℕ := k*L+3*n
  let s := selectedPrimes B
  let c' := fun x => c (x-k*L)
  obtain ⟨hL,hQ,hnpos,hpN,hpq,herr,hbad⟩ := numeric_conditions B n hb hnlo hnhi
  have hs : ∀ p∈s, p.Prime ∧ p≤Q ∧ 10*p<3*n := by
    intro p hp
    obtain ⟨hp',hR,hpQ⟩ := selected_mem B p hp
    exact ⟨hp',hpQ,(Nat.mul_le_mul_left _ hpQ).trans_lt hpN⟩
  have hpair : ∀ p∈s,∀ q∈s,p≠q→3*n<p*q := by
    intro p hp q hq hne
    obtain ⟨_,hRp,_⟩ := selected_mem B p hp
    obtain ⟨_,hRq,_⟩ := selected_mem B q hq
    exact hpq.trans_le (by simpa [pow_two] using Nat.mul_le_mul hRp hRq)
  have hc' : ∀ i,(colorSet (k*L) M c' i).card=n := shift_balanced n (k*L) c hc
  have herr' : (s.card:ℝ)^2*((Q:ℝ)^2/L)^k*(2*((Q:ℝ)*n)^2)≤1 := by
    apply le_trans _ herr
    gcongr
    exact selected_card_le B
  have hquant := quantitative_amplification H s L M k Q n c' hL hQ hnpos rfl hc' hs hpair herr'
  have hsum : (3:ℝ)*(R:ℝ)^2≤∑ p ∈ s,(p:ℝ) := by
    have h := selected_sum_ge j hj
    change 3*B^22≤∑ p ∈ s,p at h
    have h' : (3:ℝ)*(B:ℝ)^22≤∑ p ∈ s,(p:ℝ) := by
      have hh := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at hh
      exact hh
    change (3:ℝ)*((B^11:ℕ):ℝ)^2≤_
    push_cast
    rw [←pow_mul]
    exact h'
  have hnr : (n:ℝ)≤((rainbows (k*L) M c').card:ℝ) := by
    change 48*(Q:ℝ)*(1+2*(n:ℝ)*M)/(n:ℝ)^2+n≤3*(R:ℝ)^2 at hbad
    linarith
  exact (by exact_mod_cast hnr : n≤(rainbows (k*L) M c').card).trans (shift_rainbows_le n (k*L) c)
/-- The original balanced multiplicity conjecture, with the finite
rainbow-existence theorem now proved internally. -/
theorem conjecture_2003_unconditional :
    ∀ n : ℕ, 2^400≤n → ∀ c : ℕ → Fin 3, balanced n c →
      n≤(rainbows 0 (3*n) c).card :=
  conjecture_2003 finiteRainbowTheorem_proved

#print axioms conjecture_2003
#print axioms conjecture_2003_unconditional
end RainbowAmplification
