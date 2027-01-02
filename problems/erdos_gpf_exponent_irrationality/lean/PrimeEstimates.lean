module

public import problems.erdos_gpf_exponent_irrationality.lean.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace ErdosGPF
open Filter Finset
open scoped Topology

def primesUpTo (x : ℕ) : Finset ℕ := (range (x+1)).filter Nat.Prime

def primeCount (x : ℕ) : ℕ := (primesUpTo x).card

def primeRecip (x : ℕ) : ℝ := ∑ p ∈ primesUpTo x, (p : ℝ)⁻¹

def powFloor (X : ℕ) (a : ℝ) : ℕ := ⌊(X : ℝ)^a⌋₊

def primeBand (X : ℕ) (a b : ℝ) : Finset ℕ :=
  (primesUpTo (powFloor X b)).filter (fun p => powFloor X a < p)

/-- The precise classical prime estimates used below. The third is Mertens' second theorem;
    the first is Chebyshev's bound and the second follows by partial summation. -/
structure PrimeEstimates : Prop where
  cheb : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → (primeCount x : ℝ) ≤ C*x/Real.log x
  logPrimeVal : ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
    ∑ p ∈ primesUpTo x, Real.log p / ((p : ℝ)-1) ≤ C * Real.log x
  mertens : ∃ B : ℝ, Tendsto (fun x : ℕ => primeRecip x - Real.log (Real.log x)) atTop (𝓝 B)

@[simp] theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p ≤ x ∧ p.Prime := by
  simp [primesUpTo]

@[simp] theorem mem_primeBand {p X : ℕ} {a b : ℝ} : p ∈ primeBand X a b ↔
    powFloor X a < p ∧ p ≤ powFloor X b ∧ p.Prime := by
  simp [primeBand, and_left_comm, and_comm]

theorem tendsto_powFloor {a : ℝ} (ha : 0 < a) : Tendsto (fun X : ℕ => powFloor X a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

theorem tendsto_log_nat : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_loglog_powFloor_sub {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => Real.log (Real.log (powFloor X a)) - Real.log (Real.log X)) atTop
      (𝓝 (Real.log a)) := by
  have hpow : Tendsto (fun X : ℕ => (X : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun X : ℕ => (powFloor X a : ℝ) / (X : ℝ)^a) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hpow
  have hl := hf.log one_ne_zero
  rw [Real.log_one] at hl
  have hlog : Tendsto (fun X : ℕ => Real.log (powFloor X a) - a * Real.log X) atTop (𝓝 0) := by
    apply hl.congr'
    have he : ∀ᶠ X in atTop, 2 ≤ powFloor X a := (tendsto_atTop.1 (tendsto_powFloor ha)) 2
    filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with X hX hp
    have hX' : (0 : ℝ) < X := by exact_mod_cast (show 0<X by omega)
    have hp' : (0 : ℝ) < powFloor X a := by exact_mod_cast (show 0 < powFloor X a by omega)
    rw [Real.log_div hp'.ne' (Real.rpow_pos_of_pos hX' _).ne', Real.log_rpow hX']
  have he := hlog.div_atTop tendsto_log_nat
  have hratio : Tendsto (fun X : ℕ => Real.log (powFloor X a) / Real.log X) atTop (𝓝 a) := by
    have hsum : Tendsto (fun X : ℕ => a + (Real.log (powFloor X a)-a*Real.log X)/Real.log X) atTop (𝓝 a) := by
      simpa only [add_zero] using tendsto_const_nhds.add he
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1<X by omega)
    field_simp [Real.log_pos hX' |>.ne']
    ring
  have h := hratio.log ha.ne'
  apply h.congr'
  have he : ∀ᶠ X in atTop, 2 ≤ powFloor X a := (tendsto_atTop.1 (tendsto_powFloor ha)) 2
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with X hX hp
  have hX' : (1 : ℝ) < X := by exact_mod_cast (show 1<X by omega)
  have hp' : (1 : ℝ) < powFloor X a := by exact_mod_cast (show 1 < powFloor X a by omega)
  rw [Real.log_div (Real.log_pos hp').ne' (Real.log_pos hX').ne']

theorem prime_band_tendsto (hP : PrimeEstimates) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun X : ℕ => ∑ p ∈ primeBand X a b, (p : ℝ)⁻¹) atTop (𝓝 (Real.log (b/a))) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨B,hB⟩ := hP.mertens
  have h1 := hB.comp (tendsto_powFloor ha)
  have h2 := hB.comp (tendsto_powFloor hb)
  have h3 := (tendsto_loglog_powFloor_sub hb).sub (tendsto_loglog_powFloor_sub ha)
  have h4 := (h2.sub h1).add h3
  simp only [sub_self, zero_add] at h4
  rw [← Real.log_div hb.ne' ha.ne'] at h4
  apply h4.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hle : powFloor X a ≤ powFloor X b := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX' hab)
  have hsub : primesUpTo (powFloor X a) ⊆ primesUpTo (powFloor X b) := by
    intro p hp
    rw [mem_primesUpTo] at hp ⊢
    exact ⟨hp.1.trans hle, hp.2⟩
  have hset : primeBand X a b = primesUpTo (powFloor X b) \ primesUpTo (powFloor X a) := by
    ext p
    by_cases h : p.Prime <;> simp [h, not_le, and_comm]
  rw [hset]
  have hs := sum_sdiff (f:=fun p : ℕ => (p:ℝ)⁻¹) hsub
  simp only [Function.comp_apply, primeRecip]
  linarith

end ErdosGPF
