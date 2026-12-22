module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Ring
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open Filter
namespace ErdosHall
noncomputable section
def primesUpTo (Y : ℕ) : Finset ℕ := (Finset.range (Y+1)).filter Nat.Prime
def primeSum (Y : ℕ) : ℝ := ∑ p ∈ primesUpTo Y, (p:ℝ)⁻¹
def primeProd (Y : ℕ) : ℝ := ∏ p ∈ primesUpTo Y, (1-(p:ℝ)⁻¹)
def MertensRecip : Prop := ∃ B:ℝ, Tendsto (fun Y:ℕ => primeSum Y - Real.log (Real.log Y)) atTop (nhds B)
def MertensProd : Prop := ∃ K:ℝ, 0<K ∧ Tendsto (fun Y:ℕ => primeProd Y * Real.log Y) atTop (nhds K)
def blockPrimes (Y Z : ℕ) : Finset ℕ := primesUpTo Z \ primesUpTo Y
def blockRecip (Y Z : ℕ) : ℝ := ∑ p ∈ blockPrimes Y Z, (p:ℝ)⁻¹
def blockProd (Y Z : ℕ) : ℝ := ∏ p ∈ blockPrimes Y Z, (1-(p:ℝ)⁻¹)
theorem primesUpTo_mono {Y Z : ℕ} (h : Y ≤ Z) : primesUpTo Y ⊆ primesUpTo Z := by
  intro p hp
  simp [primesUpTo] at hp ⊢
  exact ⟨by omega, hp.2⟩
theorem primeProd_pos (Y : ℕ) : 0 < primeProd Y := by
  apply Finset.prod_pos
  intro p hp
  have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp'.two_le
  have hpos : 0 < (p:ℝ) := by linarith
  rw [inv_eq_one_div, sub_pos]
  exact (div_lt_iff₀ hpos).mpr (by linarith)
theorem blockRecip_eq {Y Z : ℕ} (h : Y ≤ Z) : blockRecip Y Z = primeSum Z - primeSum Y := by
  unfold blockRecip blockPrimes primeSum
  have he := Finset.sum_sdiff (f := fun p : ℕ => (p:ℝ)⁻¹) (primesUpTo_mono h)
  linarith
theorem blockProd_eq {Y Z : ℕ} (h : Y ≤ Z) : blockProd Y Z = primeProd Z / primeProd Y := by
  apply (eq_div_iff (primeProd_pos Y).ne').mpr
  exact Finset.prod_sdiff (f := fun p:ℕ => 1-(p:ℝ)⁻¹) (primesUpTo_mono h)
theorem block_recip_limit (h : MertensRecip) (a b : ℕ) (ha : 0<a) (hab : a<b) :
    Tendsto (fun Y:ℕ => blockRecip (Y^a) (Y^b)) atTop
      (nhds (Real.log (b:ℝ)-Real.log (a:ℝ))) := by
  obtain ⟨B,hB⟩ := h
  have hb : 0 < b := by omega
  have haR : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have h1 := hB.comp (tendsto_pow_atTop (α := ℕ) ha.ne')
  have h2 := hB.comp (tendsto_pow_atTop (α := ℕ) hb.ne')
  have h3 := (h2.sub h1).add_const (Real.log (b:ℝ)-Real.log (a:ℝ))
  rw [sub_self, zero_add] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY
  have hY1 : 1 ≤ Y := by omega
  have hlog : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  dsimp only [Function.comp_apply]
  push_cast
  simp only [Real.log_pow]
  rw [blockRecip_eq (pow_le_pow_right₀ hY1 hab.le),
    Real.log_mul hbR.ne' hlog.ne', Real.log_mul haR.ne' hlog.ne']
  ring
theorem block_prod_limit (h : MertensProd) (k : ℕ) (hk : 0<k) :
    Tendsto (fun Y:ℕ => blockProd Y (Y^k)) atTop (nhds (1/(k:ℝ))) := by
  obtain ⟨K,hK,hlim⟩ := h
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hnum := hlim.comp (tendsto_pow_atTop (α := ℕ) hk.ne')
  have hrat := (hnum.div hlim hK.ne').div_const (k:ℝ)
  rw [div_self hK.ne'] at hrat
  apply hrat.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY
  have hY1 : 1 ≤ Y := by omega
  have hlog : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hpow : Y ≤ Y^k := by
    simpa using pow_le_pow_right₀ hY1 (show 1≤k by omega)
  change (primeProd (Y^k) * Real.log (((Y^k : ℕ):ℝ))) / (primeProd Y * Real.log (Y:ℝ)) / (k:ℝ) = _
  push_cast
  simp only [Real.log_pow]
  rw [blockProd_eq hpow]
  field_simp [hlog.ne', (primeProd_pos Y).ne', hkR.ne']
theorem block_success_lower (hS : MertensRecip) (hP : MertensProd) (C : ℕ) (hC : 0<C) :
    ∃ γ:ℝ, 0<γ ∧ ∃ N:ℕ, ∀ Y≥N,
       γ ≤ blockProd Y (Y^(20*C)) * blockRecip (Y^(4*C)) (Y^(5*C)) := by
  have hp := block_prod_limit hP (20*C) (by omega)
  have hs := block_recip_limit hS (4*C) (5*C) (by omega) (by omega)
  have h1 : 0 < (1:ℝ)/((20*C:ℕ):ℝ) := by positivity
  have h2 : 0 < Real.log ((5*C:ℕ):ℝ) - Real.log ((4*C:ℕ):ℝ) := by
    apply sub_pos.mpr
    apply Real.log_lt_log
    · positivity
    · exact_mod_cast (show 4*C<5*C by omega)
  let γ := (1:ℝ)/((20*C:ℕ):ℝ) * (Real.log ((5*C:ℕ):ℝ)-Real.log ((4*C:ℕ):ℝ))/2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have h := hp.mul hs
  have hev : ∀ᶠ Y in atTop, γ < blockProd Y (Y^(20*C)) * blockRecip (Y^(4*C)) (Y^(5*C)) :=
    h.eventually_const_lt (by dsimp [γ]; nlinarith [mul_pos h1 h2])
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  exact ⟨γ,hγ,N,fun Y hY => (hN Y hY).le⟩
end
end ErdosHall

