module

public import problems.freiman_restricted_deficit.lean.BoxConstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


namespace FreimanRestricted.Box
open Finset
open scoped BigOperators

/-- The box construction has the stated real-power bound for every n≥2^d,
without assuming that n is a perfect power. -/
theorem box_construction_real (m n d : ℕ) (hm : 2≤m) (hd : 1≤d)
    (hmd : m≤2^d) (hn : 2^d≤n) :
    ∃ A : Finset ℤ, ∃ G : Finset (ℤ×ℤ), G⊆A×ˢA ∧ A.card=n ∧ (sumSet G).card=m ∧
      (m:ℝ)*(n:ℝ) - ((diffSet G).card:ℝ) ≤
        (m:ℝ)*(d:ℝ)*((2:ℝ)^(d-1)+1)*(n:ℝ)^(1-1/(d:ℝ)) := by
  have hdpos : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hnpos : (0:ℝ)<n := by
    have H : 0<(2:ℕ)^d := by positivity
    exact_mod_cast H.trans_le hn
  let r : ℝ := (n:ℝ)^(1/(d:ℝ))
  have hrpos : 0<r := Real.rpow_pos_of_pos hnpos _
  have hrpow : r^d=(n:ℝ) := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul hnpos.le]
    rw [show 1/(d:ℝ)*(d:ℝ)=1 by field_simp [hdpos.ne'],Real.rpow_one]
  have hr2 : 2≤r := by
    by_contra! h
    have hp : r^d<(2:ℝ)^d := pow_lt_pow_left₀ h hrpos.le (by omega)
    rw [hrpow] at hp
    have hn' : (2:ℝ)^d ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  let q : ℕ := ⌊r⌋₊
  have hqr : (q:ℝ)≤r := Nat.floor_le hrpos.le
  have hrq : r<(q:ℝ)+1 := Nat.lt_floor_add_one r
  have hq : 2≤q := Nat.le_floor hr2
  have hqn : q^d≤n := by
    have H : (q:ℝ)^d≤r^d := pow_le_pow_left₀ (by positivity) hqr d
    rw [hrpow] at H
    exact_mod_cast H
  obtain ⟨A,G,hG,hAc,hS,hbound⟩ := box_construction m n d q hm hmd hq hqn
  refine ⟨A,G,hG,hAc,hS,?_⟩
  have hbound' : (m:ℝ)*(n:ℝ) ≤ ((diffSet G).card:ℝ)+(m:ℝ)*((n:ℝ)-(q:ℝ)^d)+(m:ℝ)*(d:ℝ)*(q:ℝ)^(d-1) := by
    exact_mod_cast (show _ from hbound)
  have hgap : (n:ℝ)-(q:ℝ)^d≤(d:ℝ)*((q:ℝ)+1)^(d-1) := by
    have H := pow_le_pow_left₀ hrpos.le hrq.le d
    rw [hrpow] at H
    have H' := abs_pow_sub_pow_le (a:=((q:ℝ)+1)) (b:=(q:ℝ)) (n:=d)
    have hnon : (0:ℝ)≤q := by positivity
    have hdif : 0≤((q:ℝ)+1)^d-(q:ℝ)^d := sub_nonneg.mpr (pow_le_pow_left₀ hnon (by linarith) d)
    rw [abs_of_nonneg hdif,show (q:ℝ)+1-(q:ℝ)=1 by ring,abs_one,one_mul,
      abs_of_nonneg (by positivity : 0≤(q:ℝ)+1),abs_of_nonneg hnon,max_eq_left (by linarith)] at H'
    linarith
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hqplus : (q:ℝ)+1≤2*r := by linarith
  have hqpluspow : ((q:ℝ)+1)^(d-1)≤(2:ℝ)^(d-1)*r^(d-1) := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hqplus (d-1)
  have hqrpow : (q:ℝ)^(d-1)≤r^(d-1) := pow_le_pow_left₀ (by positivity) hqr _
  have hre : r^(d-1)=(n:ℝ)^(1-1/(d:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul hnpos.le, Nat.cast_sub hd, Nat.cast_one]
    congr 1
    field_simp [hdpos.ne']
  have hmnon : 0≤(m:ℝ) := by positivity
  have hdnon : 0≤(d:ℝ) := hdpos.le
  calc
    (m:ℝ)*(n:ℝ)-((diffSet G).card:ℝ) ≤ (m:ℝ)*((n:ℝ)-(q:ℝ)^d)+(m:ℝ)*(d:ℝ)*(q:ℝ)^(d-1) := by linarith only [hbound']
    _ ≤ (m:ℝ)*((d:ℝ)*((q:ℝ)+1)^(d-1))+(m:ℝ)*(d:ℝ)*r^(d-1) :=
      add_le_add (mul_le_mul_of_nonneg_left hgap hmnon) (mul_le_mul_of_nonneg_left hqrpow (mul_nonneg hmnon hdnon))
    _ ≤ (m:ℝ)*((d:ℝ)*((2:ℝ)^(d-1)*r^(d-1)))+(m:ℝ)*(d:ℝ)*r^(d-1) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqpluspow hdnon) hmnon) le_rfl
    _ = (m:ℝ)*(d:ℝ)*((2:ℝ)^(d-1)+1)*(n:ℝ)^(1-1/(d:ℝ)) := by rw [←hre]; ring

#print axioms box_construction_real
end FreimanRestricted.Box
