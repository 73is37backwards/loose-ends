module

public import problems.erdos_hall_separable_density.lean.CRT
public import problems.erdos_hall_separable_density.lean.GoodBlock
public import problems.erdos_hall_separable_density.lean.Mertens
public import problems.erdos_hall_separable_density.lean.PrimeModel
public import problems.erdos_hall_separable_density.lean.Success
public import problems.erdos_hall_separable_density.lean.Rough

@[expose] public section
open scoped BigOperators
open Finset
namespace ErdosHall
noncomputable section

def naturalSample (Z cap n : ℕ) :
    ∀ i : primesUpTo Z, Fin (i.val^(cap+1)) :=
  fun i => residue (i.val^(cap+1))
    (pow_pos (mem_filter.mp i.property).2.pos _) n

theorem naturalSample_trunc (Z cap n : ℕ) (hn : 0<n)
    (i : primesUpTo Z) :
    truncVal i.val cap (naturalSample Z cap n i) =
      min (cap+1) (n.factorization i.val) := by
  exact truncVal_residue _ _ _ (mem_filter.mp i.property).2 hn.ne'

theorem smallIndices_map (Y Z : ℕ) (hYZ : Y≤Z) :
    ((univ : Finset (primesUpTo Z)).filter (fun i => i.val≤Y)).map
      ⟨Subtype.val,Subtype.val_injective⟩ = primesThrough Y := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact mem_primesThrough.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp i.property).2⟩
  · intro h
    have H := mem_primesThrough.mp h
    let i : primesUpTo Z := ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),H.2⟩⟩
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,H.1⟩,rfl⟩

theorem sample_smallProduct (Y Z cap n : ℕ) (hYZ : Y≤Z) (hn : 0<n) :
    ∏ i ∈ ((univ : Finset (primesUpTo Z)).filter (fun i => i.val≤Y)),
      i.val ^ truncVal i.val cap (naturalSample Z cap n i) = cappedSmooth n Y cap := by
  classical
  unfold cappedSmooth
  rw [←smallIndices_map Y Z hYZ,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  rw [naturalSample_trunc Z cap n hn]
  rfl

theorem naturalSample_good_generic {Z cap n Y C : ℕ}
    (hn : 0<n) (hY : 2≤Y) (hC : 2≤C)
    (hcap : Y^C≤cap) (hZ : Y^(20*C)≤Z)
    (hs : ∃ j : primesUpTo Z, Y^(4*C)<j.val ∧ j.val≤Y^(5*C) ∧
        truncVal j.val cap (naturalSample Z cap n j)=1 ∧
        ∀ i : primesUpTo Z, Y < i.val → i.val≤Y^(20*C) → i≠j →
          truncVal i.val cap (naturalSample Z cap n i)=0)
    (hprod : ∏ i ∈ ((univ : Finset (primesUpTo Z)).filter (fun i => i.val≤Y)),
      i.val ^ truncVal i.val cap (naturalSample Z cap n i) ≤ Y^C)
    (htwo : ∃ q r : primesUpTo Z, q≠r ∧ q.val≤Y ∧ r.val≤Y ∧
      truncVal q.val cap (naturalSample Z cap n q)=1 ∧
      truncVal r.val cap (naturalSample Z cap n r)=1) :
    n≤Y^(6*C) ∨ DoubleGap n := by
  classical
  have hpow : Y ≤ Y^(20*C) := by
    simpa using Nat.pow_le_pow_right (by omega : 0<Y) (show 1≤20*C by omega)
  have hYZ : Y≤Z := hpow.trans hZ
  obtain ⟨p,hpLo,hpHi,hpOne,hblock⟩ := hs
  obtain ⟨q,r,hqr,hqY,hrY,hqOne,hrOne⟩ := htwo
  rw [sample_smallProduct Y Z cap n hYZ hn] at hprod
  rw [naturalSample_trunc Z cap n hn] at hpOne hqOne hrOne
  refine good_block_to_DoubleGap hn hY hC hcap (mem_filter.mp p.property).2 hpLo hpHi hpOne
    ?_ hprod (mem_filter.mp q.property).2 (mem_filter.mp r.property).2
    (fun h => hqr (Subtype.ext h)) hqY hrY hqOne hrOne
  intro l hl hlY hlZ hlp
  let i : primesUpTo Z := ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩⟩
  have H := hblock i hlY hlZ (fun h => hlp (congrArg Subtype.val h))
  rwa [naturalSample_trunc Z cap n hn] at H

theorem good_event_to_DoubleGap {Z cap n Y C : ℕ}
    (hn : 0<n) (hY : 2≤Y) (hC : 2≤C)
    (hcap : Y^C≤cap) (hZ : Y^(20*C)≤Z)
    (hs : naturalSample Z cap n ∈ success (primesUpTo Z) cap Y C)
    (hgood : naturalSample Z cap n ∉ badPast (primesUpTo Z) cap Y C) :
    n≤Y^(6*C) ∨ DoubleGap n := by
  classical
  have hc : 0<C := by omega
  have hc1 : 1≤cap := le_trans (Nat.one_le_of_lt (pow_pos (by omega : 0<Y) C)) hcap
  have hgood' : ¬ (Y^C < ∏ i : Small (primesUpTo Z) Y,
    i.val.val ^ valAt (naturalSample Z cap n) i.val ∨
    ¬∃ i j : Small (primesUpTo Z) Y, i≠j ∧ valAt (naturalSample Z cap n) i.val=1 ∧
      valAt (naturalSample Z cap n) j.val=1) := by
    simpa [badPast] using hgood
  push Not at hgood'
  have hprod := hgood'.1
  obtain ⟨q,r,hqr,hqOne,hrOne⟩ := hgood'.2
  obtain ⟨p,hp,hpOne,hblock⟩ := (success_mem hY hc _).mp hs
  have hpb : Y^(4*C)<p.val ∧ p.val≤Y^(5*C) := by simpa [blockIndices] using hp
  refine naturalSample_good_generic hn hY hC hcap hZ ⟨p,hpb.1,hpb.2,?_,?_⟩
    ?_ ⟨q.val,r.val,fun h => hqr (Subtype.ext h),q.property,r.property,hqOne,hrOne⟩
  · exact (truncVal_exactEvent p.val cap 1 (mem_filter.mp p.property).2 hc1 _).mpr hpOne
  · intro i hiY hiZ hij
    have H := hblock i (by simp [blockIndices,hiY,hiZ]) hij
    exact (truncVal_exactEvent i.val cap 0 (mem_filter.mp i.property).2 (by omega) _).mpr H
  · have H : (∏ i : Small (primesUpTo Z) Y, i.val.val ^ valAt (naturalSample Z cap n) i.val) =
      ∏ i ∈ ((univ : Finset (primesUpTo Z)).filter (fun i => i.val≤Y)),
        i.val ^ truncVal i.val cap (naturalSample Z cap n i) := by
      simpa only [Finset.subtype_univ, valAt] using
        (Finset.prod_subtype_eq_prod_filter (s := (univ : Finset (primesUpTo Z)))
          (p := fun i : primesUpTo Z => i.val≤Y)
          (fun i : primesUpTo Z => i.val ^ truncVal i.val cap (naturalSample Z cap n i)))
    rwa [H] at hprod

theorem good_model_event_to_DoubleGap {Z cap n Y C : ℕ}
    (hprime : ∀ p∈primesUpTo Z,p.Prime)
    (hn : 0<n) (hY : 2≤Y) (hC : 2≤C)
    (hcap : Y^C≤cap) (hZ : Y^(20*C)≤Z)
    (hs : modelResidue (primesUpTo Z) hprime cap n ∈ success (primesUpTo Z) cap Y C)
    (hgood : modelResidue (primesUpTo Z) hprime cap n ∉ badPast (primesUpTo Z) cap Y C) :
    n≤Y^(6*C) ∨ DoubleGap n :=
  good_event_to_DoubleGap hn hY hC hcap hZ hs hgood

#print axioms naturalSample_good_generic
#print axioms good_event_to_DoubleGap
#print axioms good_model_event_to_DoubleGap
end
end ErdosHall

