module

public import problems.nathanson_binary_dense_comparison.lean.ModularCore
public import problems.nathanson_binary_dense_comparison.lean.FringeProbability
public import problems.nathanson_binary_dense_comparison.lean.PrimeChoice
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace DenseBinary
open Finset Function Filter NathansonComparison DenseBinary.Fringe
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false
local instance densePropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem residue_compare {u v a b : K} (hu : u≠0) (hv : v≠0) (ha : a≠0) (hb : b≠0)
    (hs : u+v≠0) (hr1 : -a/b≠1) (hr : u+v*(-a/b)≠0)
    (hri : u+v*(-a/b)⁻¹≠0) (k : ℕ)
    (hN : 5+36*k < Fintype.card K)
    (hsmall : (Fintype.card K:ℝ)*(63/64)^k < 1) :
    ∃ B : Finset K,(∀ t,t∈image2 u v B B) ∧ 0∉image2 a b B B := by
  classical
  let r := -a/b
  have hr0 : r≠0 := div_ne_zero (neg_ne_zero.mpr ha) hb
  let fail : K→(K→Bool)→Prop := fun t ω => t∉image2 u v (retained r ω) (retained r ω)
  have hfail (t : K) : prob (fail t) ≤ (63/64:ℝ)^k := by
    obtain ⟨x,hx,hdis⟩ := many_good_pairs (t:=t) hu hv hr0 hs hr hri k hN
    let S : Fin k→Finset K := fun i=>neighborhood u v t r (x i)
    let bits : Fin k→K→Bool := fun i=>pairBits u v t (x i)
    calc
      _ ≤ prob (fun ω : K→Bool => ∀ i,¬∀ z∈S i,ω z=bits i z) := by
        apply prob_mono
        intro ω h i hi
        exact h (pair_bits_cover hv hr0 hr1 (hx i) ω hi)
      _ ≤ (1-(1/2:ℝ)^6)^(Fintype.card (Fin k)) :=
        prob_no_patterns_le S bits hdis 6 (fun i=>neighborhood_card_le u v t r (x i))
      _ = _ := by norm_num
  have hbudget : (∑ t : K,prob (fail t))<1 := by
    calc
      _ ≤ ∑ _t : K,(63/64:ℝ)^k := sum_le_sum fun t _ => hfail t
      _ = _ := by simp
      _ < 1 := hsmall
  obtain ⟨ω,hω⟩ := exists_no_failure fail hbudget
  exact ⟨retained r ω,fun t=>by simpa [fail] using hω t,retained_avoids (a:=a) hb ω⟩

def indexedSet (e : K→K) (bit : Bool) (ω : K→Bool) : Finset K :=
  univ.filter (fun x=>ω (e x)=bit)

omit [Fintype K] in
theorem neighborhood_one_card (u v t x : K) : (neighborhood u v t 1 x).card≤2 := by
  have H : neighborhood u v t 1 x = {x,lineY u v t x} := by
    ext z
    simp [neighborhood,or_comm]
  rw [H]
  exact (card_insert_le _ _).trans (by simp)

theorem indexedSet_failure_le {u v : K} (hu : u≠0) (hv : v≠0) (hs : u+v≠0)
    (k : ℕ) (hN : 5+36*k < Fintype.card K)
    (e : K→K) (he : Injective e) (b : Bool) (t : K) :
    prob (fun ω : K→Bool => t∉image2 u v (indexedSet e b ω) (indexedSet e b ω)) ≤
      (3/4:ℝ)^k := by
  classical
  obtain ⟨x,hx,hdis⟩ := many_good_pairs (t:=t) (r:=1) hu hv (by simp) hs (by simpa using hs)
    (by simpa using hs) k hN
  let S : Fin k→Finset K := fun i=>(neighborhood u v t 1 (x i)).image e
  have hS : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨a,ha,hae⟩ := mem_image.mp hzi
    obtain ⟨c,hc,hce⟩ := mem_image.mp hzj
    have H : a=c := he (hae.trans hce.symm)
    subst c
    exact Finset.disjoint_left.mp (hdis hij) ha hc
  calc
    _ ≤ prob (fun ω : K→Bool => ∀ i,¬∀ z∈S i,ω z=b) := by
      apply prob_mono
      intro ω h i hi
      apply h
      apply mem_image2.mpr
      refine ⟨x i,?_,lineY u v t (x i),?_,lineY_eq hv (x i)⟩
      · simp only [indexedSet,mem_filter,mem_univ,true_and]
        exact hi _ (mem_image.mpr ⟨_,by simp [neighborhood],rfl⟩)
      · simp only [indexedSet,mem_filter,mem_univ,true_and]
        exact hi _ (mem_image.mpr ⟨_,by simp [neighborhood],rfl⟩)
    _ ≤ (1-(1/2:ℝ)^2)^(Fintype.card (Fin k)) :=
      prob_no_patterns_le S (fun _ _=>b) hS 2 (fun i=>(card_image_le).trans (neighborhood_one_card u v t (x i)))
    _ = _ := by norm_num

theorem positive_beats_mixed {u v : K} (hu : u≠0) (hv : v≠0) (hs : u+v≠0)
    (k : ℕ) (hN : 5+36*k < Fintype.card K)
    (hsmall : (2*(Fintype.card K:ℝ))*(3/4)^k < 1) :
    ∃ L R : Finset K,(∀ t,t∈image2 u v L L) ∧ (∀ t,t∈image2 u v R R) ∧
      0∉image2 u v L R := by
  classical
  let r := -u/v
  have hr0 : r≠0 := div_ne_zero (neg_ne_zero.mpr hu) hv
  let e (i : Bool) : K→K := if i then id else (fun x=>r⁻¹*x)
  have he (i : Bool) : Injective (e i) := by
    cases i
    · exact fun _ _ h=>mul_left_cancel₀ (inv_ne_zero hr0) h
    · exact fun _ _ h=>h
  let B (i : Bool) (ω : K→Bool) := indexedSet (e i) i ω
  let fail : (Bool×K)→(K→Bool)→Prop := fun i ω=>i.2∉image2 u v (B i.1 ω) (B i.1 ω)
  have hfail (i : Bool×K) : prob (fail i) ≤ (3/4:ℝ)^k :=
    indexedSet_failure_le hu hv hs k hN (e i.1) (he i.1) i.1 i.2
  have hbudget : (∑ i : Bool×K,prob (fail i))<1 := by
    calc
      _ ≤ ∑ _i : Bool×K,(3/4:ℝ)^k := sum_le_sum fun i _=>hfail i
      _ = _ := by simp [Nat.cast_mul]
      _ < 1 := hsmall
  obtain ⟨ω,hω⟩ := exists_no_failure fail hbudget
  refine ⟨B true ω,B false ω,fun t=>?_,fun t=>?_,?_⟩
  · simpa [fail] using hω (true,t)
  · simpa [fail] using hω (false,t)
  · intro h
    obtain ⟨x,hx,y,hy,heq⟩ := mem_image2.mp h
    simp [B,indexedSet,e] at hx hy
    have hy' : y=r*x := by
      apply mul_left_cancel₀ hv
      dsimp [r]
      field_simp
      linear_combination heq
    rw [hy',←mul_assoc,inv_mul_cancel₀ hr0,one_mul,hx] at hy
    exact Bool.noConfusion hy

theorem mixed_beats_positive {u v : K} (hu : u≠0) (hv : v≠0) :
    ∃ L R : Finset K,(∀ t,t∈image2 u v L R) ∧ (∀ t,t∈image2 u v R L) ∧
      (1:K)∉image2 u v L L := by
  refine ⟨{0},univ,?_,?_,?_⟩
  · intro t
    exact mem_image2.mpr ⟨0,by simp,t/v,mem_univ _,by field_simp; ring⟩
  · intro t
    exact mem_image2.mpr ⟨t/u,mem_univ _,0,by simp,by field_simp; ring⟩
  · simp [image2]

/-- Residue fringes that favor either inequivalent normalized binary form. -/
theorem equal_span_residue_witness
    (u v a b : ℕ) (hu : 0<u) (hv : 0<v) (ha : 0<a) (hb : 0<b)
    (huv : v≤u) (hab : b≤a) (hS : u+v=a+b)
    (fn gn : Bool) (hne : u≠a ∨ fn≠gn) :
    ∃ q : ℕ, ∃ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩;
      ∃ L R : Finset (ZMod q),∃ z : ZMod q,
      (∀ t,t∈image2 (u:ZMod q) (v:ZMod q) L (if fn then R else L)) ∧
      (∀ t,t∈image2 (u:ZMod q) (v:ZMod q) R (if fn then L else R)) ∧
      z∉image2 (a:ZMod q) (b:ZMod q) L (if gn then R else L) := by
  let D := u+v+a+b+u*b+v*a+u*a+v*b
  obtain ⟨q,k,hq,hD,hN,hsmall⟩ := exists_large_prime_trial D
  letI : Fact q.Prime := ⟨hq⟩
  have hD' : u+v+a+b+u*b+v*a+u*a+v*b < q := hD
  have hu' : (u:ZMod q)≠0 := cast_nat_ne_zero hu (by omega)
  have hv' : (v:ZMod q)≠0 := cast_nat_ne_zero hv (by omega)
  have ha' : (a:ZMod q)≠0 := cast_nat_ne_zero ha (by omega)
  have hb' : (b:ZMod q)≠0 := cast_nat_ne_zero hb (by omega)
  have hs : (u:ZMod q)+(v:ZMod q)≠0 := by
    exact_mod_cast (cast_nat_ne_zero (q:=q) (n:=u+v) (by omega) (by omega))
  have hsG : (a:ZMod q)+(b:ZMod q)≠0 := by
    exact_mod_cast (cast_nat_ne_zero (q:=q) (n:=a+b) (by omega) (by omega))
  have hcard : Fintype.card (ZMod q)=q := ZMod.card q
  have hN' : 5+36*k<Fintype.card (ZMod q) := by rwa [hcard]
  have hsmall' : (Fintype.card (ZMod q):ℝ)*(63/64)^k<1 := by
    rw [hcard]
    have hn : 0≤(q:ℝ)*(63/64)^k := by positivity
    linarith
  by_cases hua : u=a
  · have hvb : v=b := by omega
    subst a
    subst b
    have hsign : fn≠gn := hne.resolve_left (by simp)
    clear hne
    cases fn <;> cases gn
    · contradiction
    · have hsmall2 : (2*(Fintype.card (ZMod q):ℝ))*(3/4)^k<1 := by
        rw [hcard]
        apply lt_of_le_of_lt _ hsmall
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)
      obtain ⟨L,R,hL,hR,hbad⟩ := positive_beats_mixed hu' hv' hs k hN' hsmall2
      exact ⟨q,hq,L,R,0,hL,hR,hbad⟩
    · obtain ⟨L,R,hL,hR,hbad⟩ := mixed_beats_positive hu' hv'
      exact ⟨q,hq,L,R,1,hL,hR,hbad⟩
    · contradiction
  · obtain ⟨hprod,hprod'⟩ := ratios_distinct_of_same_sum u v a b hu hv ha hb huv hab hS hua
    have hprodZ : (u:ZMod q)*(b:ZMod q)≠(v:ZMod q)*(a:ZMod q) := by
      exact_mod_cast (cast_nat_ne_cast (q:=q) (m:=u*b) (n:=v*a) (by omega) (by omega) hprod)
    have hprodZ' : (u:ZMod q)*(a:ZMod q)≠(v:ZMod q)*(b:ZMod q) := by
      exact_mod_cast (cast_nat_ne_cast (q:=q) (m:=u*a) (n:=v*b) (by omega) (by omega) hprod')
    have hr1 : -(a:ZMod q)/(b:ZMod q)≠1 := by
      intro h
      apply hsG
      field_simp at h
      linear_combination -h
    have hr : (u:ZMod q)+(v:ZMod q)*(-(a:ZMod q)/(b:ZMod q))≠0 := by
      intro h
      apply hprodZ
      field_simp at h
      linear_combination h
    have hri : (u:ZMod q)+(v:ZMod q)*(-(a:ZMod q)/(b:ZMod q))⁻¹≠0 := by
      intro h
      apply hprodZ'
      field_simp at h
      linear_combination h
    obtain ⟨B,hB,hbad⟩ := residue_compare hu' hv' ha' hb' hs hr1 hr hri k hN' hsmall'
    exact ⟨q,hq,B,B,0,by simpa using hB,by simpa using hB,by simpa using hbad⟩

#print axioms residue_compare
#print axioms positive_beats_mixed
#print axioms mixed_beats_positive
#print axioms equal_span_residue_witness
end
end DenseBinary
