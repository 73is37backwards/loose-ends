module
public import problems.erdos_sarkozy_divisor_constant.lean.Concentration
public import problems.erdos_sarkozy_divisor_constant.lean.Profile
public import Mathlib.Data.Nat.Squarefree
@[expose] public section

namespace ErdosSarkozySharp
open Finset Real Filter
open scoped BigOperators Topology

noncomputable def profileTilted (r : ℕ→ℝ) (p:ℕ) : ℝ := r p/(p+r p)
noncomputable def normalizer (P : Finset ℕ) (r : ℕ→ℝ) : ℝ := ∏ p∈P,(1+r p/p)
def primeProduct (U : Finset ℕ) : ℕ := ∏ p∈U,p

theorem profileTilted_bounds {P:Finset ℕ} {r:ℕ→ℝ} (hp:∀ p∈P,0<p) (hr:∀ p∈P,0<r p) :
    ∀ p∈P,0≤profileTilted r p ∧ profileTilted r p≤1 := by
  intro p h
  have hpr : 0<(p:ℝ) := by exact_mod_cast hp p h
  have hrp := hr p h
  unfold profileTilted
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem normalizer_pos {P:Finset ℕ} {r:ℕ→ℝ} (hp:∀ p∈P,0<p) (hr:∀ p∈P,0<r p) :
    0<normalizer P r := by
  unfold normalizer
  apply prod_pos
  intro p h
  have hpr:(0:ℝ)<p:=by exact_mod_cast hp p h
  have hrp := hr p h
  positivity

theorem mass_tilted_formula {P U:Finset ℕ} {r:ℕ→ℝ} (hU:U⊆P)
    (hp:∀ p∈P,0<p) (hr:∀ p∈P,0<r p) :
    mass P U (profileTilted r)*normalizer P r=(∏ p∈U,r p)/(primeProduct U:ℝ) := by
  classical
  have hpos (p:ℕ) (h:p∈P) : (0:ℝ)<p := by exact_mod_cast hp p h
  have h1 : ∀ p∈U,profileTilted r p=(r p/p)/(1+r p/p) := by
    intro p h
    have H := hpos p (hU h)
    have R := hr p (hU h)
    unfold profileTilted
    field_simp
  have h2 : ∀ p∈P\U,1-profileTilted r p=1/(1+r p/p) := by
    intro p h
    have H := hpos p (mem_sdiff.mp h).1
    have R := hr p (mem_sdiff.mp h).1
    unfold profileTilted
    field_simp
    ring
  have hnorm : normalizer P r=(∏ p∈U,(1+r p/p))*(∏ p∈P\U,(1+r p/p)) := by
    unfold normalizer
    have hd : Disjoint U (P\U) := disjoint_left.mpr (fun p h1 h2=>(mem_sdiff.mp h2).2 h1)
    rw [←prod_union hd,union_sdiff_of_subset hU]
  rw [mass,prod_congr rfl h1,prod_congr rfl h2,hnorm]
  simp only [prod_div_distrib,prod_const,one_pow]
  have hposU : 0<∏ p∈U, (1+r p/p) := prod_pos (fun p h=>add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hr p (hU h)).le (hpos p (hU h)).le))
  have hposD : 0<∏ p∈P\U,(1+r p/p) := prod_pos (fun p h=>add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hr p (mem_sdiff.mp h).1).le (hpos p (mem_sdiff.mp h).1).le))
  simp only [primeProduct,Nat.cast_prod]
  field_simp

theorem log_normalizer_ge {P:Finset ℕ} {r:ℕ→ℝ} (hp:∀ p∈P,0<p) (hr:∀ p∈P,0<r p) :
    ∑ p∈P,profileTilted r p≤log (normalizer P r) := by
  rw [normalizer,Real.log_prod (fun p h=>ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hr p h).le (by exact_mod_cast (hp p h).le))))]
  apply sum_le_sum
  intro p h
  have hp':(0:ℝ)<p:=by exact_mod_cast hp p h
  have hr':0<r p:=hr p h
  have H := Real.one_sub_inv_le_log_of_pos (show 0<1+r p/p by positivity)
  have heq : profileTilted r p=1-(1+r p/p)⁻¹ := by
    unfold profileTilted
    field_simp
    ring
  rwa [←heq] at H

theorem primeProduct_factors {U:Finset ℕ} (hU:∀ p∈U,Nat.Prime p) :
    (primeProduct U).primeFactors=U := by
  exact Nat.primeFactors_prod hU

theorem primeProduct_squarefree {U:Finset ℕ} (hU:∀ p∈U,Nat.Prime p) :
    Squarefree (primeProduct U) := by
  unfold primeProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hU p hp) (hU q hq)).mpr hne)
  · intro p hp
    exact (hU p hp).squarefree

theorem primeProduct_pos {U:Finset ℕ} (hU:∀ p∈U,Nat.Prime p) : 0<primeProduct U :=
  prod_pos (fun p hp=>(hU p hp).pos)

theorem tilted_harmonic_lower {n:ℕ} (A:Set ℕ) (P:Finset ℕ) (r:ℕ→ℝ)
    (G:Finset ℕ→Prop) {K:ℝ} (hp:∀ p∈P,Nat.Prime p) (hr:∀ p∈P,0<r p)
    (hG:∀ U⊆P,G U→primeProduct U≤n ∧ primeProduct U∈A ∧ ∑ p∈U,log (r p)≤K)
    (hmass:(1/2:ℝ)≤eventMass P (profileTilted r) G) :
    log (normalizer P r)-K-log 2≤log (H A n) := by
  classical
  let S:=P.powerset.filter G
  have hmem : ∀ U∈S,U⊆P:=fun U hU=>mem_powerset.mp (mem_filter.mp hU).1
  have hprime : ∀ U∈S,∀ p∈U,Nat.Prime p:=fun U hU p hpU=>hp p (hmem U hU hpU)
  have hpos : ∀ U∈S,0<primeProduct U:=fun U hU=>primeProduct_pos (hprime U hU)
  have hZ:=normalizer_pos (fun p h=>(hp p h).pos) hr
  have hprod : ∀ U∈S,∏ p∈U,r p≤exp K := by
    intro U hU
    have H:=Real.exp_le_exp.mpr (hG U (hmem U hU) (mem_filter.mp hU).2).2.2
    rw [←Real.log_prod (fun p h=>ne_of_gt (hr p (hmem U hU h))),Real.exp_log (prod_pos (fun p h=>hr p (hmem U hU h)))] at H
    exact H
  have hmass' : (1/2:ℝ)*normalizer P r≤exp K*(∑ U∈S,1/(primeProduct U:ℝ)) := by
    calc
      _≤(∑ U∈S,mass P U (profileTilted r))*normalizer P r:=mul_le_mul_of_nonneg_right hmass hZ.le
      _=∑ U∈S,mass P U (profileTilted r)*normalizer P r:=sum_mul ..
      _=∑ U∈S,(∏ p∈U,r p)/(primeProduct U:ℝ):=sum_congr rfl (fun U hU=>mass_tilted_formula (hmem U hU) (fun p h=>(hp p h).pos) hr)
      _≤∑ U∈S,exp K/(primeProduct U:ℝ):=sum_le_sum (fun U hU=>div_le_div_of_nonneg_right (hprod U hU) (by positivity))
      _=_:=by simp [div_eq_mul_inv,mul_sum]
  have hInj : Set.InjOn primeProduct (S:Set (Finset ℕ)) := by
    intro U hU V hV H
    have J:=congrArg Nat.primeFactors H
    rw [primeProduct_factors (hprime U hU),primeProduct_factors (hprime V hV)] at J
    exact J
  have hSub : S.image primeProduct⊆(Icc 1 n).filter (·∈A) := by
    intro m hm
    obtain ⟨U,hU,rfl⟩:=mem_image.mp hm
    have H:=hG U (hmem U hU) (mem_filter.mp hU).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos U hU,H.1⟩,H.2.1⟩
  have hH : (∑ U∈S,1/(primeProduct U:ℝ))≤H A n := by
    rw [←show (∑ z∈S.image primeProduct,(1:ℝ)/z)=∑ U∈S,(1:ℝ)/(primeProduct U) from sum_image hInj,H]
    exact sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by positivity)
  have hHam := hmass'.trans (mul_le_mul_of_nonneg_left hH (exp_nonneg K))
  have hHpos : 0<H A n := by
    by_contra! h
    have H:=mul_nonpos_of_nonneg_of_nonpos (exp_nonneg K) h
    nlinarith [hZ]
  have hlog := Real.log_le_log (show 0<(1/2:ℝ)*normalizer P r by positivity) hHam
  rw [Real.log_mul (by norm_num) hZ.ne',Real.log_mul (exp_pos K).ne' hHpos.ne',Real.log_exp] at hlog
  have J : log (1/2:ℝ)=-log 2 := by rw [one_div,Real.log_inv]
  rw [J] at hlog
  linarith

#print axioms mass_tilted_formula
#print axioms tilted_harmonic_lower
end ErdosSarkozySharp
