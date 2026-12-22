module

public import problems.erdos_hall_separable_density.lean.Blocks
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic

@[expose] public section
namespace ErdosHall
open Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 600000
local instance pastPropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

omit [Nonempty Ω] in
/-- Every capped nonnegative local valuation is the sum of its upper-tail
indicators. -/
theorem expect_nat_tail_le (V : Ω→ℕ) (L p : ℕ) (hp:2≤p)
    (hV:∀ ω,V ω≤L)
    (hTail:∀ k,1≤k → k≤L →
      eventProb (univ.filter (fun ω=>k≤V ω))≤1/(p:ℝ)^k) :
    expect (fun ω=>(V ω:ℝ)) ≤ 1/((p:ℝ)-1) := by
  let E : Fin L→Finset Ω := fun i=>univ.filter (fun ω=>i.val+1≤V ω)
  have he : (fun ω=>(V ω:ℝ)) = fun ω=>∑ i:Fin L,ind (E i) ω := by
    funext ω
    let S : Finset (Fin L) := univ.filter (fun i=>i.val+1≤V ω)
    have hS : S.card=V ω := by
      have hh : S.image Fin.val=range (V ω) := by
        ext j
        constructor
        · intro hj
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
          exact mem_range.mpr (by have := (mem_filter.mp hi).2; omega)
        · intro hj
          have hj' := mem_range.mp hj
          have hL : j<L := by have := hV ω; omega
          exact mem_image.mpr ⟨⟨j,hL⟩,mem_filter.mpr ⟨mem_univ _,by change j+1≤V ω; omega⟩,rfl⟩
      have H := congrArg Finset.card hh
      rwa [card_image_of_injective _ Fin.val_injective,card_range] at H
    symm
    calc
      _ = ∑ i∈S,(1:ℝ) := by simp [S,E,ind]
      _ = _ := by simp [hS]
  rw [he,expect_sum]
  have hsum : ∑ i:Fin L,expect (ind (E i)) ≤ ∑ i:Fin L,1/(p:ℝ)^(i.val+1) := by
    apply sum_le_sum
    intro i _
    rw [expect_ind]
    exact hTail (i.val+1) (by omega) (by have := i.isLt; omega)
  apply hsum.trans
  have hpR : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  let r : ℝ := 1/p
  have hr0 : 0≤r := by positivity
  have hr1 : r<1 := (div_lt_one (by linarith)).2 hpR
  have hgeom : ∑ i∈range L,r^i ≤ 1/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).2
    rw [geom_sum_mul_of_le_one hr1.le]
    linarith [pow_nonneg hr0 L]
  calc
    _ = r*(∑ i∈range L,r^i) := by
      rw [mul_sum,←Fin.sum_univ_eq_sum_range (fun i:ℕ=>r*r^i) L]
      apply sum_congr rfl
      intro i _
      dsimp [r]
      rw [pow_succ,one_div_pow]
      field_simp
    _ ≤ r*(1/(1-r)) := mul_le_mul_of_nonneg_left hgeom hr0
    _ = _ := by dsimp [r]; field_simp

/-- Markov's inequality for the logarithm of the capped smooth part. -/
theorem big_past_probability {ι : Type*} [Fintype ι]
    (p : ι→ℕ) (V : ι→Ω→ℕ) (L Y C : ℕ) (D : ℝ)
    (hp:∀ i,2≤p i) (hV:∀ i ω,V i ω≤L)
    (hY:2≤Y) (hC:0<C)
    (hTail:∀ i k,1≤k → k≤L →
      eventProb (univ.filter (fun ω=>k≤V i ω))≤1/(p i:ℝ)^k)
    (hWeight:(∑ i, Real.log (p i:ℝ)/((p i:ℝ)-1)) ≤ D*Real.log (Y:ℝ)) :
    eventProb (univ.filter (fun ω=>Y^C < ∏ i,p i ^ V i ω))≤D/(C:ℝ) := by
  let F : Ω→ℝ := fun ω=>∑ i,Real.log (p i:ℝ)*(V i ω:ℝ)
  let E : Finset Ω := univ.filter (fun ω=>Y^C < ∏ i,p i ^ V i ω)
  have hLogP (i:ι) : 0≤Real.log (p i:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤p i from le_trans (by decide) (hp i)))
  have hExp : expect F≤D*Real.log (Y:ℝ) := by
    dsimp [F]
    rw [expect_sum]
    apply le_trans _ hWeight
    apply sum_le_sum
    intro i _
    rw [expect_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (by simpa [one_div] using expect_nat_tail_le (V i) L (p i) (hp i) (hV i) (hTail i))
      (hLogP i)
  have hLogY : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast (show 1<Y by omega))
  have hC' : (0:ℝ)<C := by exact_mod_cast hC
  have hMark : (C:ℝ)*Real.log (Y:ℝ)*eventProb E≤expect F := by
    refine expect_markov E F ((C:ℝ)*Real.log (Y:ℝ)) ?_ ?_ ?_
    · intro ω
      exact sum_nonneg (fun i _=>mul_nonneg (hLogP i) (by positivity))
    · exact mul_nonneg hC'.le hLogY.le
    · intro ω hω
      have H : (Y:ℝ)^C < ∏ i,(p i:ℝ)^V i ω := by
        exact_mod_cast (mem_filter.mp hω).2
      have hY' : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
      have hh := Real.log_lt_log (pow_pos hY' _) H
      rw [Real.log_pow] at hh
      rw [Real.log_prod] at hh
      · simp only [Real.log_pow] at hh
        dsimp [F]
        simpa [mul_comm] using hh.le
      · intro i _
        exact pow_ne_zero _ (by exact_mod_cast (show p i≠0 by have := hp i; omega))
  change eventProb E≤_
  apply (le_div_iff₀ hC').2
  apply le_of_mul_le_mul_right _ hLogY
  have H := hMark.trans hExp
  nlinarith

/-- Reindex the pairwise-independence variance estimate by an arbitrary finite
type. -/
theorem variance_bound_fintype {ι : Type*} [Fintype ι] (E : ι→Finset Ω)
    (hind:∀ i j,i≠j → eventProb (E i∩E j)=eventProb (E i)*eventProb (E j)) :
    expect (fun ω=>((∑ i,ind (E i) ω)-∑ i,eventProb (E i))^2)≤∑ i,eventProb (E i) := by
  classical
  let e := Fintype.equivFin ι
  have H := variance_bound (fun i=>E (e.symm i)) (fun i j hij=>hind _ _ (fun h=>hij (e.symm.injective h)))
  have hSum (ω : Ω) : (∑ i:Fin (Fintype.card ι),ind (E (e.symm i)) ω)=∑ i,ind (E i) ω :=
    Equiv.sum_comp e.symm (fun i=>ind (E i) ω)
  have hProb : (∑ i:Fin (Fintype.card ι),eventProb (E (e.symm i)))=∑ i,eventProb (E i) :=
    Equiv.sum_comp e.symm (fun i=>eventProb (E i))
  simp_rw [hSum,hProb] at H
  exact H

/-- Chebyshev bound for seeing fewer than two distinct one-exponent
coordinates. -/
theorem two_one_failure_bound {ι : Type*} [Fintype ι] (E : ι→Finset Ω)
    (hind:∀ i j,i≠j → eventProb (E i∩E j)=eventProb (E i)*eventProb (E j))
    (ε : ℝ) (_hε:0<ε)
    (hμ4:4≤∑ i,eventProb (E i)) (hμ:4≤ε*(∑ i,eventProb (E i))) :
    eventProb (univ.filter (fun ω=>¬∃ i j:ι,i≠j ∧ ω∈E i ∧ ω∈E j)) ≤ ε := by
  classical
  let μ : ℝ := ∑ i,eventProb (E i)
  let S : Ω→ℝ := fun ω=>∑ i,ind (E i) ω
  let B : Finset Ω := univ.filter (fun ω=>¬∃ i j:ι,i≠j ∧ ω∈E i ∧ ω∈E j)
  have hS (ω : Ω) (hω:ω∈B) : S ω≤1 := by
    let U : Finset ι := univ.filter (fun i=>ω∈E i)
    have hU : U.card≤1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact (mem_filter.mp hω).2 ⟨i,j,hij,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
    have H : S ω=(U.card:ℝ) := by
      simp [S,U,ind]
    rw [H]
    exact_mod_cast hU
  have hμpos : 0<μ := by dsimp [μ]; linarith
  have hMark : (μ/2)^2*eventProb B≤μ := by
    apply le_trans (expect_markov B (fun ω=>(S ω-μ)^2) ((μ/2)^2)
      (fun ω=>sq_nonneg _) (sq_nonneg _) ?_) (variance_bound_fintype E hind)
    intro ω hω
    have h := hS ω hω
    change 4≤μ at hμ4
    nlinarith [sq_nonneg (S ω-μ/2), mul_nonpos_of_nonneg_of_nonpos hμpos.le (show S ω-μ/2≤0 by linarith)]
  change 4≤ε*μ at hμ
  change eventProb B≤ε
  by_contra! h
  have hprod := mul_pos hμpos (sub_pos.mpr h)
  have hpos := mul_nonneg hμpos.le (show 0≤ε*μ-4 by linarith)
  nlinarith [mul_pos hμpos hprod]

#print axioms expect_nat_tail_le
#print axioms big_past_probability
#print axioms two_one_failure_bound
end
end ErdosHall

