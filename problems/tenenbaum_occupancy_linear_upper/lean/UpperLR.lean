module

public import problems.tenenbaum_occupancy_linear_lower.lean.Main

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators Classical
noncomputable section

/-- Exact finite expectation over fibres of a finite-valued statistic. -/
theorem mask_expect_sum {Ω ι:Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype ι] [DecidableEq ι] (f:Ω→ι) (g:ι→ℝ) :
    expect (fun ω=>g (f ω)) = ∑ a:ι,g a*eventProb (univ.filter (fun ω=>f ω=a)) := by
  have he : (fun ω=>g (f ω)) =
      fun ω=>∑ a:ι,g a*ind (univ.filter fun w=>f w=a) ω := by
    funext ω
    simp [ind]
  rw [he,expect_sum]
  simp_rw [ErdosHall.expect_mul,expect_ind]

/-- Radon--Nikodym identity for all real functions of a prefix selection mask. -/
theorem prefix_weighted_likelihood (P:Finset ℕ) (hp:∀ i:P,1 ≤ i.val)
    (S:Finset P) (g:Finset P→ℝ) :
    expect (fun ω:PrimeBits P=>g (prefixPrime S ω)) =
      expect (fun ω:TiltBits P=>likelihoodFactor P S (prefixTilt S ω)*g (prefixTilt S ω)) := by
  rw [mask_expect_sum (prefixPrime S),mask_expect_sum (prefixTilt S) (fun A=>likelihoodFactor P S A*g A)]
  apply sum_congr rfl
  intro A _
  by_cases hA:A⊆S
  · rw [prefix_likelihood P hp S A hA]
    ring
  · have hP : (univ.filter (fun ω:PrimeBits P=>prefixPrime S ω=A))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hw
      apply hA
      rw [←(mem_filter.mp hw).2]
      exact filter_subset _ _
    have hQ : (univ.filter (fun ω:TiltBits P=>prefixTilt S ω=A))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hw
      apply hA
      rw [←(mem_filter.mp hw).2]
      exact filter_subset _ _
    simp [hP,hQ,eventProb]

/-- Upper reciprocal likelihood normalizer from the same Mertens input. -/
theorem upper_likelihood_product (hM:MertensRecipQuant) :
    ∃ c:ℝ,0<c ∧ ∀ j:ℕ, (∏ p∈lowerPrimes j,(1+1/(p:ℝ)))≤c*Real.exp (j:ℝ) := by
  obtain ⟨B,K,hK0,hK⟩:=hM
  refine ⟨Real.exp (B+K),Real.exp_pos _,?_⟩
  intro j
  have he : (1:ℝ)≤Real.exp (j:ℝ) := Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)
  have hl : Real.log 2≤Real.exp (j:ℝ) := (by linarith [Real.log_two_lt_d9] : Real.log 2≤1).trans he
  have H := hK (Real.exp (j:ℝ)) hl
  rw [Real.log_exp] at H
  have hdiv : K/(Real.exp (j:ℝ))^2≤K := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hK0 (show 0≤(Real.exp (j:ℝ))^2-1 by nlinarith)]
  have hrec : primeRecipLog (Real.exp (j:ℝ))≤(j:ℝ)+B+K := by
    linarith [(abs_le.mp H).2]
  have hp (p:ℕ) (hp:p∈lowerPrimes j) : 0<(p:ℝ) := by exact_mod_cast (mem_logPrimes.mp hp).1.pos
  have hlog : Real.log (∏ p∈lowerPrimes j,(1+1/(p:ℝ)))≤primeRecipLog (Real.exp (j:ℝ)) := by
    rw [Real.log_prod (fun (p:ℕ) hp'=>show 1+1/(p:ℝ)≠0 by have:=hp p hp';positivity)]
    apply sum_le_sum
    intro p hp'
    have hh := Real.log_le_sub_one_of_pos (show 0<1+1/(p:ℝ) by have:=hp p hp';positivity)
    linarith
  have hprod : 0<∏ p∈lowerPrimes j,(1+1/(p:ℝ)) :=
    prod_pos (fun p hp'=>by have:=hp p hp';positivity)
  have H' := Real.exp_le_exp.mpr (hlog.trans hrec)
  rw [Real.exp_log hprod,show (j:ℝ)+B+K=(B+K)+(j:ℝ) by ring,Real.exp_add] at H'
  exact H'

def maskLogCount {P:Finset ℕ} (j:ℕ) (A:Finset P) : ℝ :=
  Real.log 2*(A.card:ℝ)-(j:ℝ)

def primeY {P:Finset ℕ} (ω:PrimeBits P) (j:ℕ) : ℝ :=
  maskLogCount j (prefixPrime (tiltPrefix P j) ω)

theorem tiltY_mask {P:Finset ℕ} (ω:TiltBits P) (j:ℕ) :
    tiltY ω j=maskLogCount j (prefixTilt (tiltPrefix P j) ω) := by
  unfold tiltY maskLogCount
  rw [tiltN_prefixMask]

theorem likelihoodFactor_exp_cancel (P:Finset ℕ) (S A:Finset P) (j:ℕ) :
    likelihoodFactor P S A*Real.exp (maskLogCount j A) =
      (∏i∈S,(1+1/(i.val:ℝ)))*Real.exp (-(j:ℝ)) := by
  unfold likelihoodFactor maskLogCount
  have he: (1/2:ℝ)^A.card=Real.exp (-(Real.log 2*(A.card:ℝ))) := by
    rw [Real.exp_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num:0<(2:ℝ))]
    simp
  rw [he,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem upper_prefix_weight (T j:ℕ) (hj:j≤T)
    (c:ℝ) (hc:∀j:ℕ,(∏ p∈lowerPrimes j,(1+1/(p:ℝ)))≤c*Real.exp (j:ℝ))
    (g:Finset (lowerPrimes T)→ℝ) (hg:∀A,0≤g A) :
    expect (fun ω:PrimeBits (lowerPrimes T)=>g (prefixPrime (tiltPrefix (lowerPrimes T) j) ω)*Real.exp (primeY ω j))
      ≤ c*expect (fun ω:TiltBits (lowerPrimes T)=>g (prefixTilt (tiltPrefix (lowerPrimes T) j) ω)) := by
  let P:=lowerPrimes T
  let S:=tiltPrefix P j
  change expect (fun ω:PrimeBits P=>g (prefixPrime S ω)*Real.exp (maskLogCount j (prefixPrime S ω)))≤_
  rw [prefix_weighted_likelihood P (fun i=>(mem_logPrimes.mp i.property).1.pos) S
    (fun A=>g A*Real.exp (maskLogCount j A)),←ErdosHall.expect_mul]
  apply expect_mono
  intro ω
  let A:=prefixTilt S ω
  change likelihoodFactor P S A*(g A*Real.exp (maskLogCount j A))≤c*g A
  calc
    _ = (likelihoodFactor P S A*Real.exp (maskLogCount j A))*g A := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (hg A)
      rw [likelihoodFactor_exp_cancel,tiltPrefix_prod hj]
      calc
        _ ≤ (c*Real.exp (j:ℝ))*Real.exp (-(j:ℝ)) :=
          mul_le_mul_of_nonneg_right (hc j) (Real.exp_nonneg _)
        _ = c := by rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

/-- All earlier mask counts are recoverable from the current prefix. -/
def maskCross {P:Finset ℕ} (B:ℝ) (j:ℕ) (A:Finset P) : Prop :=
  B≤maskLogCount j A ∧ ∀ l<j,maskLogCount l (tiltPrefix P l∩A)<B

theorem prime_cross_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:PrimeBits P) :
    crossAt primeY B ω j↔ maskCross B j (prefixPrime (tiltPrefix P j) ω) := by
  unfold crossAt maskCross primeY
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro l hl
    rw [←prefixPrime_inter ω (tiltPrefix_mono P hl.le)]
    exact h' l hl
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro l hl
    rw [prefixPrime_inter ω (tiltPrefix_mono P hl.le)]
    exact h' l hl

theorem tilt_cross_mask {P:Finset ℕ} (B:ℝ) (j:ℕ) (ω:TiltBits P) :
    crossAt tiltY B ω j↔ maskCross B j (prefixTilt (tiltPrefix P j) ω) := by
  unfold crossAt maskCross
  simp_rw [tiltY_mask]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro l hl
    rw [←prefixTilt_inter ω (tiltPrefix_mono P hl.le)]
    exact h' l hl
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    intro l hl
    rw [prefixTilt_inter ω (tiltPrefix_mono P hl.le)]
    exact h' l hl

theorem cross_event_disjoint {Ω:Type*} [Fintype Ω] [DecidableEq Ω] (Y:Ω→ℕ→ℝ) (B:ℝ) :
    Pairwise (fun i j=>Disjoint (univ.filter (fun ω=>crossAt Y B ω i)) (univ.filter (fun ω=>crossAt Y B ω j))) := by
  intro i j hij
  rw [disjoint_left]
  intro ω hi hj
  exact hij (crossAt_unique (mem_filter.mp hi).2 (mem_filter.mp hj).2)

theorem upper_hit_prob (T:ℕ) (B c:ℝ)
    (hc:0≤c) (hprod:∀j:ℕ,(∏p∈lowerPrimes j,(1+1/(p:ℝ)))≤c*Real.exp (j:ℝ)) :
    eventProb (univ.filter fun ω:PrimeBits (lowerPrimes T)=>∃j≤T,B≤primeY ω j)≤c*Real.exp (-B) := by
  let P:=lowerPrimes T
  let E (j:ℕ) : Finset (PrimeBits P) := univ.filter (fun ω=>crossAt primeY B ω j)
  let F (j:ℕ) : Finset (TiltBits P) := univ.filter (fun ω=>crossAt tiltY B ω j)
  have hE : (univ.filter fun ω:PrimeBits P=>∃j≤T,B≤primeY ω j)=(range (T+1)).biUnion E := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_range,E]
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨l,hl,hcross⟩:=crossAt_exists primeY B ω j h
      exact ⟨l,by omega,hcross⟩
    · rintro ⟨j,hj,h⟩
      exact ⟨j,by omega,h.1⟩
  have hcompare (j:ℕ) (hj:j≤T) : eventProb (E j)≤c*Real.exp (-B)*eventProb (F j) := by
    let S:=tiltPrefix P j
    let g (A:Finset P) : ℝ := if maskCross B j A then 1 else 0
    have eP : (fun ω:PrimeBits P=>g (prefixPrime S ω))=ind (E j) := by
      funext ω
      simp [g,S,ind,E,prime_cross_mask]
    have eQ : (fun ω:TiltBits P=>g (prefixTilt S ω))=ind (F j) := by
      funext ω
      simp [g,S,ind,F,tilt_cross_mask]
    have H:=prefix_weighted_likelihood P (fun i=>(mem_logPrimes.mp i.property).1.pos) S g
    rw [eP,expect_ind] at H
    rw [←expect_ind (F j),←ErdosHall.expect_mul,H]
    apply expect_mono
    intro ω
    let A:=prefixTilt S ω
    change likelihoodFactor P S A*g A≤c*Real.exp (-B)*ind (F j) ω
    by_cases hw:ω∈F j
    · have hmc : maskCross B j A := (tilt_cross_mask B j ω).mp ((mem_filter.mp hw).2)
      have hY : B≤maskLogCount j A := hmc.1
      simp only [g,hmc,ite_true,mul_one,ind,hw]
      have hp := hprod j
      rw [←tiltPrefix_prod hj] at hp
      have hh := likelihoodFactor_exp_cancel P S A j
      have Hf : likelihoodFactor P S A ≤ c*Real.exp (-(maskLogCount j A)) := by
        apply (le_of_mul_le_mul_right ?_ (Real.exp_pos (maskLogCount j A)))
        rw [hh,mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
        calc
          _ ≤ (c*Real.exp (j:ℝ))*Real.exp (-(j:ℝ)) := mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
          _ = c := by rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      exact Hf.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc)
    · have hmc : ¬maskCross B j A := fun h=>hw (mem_filter.mpr ⟨mem_univ _,(tilt_cross_mask B j ω).mpr h⟩)
      simp [g,hmc,ind,hw]
  rw [hE,eventProb_disjoint_union E T (cross_event_disjoint (primeY (P:=P)) B)]
  calc
    _ ≤ ∑ j∈range (T+1),c*Real.exp (-B)*eventProb (F j) :=
      sum_le_sum (fun j hj=>hcompare j (by have:=mem_range.mp hj;omega))
    _ = c*Real.exp (-B)*eventProb ((range (T+1)).biUnion F) := by rw [←mul_sum,eventProb_disjoint_union F T (cross_event_disjoint (tiltY (P:=P)) B)]
    _ ≤ _ := by
      have h := eventProb_mono (subset_univ ((range (T+1)).biUnion F))
      have hu : eventProb (univ:Finset (TiltBits P))=1 := by
        unfold eventProb
        rw [card_univ,div_self (by positivity)]
      rw [hu] at h
      simpa using mul_le_mul_of_nonneg_left h (by positivity : 0≤c*Real.exp (-B))

#print axioms prefix_weighted_likelihood
#print axioms upper_likelihood_product
#print axioms upper_prefix_weight
#print axioms upper_hit_prob
end
end Occupancy

