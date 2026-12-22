module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.TailWitness
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshSchedule
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioGoodPast
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioDivisors
public import Mathlib.Tactic

@[expose] public section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

/-- All fixed prime shifts have a finite squarefree signed-ratio witness
almost surely beyond every finite prime-value cutoff. This closes the
probabilistic shifted-ratio argument with only the published quantitative
reciprocal-prime Mertens estimate as an external analytic hypothesis. -/
theorem all_prime_tail_witnesses (hM:MertensRecipQuant) (e:ℕ≃Nat.Primes) :
    ∀ᵐ v ∂geometricPrimeModel (fun i:ℕ=>(e i).val) (fun i=>(e i).property.two_le),
      ∀ H p:ℕ,2≤H→2≤p→TailWitness e v H p := by
  apply all_tail_witness_ae e
  intro H p hH hp ε hε
  have hη : 0<Real.log 2/4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc : Real.log 2/4<Real.log p := by
    have H : Real.log 2≤Real.log (p:ℝ) := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp)
    linarith
  apply shifted_ratio_probability hM H hH (Real.log p) (Real.log 2/4) hη hc _ ε hε
  intro δ hδ
  obtain ⟨b,hb,w,hw,t0,ht0,H⟩:=ratio_good_past H hH (Real.log 2/4) δ hη hδ hM
  exact ⟨b,(w:ℝ),t0,hb,by exact_mod_cast hw,H⟩

def maskBits (P:Finset ℕ) (hp:∀ i:P,2 ≤ i.val) (A:Finset P) : PrimeBits P :=
  fun i=>if i∈A then ⟨0,by have:=hp i;omega⟩ else ⟨1,by have:=hp i;omega⟩

theorem maskBits_selected (P:Finset ℕ) (hp:∀ i:P,2 ≤ i.val) (A:Finset P) :
    selectedIndices (maskBits P hp A)=A := by
  ext i
  simp only [selectedIndices,Finset.mem_filter,Finset.mem_univ,true_and,chosen,maskBits]
  by_cases h : i∈A <;> simp [h]

theorem mask_center_divisor_pair (P:Finset ℕ) (hp:∀i:P,i.val.Prime) (A:Finset P) (x:ℝ)
    (hx:x∈maskCenters A) :
    ∃ d d':ℕ,0<d ∧ 0<d' ∧ Squarefree (d*d') ∧
      d*d'∣∏ i∈A,i.val ∧ x=Real.log d'-Real.log d := by
  let ω:=maskBits P (fun i=>(hp i).two_le) A
  have he : selectedIndices ω=A := maskBits_selected _ _ _
  have hx' : x∈ratioCenters P ω := by rwa [←maskCenters_eq,he]
  obtain ⟨d,d',hd,hd',hsq,hdiv,heq⟩:=signedShift_squarefree_pair P ω x hp hx'
  refine ⟨d,d',hd,hd',hsq,?_,heq⟩
  simpa [selectedProduct,he] using hdiv

/-- A tail witness is realized by two actual coprime squarefree divisors
of the product of the selected tail primes. -/
theorem tailWitness_divisors (e:ℕ≃Nat.Primes) (v:ℕ→ℕ) (H p:ℕ)
    (h:TailWitness e v H p) :
    ∃ t:ℝ,∃ d d':ℕ,0<d ∧ 0<d' ∧ Squarefree (d*d') ∧
      d*d'∣∏ i∈selectedExp (primeRestrict e (tailPrimes H t) (fun _p hp=>(mem_tailPrimes.mp hp).1) v),i.val ∧
      |Real.log d'-Real.log d-Real.log p|≤Real.log 2/4 := by
  obtain ⟨t,a,ha,hd⟩:=h
  obtain ⟨d,d',h1,h2,hsq,hdiv,heq⟩:=mask_center_divisor_pair (tailPrimes H t)
    (fun i=>(mem_tailPrimes.mp i.property).1) _ a ha
  exact ⟨t,d,d',h1,h2,hsq,hdiv,by simpa [heq] using hd⟩

#print axioms all_prime_tail_witnesses
#print axioms tailWitness_divisors
end
end Occupancy

