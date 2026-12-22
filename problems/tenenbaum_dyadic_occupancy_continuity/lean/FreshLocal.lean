module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshPairs
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open MeasureTheory Set ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def shiftedPairWitness (P : Finset ℕ) (T : Finset ℝ) (c η : ℝ) : Finset (PrimeBits P) :=
    Finset.univ.filter (fun ω : PrimeBits P => ∃ p∈selectedIndices ω, ∃ q∈selectedIndices ω,
      p.val<q.val ∧ ∃ a∈T, |Real.log q.val-Real.log p.val-a-c|≤η)

/-- A good past supplies a uniformly positive conditional success probability
in a fresh block. All hypotheses about primes are explicit reciprocal-sum
and empty-product estimates, and all old-ratio geometry is proved above. -/
theorem fresh_shifted_success (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val)
    (T:Finset ℝ) (W c η b ρ σ:ℝ)
    (hη:0<η) (hc:η<c) (hW:c+η≤W) (hb:0<b) (_hρ:0≤ρ) (hσ:0≤σ)
    (hsym:∀ a∈T,-a∈T) (hbound:∀ a∈T,|a|≤W)
    (hvol:b*W≤volume.real (ratioCover η T))
    (hsmall:2*(c+3*η)≤b*W/2)
    (hP0:ρ≤emptyMass P)
    (hbase:σ≤∑ i∈Finset.univ.filter (fun i:P=>2*W< Real.log i.val ∧ Real.log i.val<3*W),(1:ℝ)/i.val)
    (hpnt : ∀ U V : ℝ, 2*W≤U → V≤4*W → V-U=2*η →
      |(∑ q∈Finset.univ.filter (fun q:P=>U<Real.log q.val ∧ Real.log q.val≤V),(1:ℝ)/q.val)-
        (Real.log V-Real.log U)|≤η/(4*W)) :
    ρ*σ*(b/96) ≤ eventProb (shiftedPairWitness P T c η) := by
  classical
  let : Nonempty (PrimeBits P) := ⟨fun i=>⟨0,by have:=hp i; omega⟩⟩
  have hW0 : 0<W := by linarith
  obtain ⟨S,hS,hsep,hbS,hcov⟩:=clipped_centers η c W hη hc hW T hsym hbound
  let R : Finset P := Finset.univ.filter (fun i=>2*W<Real.log i.val ∧ Real.log i.val<3*W)
  let Q : P→Finset P := fun i=>candidateSet Finset.univ (fun j=>Real.log j.val) (Real.log i.val) c η S
  have hsize : b/96≤(S.card:ℝ)*(η/(4*W)) := by
    have H := hvol.trans hcov
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<4*W)).2
    nlinarith
  have horder : ∀ i∈R,∀ j∈Q i,i.val<j.val := by
    intro i hi j hj
    obtain ⟨_,a,ha,h₁,h₂⟩ := candidate_mem.mp hj
    have ha':=(hbS a ha).1
    have hi0 : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by have:=hp i;omega)
    have hj0 : (0:ℝ) < j.val := by exact_mod_cast (show 0 < j.val by have:=hp j;omega)
    exact_mod_cast (Real.log_lt_log_iff hi0 hj0).mp (by linarith : Real.log i.val<Real.log j.val)
  have hQt : ∀ i∈R,b/96≤∑ j∈Q i,(1:ℝ)/j.val := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact hsize.trans (candidate_sum_lower Finset.univ (fun j:P=>Real.log j.val)
      (fun j:P=>(1:ℝ)/j.val) (Real.log i.val) c η W S hW0 hη hc hi'.1.le hi'.2.le hsep hbS hpnt)
  have H := freshSuccess_lower P hp R Q horder (b/96) hQt
  have hsub : freshSuccess R Q⊆shiftedPairWitness P T c η := by
    intro ω hω
    obtain ⟨ij,hij,hω⟩:=Finset.mem_biUnion.mp hω
    obtain ⟨hi,hj⟩:=successPairs_mem.mp hij
    have hw : selectedIndices ω={ij.1,ij.2} := (Finset.mem_filter.mp hω).2
    obtain ⟨_,a,ha,h₁,h₂⟩:=candidate_mem.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ij.1,?_,ij.2,?_,horder _ hi _ hj,a,hS ha,?_⟩
    · simp [hw]
    · simp [hw]
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply le_trans _ (H.trans (eventProb_mono hsub))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hbase' : σ≤∑ i∈R,(1:ℝ)/i.val := hbase
  exact mul_le_mul hP0 hbase' hσ (emptyMass_nonneg P hp)

#print axioms fresh_shifted_success
end
end Occupancy

