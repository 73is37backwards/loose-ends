module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.PrimeBits
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshCandidate
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

def emptyMass (P : Finset ℕ) : ℝ := ∏ i : P, (1 - (1:ℝ)/i.val)

theorem emptyMass_nonneg (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val) : 0≤emptyMass P := by
  unfold emptyMass
  apply Finset.prod_nonneg
  intro i _
  have hi : (2:ℝ) ≤ i.val := by exact_mod_cast hp i
  exact sub_nonneg.mpr ((div_le_one₀ (by linarith)).2 (by linarith))

theorem selected_pair_mass (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val) (i j:P) (hij:i≠j) :
    eventProb (Finset.univ.filter (fun ω:PrimeBits P=>selectedIndices ω={i,j})) =
    emptyMass P * (1/((i.val:ℝ)-1)) * (1/((j.val:ℝ)-1)) := by
  classical
  rw [selected_subset_probability P (fun i=>(by have:=hp i; omega))]
  let A : Finset P := {i,j}
  change (∏ x:P, if x∈A then (1:ℝ)/x.val else 1-(1:ℝ)/x.val)=_
  have hfac : ∀ x:P, (if x∈A then (1:ℝ)/x.val else 1-(1:ℝ)/x.val) =
      (1-(1:ℝ)/x.val)*(if x∈A then 1/((x.val:ℝ)-1) else 1) := by
    intro x
    have hx : (2:ℝ)≤x.val := by exact_mod_cast hp x
    by_cases h : x∈A
    · simp only [ite_eq_left h]
      field_simp [show (x.val:ℝ)≠0 by linarith,show (x.val:ℝ)-1≠0 by linarith]
    · simp [h]
  simp_rw [hfac,Finset.prod_mul_distrib,Finset.prod_ite_mem_eq]
  rw [show A={i,j} from rfl,Finset.prod_insert (by simpa using hij),Finset.prod_singleton]
  unfold emptyMass
  ring

theorem selected_pair_lower (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val) (i j:P) (hij:i≠j) :
    emptyMass P*((1:ℝ)/i.val)*((1:ℝ)/j.val) ≤
      eventProb (Finset.univ.filter (fun ω:PrimeBits P=>selectedIndices ω={i,j})) := by
  rw [selected_pair_mass P hp i j hij]
  have hi : (2:ℝ) ≤ i.val := by exact_mod_cast hp i
  have hj : (2:ℝ) ≤ j.val := by exact_mod_cast hp j
  have H (x:ℝ) (hx:2≤x) : 1/x ≤ 1/(x-1) := by
    apply div_le_div_iff₀ (by linarith) (by linarith) |>.2
    linarith
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (H _ hi) (emptyMass_nonneg P hp)
  · exact H _ hj
  · positivity
  · exact mul_nonneg (emptyMass_nonneg P hp) (div_nonneg zero_le_one (by linarith))

def successPairs {P:Finset ℕ} (R:Finset P) (Q:P→Finset P) : Finset (P×P) :=
  (R ×ˢ Finset.univ).filter (fun ij=>ij.2∈Q ij.1)

def pairEvent {P:Finset ℕ} (ij:P×P) : Finset (PrimeBits P) :=
  Finset.univ.filter (fun ω=>selectedIndices ω={ij.1,ij.2})

def freshSuccess {P:Finset ℕ} (R:Finset P) (Q:P→Finset P) : Finset (PrimeBits P) :=
  (successPairs R Q).biUnion pairEvent

theorem successPairs_mem {P:Finset ℕ} {R:Finset P} {Q:P→Finset P} {ij:P×P} :
    ij∈successPairs R Q ↔ ij.1∈R ∧ ij.2∈Q ij.1 := by simp [successPairs]

theorem freshSuccess_lower (P:Finset ℕ) (hp:∀ i : P, 2 ≤ i.val) (R:Finset P)
    (Q:P→Finset P) (horder:∀ i∈R,∀ j∈Q i,i.val<j.val)
    (b:ℝ) (hb:∀i∈R,b≤∑ j∈Q i,(1:ℝ)/j.val) :
    emptyMass P*(∑ i∈R,(1:ℝ)/i.val)*b ≤ eventProb (freshSuccess R Q) := by
  classical
  have hd : (↑(successPairs R Q):Set (P×P)).PairwiseDisjoint pairEvent := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro ω hxω hyω
    have he : ({x.1,x.2}:Finset P)={y.1,y.2} := (Finset.mem_filter.mp hxω).2.symm.trans (Finset.mem_filter.mp hyω).2
    have hx' := successPairs_mem.mp hx
    have hy' := successPairs_mem.mp hy
    have hxlt:=horder x.1 hx'.1 x.2 hx'.2
    have hylt:=horder y.1 hy'.1 y.2 hy'.2
    have h₁ : x.1=y.1 ∨ x.1=y.2 := by
      have H : x.1∈({y.1,y.2}:Finset P) := by rw [←he];simp
      simpa using H
    have h₂ : x.2=y.1 ∨ x.2=y.2 := by
      have H : x.2∈({y.1,y.2}:Finset P) := by rw [←he];simp
      simpa using H
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
    · rw [h₁,h₂] at hxlt; omega
    · exact hxy (Prod.ext h₁ h₂)
    · rw [h₁,h₂] at hxlt; omega
    · rw [h₁,h₂] at hxlt; omega
  have he : eventProb (freshSuccess R Q) =
      ∑ ij∈successPairs R Q,eventProb (pairEvent ij) := by
    unfold freshSuccess eventProb
    rw [Finset.card_biUnion hd,Nat.cast_sum,Finset.sum_div]
  rw [he]
  have hsum : (∑ ij∈successPairs R Q,emptyMass P*(1/(ij.1.val:ℝ))*(1/(ij.2.val:ℝ))) =
      ∑ i∈R, emptyMass P*(1/(i.val:ℝ))*(∑ j∈Q i,1/(j.val:ℝ)) := by
    unfold successPairs
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    simp only
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]
  calc
    _ = ∑ i∈R,emptyMass P*(1/(i.val:ℝ))*b := by
      rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ ∑ i∈R,emptyMass P*(1/(i.val:ℝ))*(∑ j∈Q i,1/(j.val:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left (hb i hi)
      exact mul_nonneg (emptyMass_nonneg P hp) (by positivity)
    _ = _ := hsum.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ij hij
      have H:=successPairs_mem.mp hij
      exact selected_pair_lower P hp ij.1 ij.2 (fun h=>by have:=horder ij.1 H.1 ij.2 H.2; rw [h] at this; omega)

#print axioms selected_pair_mass
#print axioms freshSuccess_lower
end
end Occupancy

