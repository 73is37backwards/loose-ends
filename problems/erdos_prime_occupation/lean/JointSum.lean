module
public import problems.erdos_prime_occupation.lean.JointProbability
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

def windowPrime {P:Finset ℕ} (k:ℕ) (p:P) : Prop :=
  (k:ℝ)<Real.log (Real.log p.val) ∧ Real.log (Real.log p.val)<(k:ℝ)+1

def admissibleTuples (P:Finset ℕ) {r:ℕ} (k:Fin r→ℕ) : Finset (Fin r→P) :=
  univ.filter (fun q=>∀ i,windowPrime (k i) (q i))

def windowHitEvent (P:Finset ℕ) {r:ℕ} (k:Fin r→ℕ) : Finset (PrimeBits P) :=
  univ.filter (fun ω=>∀ i,hitsAt (modelMask ω) (k i))

theorem admissible_strict {P:Finset ℕ} (hp:∀ p∈P,p.Prime)
    {r:ℕ} {k:Fin r→ℕ} (hk:StrictMono k) {q:Fin r→P}
    (h:q∈admissibleTuples P k) :
    StrictMono (fun i=>(q i).val) := by
  intro i j hij
  have H := (mem_filter.mp h).2
  have hi := (H i).2
  have hj := (H j).1
  have hkj : (k i:ℝ)+1≤k j := by exact_mod_cast (show k i+1≤k j from hk hij)
  by_contra hn
  change ¬ (q i).val < (q j).val at hn
  have hqp : (q j).val≤(q i).val := le_of_not_gt hn
  have hpos : 0<Real.log (q j).val := Real.log_pos (by exact_mod_cast (hp _ (q j).property).one_lt)
  have hqpR : ((q j).val:ℝ)≤(q i).val := by exact_mod_cast hqp
  have hp0 : 0<((q j).val:ℝ) := by exact_mod_cast (hp _ (q j).property).pos
  have he := Real.log_le_log hpos (Real.log_le_log hp0 hqpR)
  linarith

theorem windowHitEvent_eq_biUnion (P:Finset ℕ) {r:ℕ} (k:Fin r→ℕ) :
    windowHitEvent P k=(admissibleTuples P k).biUnion (fun q=>chosenRankEvent q k) := by
  ext ω
  simp only [windowHitEvent,mem_filter,mem_univ,true_and,mem_biUnion]
  constructor
  · intro H
    have H' (i:Fin r) : ∃ q:P,chosen ω q ∧ rankLE (modelMask ω) q.val=k i ∧ windowPrime (k i) q := by
      obtain ⟨p,hp,hk,hl⟩:=H i
      let q:P:=⟨p,modelMask_subset ω hp⟩
      exact ⟨q,(modelMask_iff_chosen ω q).mp hp,hk,by simpa only [windowPrime,hit,hk] using hl⟩
    let q : Fin r→P := fun i=>Classical.choose (H' i)
    have hq (i:Fin r) := Classical.choose_spec (H' i)
    exact ⟨q,mem_filter.mpr ⟨mem_univ _,fun i=>(hq i).2.2⟩,
      mem_filter.mpr ⟨mem_univ _,fun i=>⟨(hq i).1,(hq i).2.1⟩⟩⟩
  · rintro ⟨q,hq,hω⟩ i
    have hh := (mem_filter.mp hω).2 i
    have hw := (mem_filter.mp hq).2 i
    exact ⟨(q i).val,(modelMask_iff_chosen ω (q i)).mpr hh.1,hh.2,
      by simpa only [hit,hh.2,windowPrime] using hw⟩

theorem chosenRankEvent_disjoint (P:Finset ℕ) {r:ℕ} (k:Fin r→ℕ)
    {q q':Fin r→P} (hqq:q≠q') :
    Disjoint (chosenRankEvent q k) (chosenRankEvent q' k) := by
  apply Finset.disjoint_left.mpr
  intro ω h h'
  apply hqq
  funext i
  have a := (mem_filter.mp h).2 i
  have b := (mem_filter.mp h').2 i
  exact Subtype.ext (rankLE_injOn (modelMask ω)
    ((modelMask_iff_chosen ω (q i)).mpr a.1)
    ((modelMask_iff_chosen ω (q' i)).mpr b.1) (a.2.trans b.2.symm))

theorem windowHitEvent_prob (P:Finset ℕ) (hp:∀ p∈P,p.Prime)
    {r:ℕ} (k:Fin r→ℕ) (hk:StrictMono k) (hkpos:∀ i,0 < k i) :
    eventProb (windowHitEvent P k) =
      ∑ q∈admissibleTuples P k, ∏ i,(1/(q i).val:ℝ)*
        eventProb (openCountEvent P (prevValue (fun j=>(q j).val) i) (q i).val (gapSize k i-1)) := by
  rw [windowHitEvent_eq_biUnion]
  have H : eventProb ((admissibleTuples P k).biUnion (fun q=>chosenRankEvent q k)) =
      ∑ q∈admissibleTuples P k,eventProb (chosenRankEvent q k) := by
    unfold eventProb
    rw [card_biUnion]
    · push_cast
      rw [sum_div]
    · intro q _ q' _ hqq
      exact chosenRankEvent_disjoint P k hqq
  rw [H]
  exact sum_congr rfl fun q hq=>chosenRankEvent_prob hp q k (admissible_strict hp hk hq) hk hkpos

#print axioms windowHitEvent_prob
end
end PrimeOccupation

