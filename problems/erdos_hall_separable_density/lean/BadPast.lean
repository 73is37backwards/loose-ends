module

public import problems.erdos_hall_separable_density.lean.PrimeModel
public import problems.erdos_hall_separable_density.lean.Past

@[expose] public section
namespace ErdosHall
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000

theorem badPast_probability {P : Finset ℕ} {cap Y C : ℕ}
    (hP : ∀ i : ↑P, i.val.Prime) (hcover : primesUpTo Y ⊆ P)
    (hY : 2≤Y) (hcap : 1≤cap) (hC : 0<C) (D ε : ℝ) (hε : 0<ε)
    (hWeight : (∑ p∈primesUpTo Y, Real.log (p:ℝ)/((p:ℝ)-1))≤D*Real.log (Y:ℝ))
    (hμ4 : 4≤oneMean Y) (hμ : 4≤ε*oneMean Y) :
    eventProb (badPast P cap Y C)≤D/(C:ℝ)+ε := by
  classical
  let : ∀ i : ↑P, Nonempty (Fin (i.val^(cap+1))) :=
    fun i => ⟨⟨0,pow_pos (hP i).pos _⟩⟩
  let p : Small P Y → ℕ := fun i=>i.val.val
  let V : Small P Y → PrimeModel P cap → ℕ := fun i ω=>valAt ω i.val
  let E : Small P Y → Finset (PrimeModel P cap) := fun i=>oneAt i.val
  let A : Finset (PrimeModel P cap) := univ.filter (fun ω=>Y^C < ∏ i,p i^V i ω)
  let B : Finset (PrimeModel P cap) := univ.filter (fun ω=>¬∃ i j : Small P Y, i≠j ∧ ω∈E i ∧ ω∈E j)
  have hA : eventProb A ≤ D/(C:ℝ) := by
    apply big_past_probability p V (cap+1) Y C D
      (fun i=>(hP i.val).two_le) (fun i ω=>valAt_le i.val (hP i.val) ω) hY hC
    · intro i k _ hk
      have H : univ.filter (fun ω=>k≤V i ω) = tailAt (cap:=cap) i.val k := by
        ext ω
        simp only [mem_filter,mem_univ,true_and]
        exact (tailAt_mem i.val (hP i.val) k hk ω).symm
      rw [H,tailAt_mass hP i.val k hk]
    · change (∑ i : Small P Y,Real.log (i.val.val:ℝ)/((i.val.val:ℝ)-1))≤_
      rw [sum_small_eq hP hcover (fun q : ℕ => Real.log (q:ℝ)/((q:ℝ)-1))]
      exact hWeight
  have hE : ∑ i,eventProb (E i)=oneMean Y := by
    unfold E oneMean
    simp_rw [oneAt_mass hP _ hcap]
    exact sum_small_eq hP hcover (fun q : ℕ => (1-1/(q:ℝ))/(q:ℝ))
  have hind (i j : Small P Y) (hij:i≠j) :
      eventProb (E i∩E j)=eventProb (E i)*eventProb (E j) := by
    exact coordEvent_independent hP i.val j.val (fun h => hij (Subtype.ext h)) _ _
  have hB : eventProb B≤ε := by
    have hh4 : 4≤∑ i,eventProb (E i) := by rw [hE]; exact hμ4
    have hhμ : 4≤ε*(∑ i,eventProb (E i)) := by rw [hE]; exact hμ
    have HH := two_one_failure_bound E hind ε hε hh4 hhμ
    apply le_trans (eventProb_mono ?_) HH
    intro ω hω
    simpa only [B,mem_filter,mem_univ,true_and] using hω
  have H : badPast P cap Y C=A∪B := by
    ext ω
    simp only [badPast,A,B,mem_union,mem_filter,mem_univ,true_and,p,V,E,
      oneAt_mem _ (hP _) hcap]
  rw [H]
  exact (eventProb_union_le A B).trans (add_le_add hA hB)

#print axioms badPast_probability
end
end ErdosHall

