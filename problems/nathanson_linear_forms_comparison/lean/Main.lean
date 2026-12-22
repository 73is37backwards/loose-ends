module

public import problems.nathanson_linear_forms_comparison.lean.LocalCore
public import problems.nathanson_linear_forms_comparison.lean.BudgetAsymptotic
public import problems.nathanson_linear_forms_comparison.lean.Normalized

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option maxHeartbeats 1500000

/-- For all sufficiently large primes, one linear form hits every residue
and the other misses the residue one. -/
theorem prime_witnesses {h : ℕ} (hh : 3≤h) (u w : Fin h→ℤ)
    (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : ℚ),¬∀ i,(w i:ℚ)=c*(u (e i):ℚ)) :
    ∃ B0 : ℕ, ∀ p : ℕ,p.Prime → B0≤p →
      ∃ B : Finset (ZMod p),(∀ y,y∈linImage u B) ∧ (1:ZMod p)∉linImage w B := by
  classical
  obtain ⟨B0,hB0⟩ := good_moduli h (by omega) u w hu hw hn
  obtain ⟨B1,hB1⟩ := local_root_threshold h hh
  obtain ⟨B2,hB2⟩ := probability_budget_threshold h hh
    (Fintype.card (RepeatPatterns h)) (Fintype.card (Patterns h (4*h)))
  refine ⟨max (B0+1) (max B1 B2),?_⟩
  intro p hp hP
  obtain ⟨hu',hw',hn'⟩ := hB0 p (by omega)
  obtain ⟨hp0,hq0,hq1,hql,hqu,hcard,hoverlap⟩ := hB1 p (by omega)
  obtain ⟨L,rb,pb,hrb,hpb,hrep,hpat,hbud⟩ := hB2 p (by omega)
  exact local_core_from_root_numbers (L:=L) hh hp u w hu' hw' hn'
    rb pb hrb hpb hq0 hq1 hql hqu hcard hoverlap hrep hpat hbud

/-- Directed comparison, with rational nonproportionality as hypothesis. -/
theorem nathanson_directed_comparison {h : ℕ} (hh : 3≤h) (u w : Fin h→ℤ)
    (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : ℚ),¬∀ i,(w i:ℚ)=c*(u (e i):ℚ)) :
    ∃ A : Finset ℤ,(∀ z∈A,0<z) ∧ (linImage w A).card < (linImage u A).card := by
  obtain ⟨B,hB⟩ := prime_witnesses hh u w hu hw hn
  exact strict_comparison_from_prime_witnesses u w B hB

/-- Literal normalized form of Nathanson 2008, Problem 9. -/
theorem nathanson_problem9_normalized {h : ℕ} (hh : 3≤h) (u w : Fin h→ℤ)
    (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hgu : univ.gcd (fun i => (u i).natAbs)=1)
    (hgw : univ.gcd (fun i => (w i).natAbs)=1)
    (hn : ∀ e : Fin h ≃ Fin h,(¬∀ i,w i=u (e i)) ∧ (¬∀ i,w i= -u (e i))) :
    ∃ A : Finset ℤ,(∀ z∈A,0<z) ∧ (linImage w A).card < (linImage u A).card :=
  nathanson_directed_comparison hh u w hu hw (primitive_inequivalent_rat u w hgu hgw hn)

/-- Two strict directions on possibly different positive integer sets. -/
theorem nathanson_both_directions {h : ℕ} (hh : 3≤h) (u w : Fin h→ℤ)
    (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : ℚ),¬∀ i,(w i:ℚ)=c*(u (e i):ℚ)) :
    (∃ A : Finset ℤ,(∀ z∈A,0<z) ∧ (linImage w A).card < (linImage u A).card) ∧
    (∃ B : Finset ℤ,(∀ z∈B,0<z) ∧ (linImage u B).card < (linImage w B).card) := by
  refine ⟨nathanson_directed_comparison hh u w hu hw hn,?_⟩
  apply nathanson_directed_comparison hh w u hw hu
  intro e c hc
  have hc0 : c≠0 := by
    intro hcz
    let i : Fin h := ⟨0,by omega⟩
    have H := hc i
    rw [hcz,zero_mul] at H
    exact hu i (by exact_mod_cast H)
  apply hn e.symm c⁻¹
  intro i
  have H := hc (e.symm i)
  rw [e.apply_symm_apply] at H
  rw [H]
  field_simp

#print axioms prime_witnesses
#print axioms nathanson_directed_comparison
#print axioms nathanson_problem9_normalized
#print axioms nathanson_both_directions
end
end NathansonComparison
