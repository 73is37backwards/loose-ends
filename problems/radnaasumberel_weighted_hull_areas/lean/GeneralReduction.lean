module

public import problems.radnaasumberel_weighted_hull_areas.lean.LabelReduction

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]

/-- A redundant support point can be moved to one of the existing points with no loss
    of the convex objective or hull area, while strictly shrinking the support. -/
theorem collapse_redundant_objective (F:(ι→P)→ℝ)
    (hf:∀ (p:ι→P) b,ConvexOn ℝ univ (fun z=>F (move p b z))) (p:ι→P) {b:P} (hb:b∈support p)
    (hc:b∈convexHull ℝ (↑((support p).erase b):Set P)) :
    ∃ q:ι→P, (support q).card<(support p).card ∧
      labelHull q=labelHull p ∧ F p≤F q := by
  classical
  let S:Finset P := (support p).erase b
  have hS:S.Nonempty := by
    by_contra! h
    have he:S=∅ := h
    rw [show (support p).erase b=S from rfl,he,Finset.coe_empty,convexHull_empty] at hc
    exact hc
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S (fun z=>F (move p b z)) hS
  let q := move p b z
  have hq:support q=S := by
    unfold q; rw [support_move p hb,show (support p).erase b=S from rfl,Finset.insert_eq_of_mem hz]
  have he: labelHull q=labelHull p := by
    unfold labelHull hullArea
    rw [hq,show S=(support p).erase b from rfl,hull_erase_redundant _ hc]
  have hc' : (support q).card < (support p).card := by
    rw [hq,show S=(support p).erase b from rfl]
    exact Finset.card_erase_lt_of_mem hb
  have hsub : (↑S:Set P) ⊆ {x∈(univ:Set P) | F (move p b x)≤F q} := by
    intro x hx; exact ⟨mem_univ _,hmax x hx⟩
  have hconv := (hf p b).convex_le (F q)
  have H := convexHull_min hsub hconv hc
  have H' : F (move p b b)≤F q := H.2
  rw [move_same] at H'
  exact ⟨q,hc',he,H'⟩

/-- Whenever more than three support points remain, a slide followed by a collapse
    (or a collapse alone) keeps hull area, does not decrease the chosen convex relocation objective,
    and strictly reduces the finite support. -/
theorem reduce_support_objective (F:(ι→P)→ℝ)
    (hf:∀ (p:ι→P) b,ConvexOn ℝ univ (fun z=>F (move p b z))) (p:ι→P) (hc:3<(support p).card) :
    ∃ q:ι→P, (support q).card<(support p).card ∧
      labelHull q=labelHull p ∧ F p≤F q := by
  classical
  let S:=support p
  by_cases hirr:∀ b∈S,b∉convexHull ℝ (↑(S.erase b):Set P)
  · obtain ⟨b,hb,z,hobj,harea,hz,q,hq,hred⟩:=geometric_slide S hc hirr
      (fun b z=>F (move p b z)) (hf p)
    let p1:=move p b z
    have hs1:support p1=insert z (S.erase b):=support_move p hb
    have hcard1:(support p1).card=(support p).card := by
      rw [hs1,Finset.card_insert_of_notMem hz,Finset.card_erase_of_mem hb]
      have hn:0<S.card:=Finset.card_pos.mpr ⟨b,hb⟩
      change S.card-1+1=S.card
      omega
    have harea1:labelHull p1=labelHull p := by
      unfold labelHull
      rw [hs1,Finset.coe_insert]
      exact harea
    have hobj1:F p≤F p1 := by
      rw [move_same] at hobj
      exact hobj
    have hq1:q∈support p1:=by rw [hs1]; exact Finset.mem_insert_of_mem hq
    have hne:q≠z := by intro H; exact hz (H ▸ hq)
    have he : (support p1).erase q=insert z ((S.erase b).erase q) := by
      rw [hs1]
      ext x
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨hn,rfl|hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hn,hx⟩
      · rintro (rfl|⟨hn,hx⟩)
        · exact ⟨Ne.symm hne,Or.inl rfl⟩
        · exact ⟨hn,Or.inr hx⟩
    have hred' : q∈convexHull ℝ (↑((support p1).erase q):Set P) := by
      rw [he,Finset.coe_insert]; exact hred
    obtain ⟨p2,hcard2,harea2,hobj2⟩:=collapse_redundant_objective F hf p1 hq1 hred'
    exact ⟨p2,hcard2.trans_eq hcard1,harea2.trans harea1,hobj1.trans hobj2⟩
  · push Not at hirr
    obtain ⟨b,hb,hred⟩:=hirr
    exact collapse_redundant_objective F hf p hb hred


private theorem objective_reduce_aux (F:(ι→P)→ℝ)
    (hf:∀ (p:ι→P) b,ConvexOn ℝ univ (fun z=>F (move p b z)))
    (m:ℕ) (p:ι→P) (hm:(support p).card=m) :
    ∃ q:ι→P, (support q).card≤3 ∧ labelHull q=labelHull p ∧ F p≤F q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases h : (support p).card≤3
    · exact ⟨p,h,rfl,le_rfl⟩
    obtain ⟨q,hcard,harea,hobj⟩:=reduce_support_objective F hf p (by omega)
    obtain ⟨r,hcard',harea',hobj'⟩:=ih _ (by omega : (support q).card<m) q rfl
    exact ⟨r,hcard',harea'.trans harea,hobj.trans hobj'⟩

/-- Universal planar support-reduction: every objective convex under relocation of
    all labels at any one location can only increase when that family's support is
    reduced to at most three points while preserving convex-hull area. -/
theorem convex_relocation_reduce_to_three (F:(ι→P)→ℝ)
    (hf:∀ (p:ι→P) b,ConvexOn ℝ univ (fun z=>F (move p b z))) (p:ι→P) :
    ∃ q:ι→P, (support q).card≤3 ∧ labelHull q=labelHull p ∧ F p≤F q :=
  objective_reduce_aux F hf _ p rfl

#print axioms convex_relocation_reduce_to_three
end Radnaasumberel
