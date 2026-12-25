module

public import problems.radnaasumberel_weighted_hull_areas.lean.GeometryStep
public import problems.radnaasumberel_weighted_hull_areas.lean.LabelArea

@[expose] public section


noncomputable section
set_option maxHeartbeats 800000
open Set Finset
open scoped BigOperators
namespace Radnaasumberel

variable {ι:Type*} [Fintype ι]

/-- Whenever more than three support points remain, a slide followed by a collapse
    (or a collapse alone) keeps hull area, does not decrease the sum of triangle areas,
    and strictly reduces the finite support. -/
theorem reduce_support (p:ι→P) (hc:3<(support p).card) :
    ∃ q:ι→P, (support q).card<(support p).card ∧
      labelHull q=labelHull p ∧ orderedArea p≤orderedArea q := by
  classical
  let S:=support p
  by_cases hirr:∀ b∈S,b∉convexHull ℝ (↑(S.erase b):Set P)
  · obtain ⟨b,hb,z,hobj,harea,hz,q,hq,hred⟩:=geometric_slide S hc hirr
      (fun b z=>orderedArea (move p b z)) (orderedArea_move_convex p)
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
    have hobj1:orderedArea p≤orderedArea p1 := by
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
    obtain ⟨p2,hcard2,harea2,hobj2⟩:=collapse_redundant p1 hq1 hred'
    exact ⟨p2,hcard2.trans_eq hcard1,harea2.trans harea1,hobj1.trans hobj2⟩
  · push Not at hirr
    obtain ⟨b,hb,hred⟩:=hirr
    exact collapse_redundant p hb hred

#print axioms reduce_support
end Radnaasumberel
