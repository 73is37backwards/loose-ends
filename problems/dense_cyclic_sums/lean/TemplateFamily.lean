module
public import problems.dense_cyclic_sums.lean.TemplateUnion

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset

variable {P ι : Type*} [DecidableEq P] [DecidableEq ι]

/-- The different template indices have disjoint pair identifiers in each
part, while the three global parts are also disjoint. -/
structure TemplatePartDisjoint (s : Finset ι) (A B D : ι → Finset P) : Prop where
  x : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (A i) (A j)
  y : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (B i) (B j)
  z : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (D i) (D j)
  xy : Disjoint (s.biUnion A) (s.biUnion B)
  xz : Disjoint (s.biUnion A) (s.biUnion D)
  yz : Disjoint (s.biUnion B) (s.biUnion D)

def templateFamilyEdges (s : Finset ι) (A B D : ι → Finset P)
    (E F : ι → Finset (P×P)) : Finset (Edge P P) :=
  s.biUnion fun i => templateTriples (A i) (B i) (D i) (E i) (F i)

omit [DecidableEq ι] in
theorem templateFamilyEdges_card (s : Finset ι) (A B D FA FB FD : ι → Finset P)
    (E F : ι → Finset (P×P)) (m : ℕ)
    (hE : ∀ i∈s, RobustBipartiteTemplate (A i) (B i) (FA i) (FB i) m (E i))
    (hF : ∀ i∈s, RobustBipartiteTemplate (A i) (D i) (FA i) (FD i) m (F i))
    (hA : ∀ i∈s, (A i).card = 7*m) :
    (templateFamilyEdges s A B D E F).card ≤ s.card * (7*m*256^2) := by
  calc
    _ ≤ ∑ i ∈ s, (templateTriples (A i) (B i) (D i) (E i) (F i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, 7*m*256^2 := by
      apply sum_le_sum
      intro i hi
      simpa [hA i hi] using templateTriples_card (hE i hi) (hF i hi)
    _ = _ := by simp

omit [DecidableEq ι] in
private theorem template_union_sdiff_index (s : Finset ι) (A X : ι → Finset P)
    (hAX : ∀ i∈s, X i ⊆ A i) (hdisj : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (A i) (A j)) :
    s.biUnion (fun i => A i \ X i) = s.biUnion A \ s.biUnion X := by
  ext p
  simp only [mem_biUnion,mem_sdiff]
  constructor
  · rintro ⟨i,hi,hpa,hpx⟩
    refine ⟨⟨i,hi,hpa⟩,?_⟩
    rintro ⟨j,hj,hpj⟩
    by_cases h : i=j
    · subst j; exact hpx hpj
    · exact Finset.disjoint_left.mp (hdisj i hi j hj h) hpa (hAX j hj hpj)
  · rintro ⟨⟨i,hi,hpa⟩,hpx⟩
    exact ⟨i,hi,hpa,fun hp => hpx ⟨i,hi,hp⟩⟩

private theorem template_three_sdiff {A B D X Y Z : Finset P}
    (hX : X ⊆ A) (hY : Y ⊆ B) (hZ : Z ⊆ D)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) :
    (A\X) ∪ (B\Y) ∪ (D\Z) = (A∪B∪D) \ (X∪Y∪Z) := by
  ext p
  simp only [mem_union,mem_sdiff]
  constructor
  · rintro ((⟨ha,hx⟩|⟨hb,hy⟩)|⟨hd,hz⟩)
    · exact ⟨Or.inl (Or.inl ha),fun h => h.elim
        (fun h => h.elim hx (fun h => Finset.disjoint_left.mp hAB ha (hY h)))
        (fun h => Finset.disjoint_left.mp hAD ha (hZ h))⟩
    · exact ⟨Or.inl (Or.inr hb),fun h => h.elim
        (fun h => h.elim (fun h => Finset.disjoint_left.mp hAB (hX h) hb) hy)
        (fun h => Finset.disjoint_left.mp hBD hb (hZ h))⟩
    · exact ⟨Or.inr hd,fun h => h.elim
        (fun h => h.elim (fun h => Finset.disjoint_left.mp hAD (hX h) hd)
          (fun h => Finset.disjoint_left.mp hBD (hY h) hd)) hz⟩
  · rintro ⟨((ha|hb)|hd),h⟩
    · exact Or.inl (Or.inl ⟨ha,fun hx => h (Or.inl (Or.inl hx))⟩)
    · exact Or.inl (Or.inr ⟨hb,fun hy => h (Or.inl (Or.inr hy))⟩)
    · exact Or.inr ⟨hd,fun hz => h (Or.inr hz)⟩

omit [DecidableEq ι] in
private theorem template_image_union {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (V : ι → Finset α) (f : α → β) :
    (s.biUnion V).image f = s.biUnion (fun i => (V i).image f) := by
  ext p
  simp only [mem_image,mem_biUnion]
  constructor
  · rintro ⟨x,⟨i,hi,hx⟩,rfl⟩
    exact ⟨i,hi,x,hx,rfl⟩
  · rintro ⟨i,hi,x,hx,rfl⟩
    exact ⟨x,⟨i,hi,hx⟩,rfl⟩

/-- Combine the perfect matching of each index. The resulting template
edges partition exactly the global collection of undeleted partner pairs. -/
theorem templateFamily_remaining_matching (s : Finset ι)
    (A B D FA FB FD X Y Z : ι → Finset P) (E F : ι → Finset (P×P)) (m : ℕ)
    (hparts : TemplatePartDisjoint s A B D)
    (hE : ∀ i∈s, RobustBipartiteTemplate (A i) (B i) (FA i) (FB i) m (E i))
    (hF : ∀ i∈s, RobustBipartiteTemplate (A i) (D i) (FA i) (FD i) m (F i))
    (hfa : ∀ i∈s, FA i ⊆ A i) (hfb : ∀ i∈s, FB i ⊆ B i) (hfd : ∀ i∈s, FD i ⊆ D i)
    (hx : ∀ i∈s, X i ⊆ FA i) (hy : ∀ i∈s, Y i ⊆ FB i) (hz : ∀ i∈s, Z i ⊆ FD i)
    (hxy : ∀ i∈s, (X i).card = (Y i).card) (hxz : ∀ i∈s, (X i).card = (Z i).card)
    (hm : ∀ i∈s, (X i).card ≤ m) :
    ∃ M : Finset (Edge P P), M ⊆ templateFamilyEdges s A B D E F ∧ IsMatching M ∧
      M.biUnion templateEdgePairs =
        (s.biUnion A ∪ s.biUnion B ∪ s.biUnion D) \ (s.biUnion X ∪ s.biUnion Y ∪ s.biUnion Z) ∧
      ∀ e∈M, ∀ f∈M, e≠f → Disjoint (templateEdgePairs e) (templateEdgePairs f) := by
  classical
  have hex : ∀ i, ∃ M : Finset (Edge P P), i∈s →
      M ⊆ templateTriples (A i) (B i) (D i) (E i) (F i) ∧ IsMatching M ∧
      coveredX M = A i \ X i ∧ coveredY M = B i \ Y i ∧ coveredZ M = D i \ Z i := by
    intro i
    by_cases hi : i∈s
    · obtain ⟨M,hM⟩ := template_remaining_matching (hE i hi) (hF i hi) (hx i hi) (hy i hi)
        (hz i hi) (hxy i hi) (hxz i hi) (hm i hi)
      exact ⟨M,fun _ => hM⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  choose V hV using hex
  let M := s.biUnion V
  have hM : IsMatching M := by
    constructor
    · intro a ha b hb hab
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
      by_cases h : i=j
      · subst j; exact (hV i hi).2.1.injX _ ha _ hb hab
      · have hai := (mem_templateTriples.mp ((hV i hi).1 ha)).1
        have hbj := (mem_templateTriples.mp ((hV j hj).1 hb)).1
        exact False.elim (Finset.disjoint_left.mp (hparts.x i hi j hj h) hai (hab ▸ hbj))
    · intro a ha b hb hab
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
      by_cases h : i=j
      · subst j; exact (hV i hi).2.1.injY _ ha _ hb hab
      · have hai := (mem_templateTriples.mp ((hV i hi).1 ha)).2.1
        have hbj := (mem_templateTriples.mp ((hV j hj).1 hb)).2.1
        exact False.elim (Finset.disjoint_left.mp (hparts.y i hi j hj h) hai (hab ▸ hbj))
    · intro a ha b hb hab
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hb
      by_cases h : i=j
      · subst j; exact (hV i hi).2.1.injZ _ ha _ hb hab
      · have hai := (mem_templateTriples.mp ((hV i hi).1 ha)).2.2.1
        have hbj := (mem_templateTriples.mp ((hV j hj).1 hb)).2.2.1
        exact False.elim (Finset.disjoint_left.mp (hparts.z i hi j hj h) hai (hab ▸ hbj))
  have hX : coveredX M = s.biUnion (fun i => A i \ X i) := by
    simp only [M,coveredX,template_image_union]
    exact biUnion_congr rfl fun i hi => (hV i hi).2.2.1
  have hY : coveredY M = s.biUnion (fun i => B i \ Y i) := by
    simp only [M,coveredY,template_image_union]
    exact biUnion_congr rfl fun i hi => (hV i hi).2.2.2.1
  have hZ : coveredZ M = s.biUnion (fun i => D i \ Z i) := by
    simp only [M,coveredZ,template_image_union]
    exact biUnion_congr rfl fun i hi => (hV i hi).2.2.2.2
  have hAX : ∀ i∈s, X i ⊆ A i := fun i hi => (hx i hi).trans (hfa i hi)
  have hBY : ∀ i∈s, Y i ⊆ B i := fun i hi => (hy i hi).trans (hfb i hi)
  have hDZ : ∀ i∈s, Z i ⊆ D i := fun i hi => (hz i hi).trans (hfd i hi)
  rw [template_union_sdiff_index s A X hAX hparts.x] at hX
  rw [template_union_sdiff_index s B Y hBY hparts.y] at hY
  rw [template_union_sdiff_index s D Z hDZ hparts.z] at hZ
  have hXA : s.biUnion X ⊆ s.biUnion A := by intro p hp; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp; exact mem_biUnion.mpr ⟨i,hi,hAX i hi hp⟩
  have hYB : s.biUnion Y ⊆ s.biUnion B := by intro p hp; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp; exact mem_biUnion.mpr ⟨i,hi,hBY i hi hp⟩
  have hZD : s.biUnion Z ⊆ s.biUnion D := by intro p hp; obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp; exact mem_biUnion.mpr ⟨i,hi,hDZ i hi hp⟩
  refine ⟨M,?_,hM,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,hi,(hV i hi).1 he⟩
  · rw [templateEdgePairs_union,hX,hY,hZ]
    exact template_three_sdiff hXA hYB hZD hparts.xy hparts.xz hparts.yz
  · apply templateEdgePairs_disjoint hM
    · rw [hX,hY]; exact hparts.xy.mono sdiff_subset sdiff_subset
    · rw [hX,hZ]; exact hparts.xz.mono sdiff_subset sdiff_subset
    · rw [hY,hZ]; exact hparts.yz.mono sdiff_subset sdiff_subset

end DenseCyclicSums
