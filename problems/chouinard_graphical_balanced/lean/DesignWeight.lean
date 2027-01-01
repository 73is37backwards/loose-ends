module
public import problems.chouinard_graphical_balanced.lean.Matching
public import problems.chouinard_graphical_balanced.lean.Weighted
public import problems.chouinard_graphical_balanced.lean.Descent
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- The indicator of membership of the complementary block. -/
noncomputable def designWeight {n : ℕ} (D : Finset (Graph n)) (F : Graph n) : ℝ :=
  if Fᶜ∈D then 1 else 0

theorem weight_binary {n : ℕ} (D : Finset (Graph n)) (F : Graph n) :
    designWeight D F = 0 ∨ designWeight D F = 1 := by
  by_cases h:Fᶜ∈D <;> simp [designWeight,h]

theorem weight_invariant {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (p : Equiv.Perm (Fin n)) (F : Graph n) :
    designWeight D (relabel p F)=designWeight D F := by
  unfold designWeight
  rw [relabel_eq_map,←map_complement,←relabel_eq_map]
  simp [des.invariant]

theorem weight_empty {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) : designWeight D ∅=0 := by
  have hn : (univ : Graph n) ∉ D := by
    intro h
    have hb := (des.blockSize _ h).2
    rw [card_univ,card_edge] at hb
    omega
  simp [designWeight,hn]

/-- Equal-cardinality finite subsets can be sent to one another by a permutation. -/
theorem perm_same_card {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α)
    (h : A.card=B.card) : ∃ p : Equiv.Perm α,A.map p.toEmbedding=B := by
  let e : {a : α // a∈A} ≃ {b : α // b∈B} := Fintype.equivOfCardEq (by simpa using h)
  let p := e.extendSubtype
  refine ⟨p,?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact e.extendSubtype_mem a ha
  · simp [h]

theorem single_edge_transitive {n : ℕ} (e f : Edge n) :
    ∃ p : Equiv.Perm (Fin n), edgePerm p e=f := by
  obtain ⟨p,hp⟩ := perm_same_card e.val f.val (e.property.trans f.property.symm)
  exact ⟨p,Subtype.ext hp⟩

theorem weight_singleton {n t lam : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (F : Graph n) (hF:F.card=1) : designWeight D F=0 := by
  by_contra h
  have hB : Fᶜ∈D := by simpa [designWeight] using h
  obtain ⟨C,hC,hnot⟩ := des.incomplete Fᶜ hB
  have hCc : Cᶜ.card=1 := by
    rw [card_compl,hC,card_compl,card_edge,hF]
    have he := F.card_le_univ
    rw [card_edge] at he
    omega
  obtain ⟨e,re⟩ := card_eq_one.mp hF
  obtain ⟨f,rf⟩ := card_eq_one.mp hCc
  obtain ⟨p,hp⟩ := single_edge_transitive e f
  have hr : relabel p F=Cᶜ := by rw [re,rf,relabel_eq_map]; simp [hp]
  have heq : relabel p Fᶜ=C := by
    rw [relabel_eq_map,map_complement,←relabel_eq_map,hr,compl_compl]
  exact hnot (heq ▸ (des.invariant p Fᶜ).mpr hB)

theorem weight_large {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hq : t+q=n.choose 2)
    (F : Graph n) (hF:q≤F.card) : designWeight D F=0 := by
  by_contra hn
  have hB : Fᶜ∈D := by simpa [designWeight] using hn
  have hh := (des.blockSize _ hB).1
  rw [card_compl,card_edge] at hh
  omega

theorem weight_incidence {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hq : t+q=n.choose 2)
    (R : Graph n) (hR:R.card=q) : ∑ F∈R.powerset, designWeight D F = (lam:ℝ) := by
  let S := R.powerset.filter (fun F => Fᶜ∈D)
  let c : Graph n ↪ Graph n := ⟨(·ᶜ),fun x y h => by simpa using congrArg (·ᶜ) h⟩
  have hc : S.map c = D.filter (Rᶜ⊆·) := by
    ext B
    constructor
    · intro h
      obtain ⟨F,hF,rfl⟩ := mem_map.mp h
      obtain ⟨hF,hB⟩ := mem_filter.mp hF
      exact mem_filter.mpr ⟨hB,compl_subset_compl.mpr (mem_powerset.mp hF)⟩
    · intro h
      obtain ⟨hB,hsub⟩ := mem_filter.mp h
      refine mem_map.mpr ⟨Bᶜ,mem_filter.mpr ⟨mem_powerset.mpr ?_,by simpa using hB⟩,by change Bᶜᶜ=B; simp⟩
      simpa using compl_subset_compl.mpr hsub
  have hTc : Rᶜ.card=t := by rw [card_compl,card_edge,hR]; omega
  have hSc : S.card=lam := by rw [←card_map c,hc,des.strength _ hTc]
  unfold designWeight
  rw [←sum_filter]
  change (∑ _F∈S, (1:ℝ)) = _
  simp [hSc]

theorem weight_row {n t lam q : ℕ} {D : Finset (Graph n)}
    (des : NontrivialGraphicalDesign n t lam D) (hq : t+q=n.choose 2)
    (hq3 : 3≤q) (R : Graph n) (hR:R.card=q) :
    (∑ F∈Chouinard.Sharp.lower q R, designWeight D F) +
      (∑ F∈R.powersetCard (q-1), designWeight D F) = (lam:ℝ) := by
  have hsum := weight_incidence des hq R hR
  let S := Chouinard.Sharp.lower q R ∪ R.powersetCard (q-1)
  have hdis : Disjoint (Chouinard.Sharp.lower q R) (R.powersetCard (q-1)) := by
    apply Finset.disjoint_left.mpr
    intro F hF hG
    have hg := (mem_powersetCard.mp hG).2
    have hf := ((mem_filter.mp hF).2).2
    omega
  rw [←sum_union hdis]
  change (∑ F∈S, designWeight D F) = _
  rw [←hsum]
  apply sum_subset
  · intro F hF
    rcases mem_union.mp hF with h|h
    · exact (mem_filter.mp h).1
    · exact mem_powerset.mpr (mem_powersetCard.mp h).1
  · intro F hF hn
    have hn' : F∉Chouinard.Sharp.lower q R ∧ F∉R.powersetCard (q-1) := by
      exact ⟨fun h=>hn (mem_union_left _ h), fun h=>hn (mem_union_right _ h)⟩
    by_cases h0 : F.card=0
    · rw [card_eq_zero.mp h0]; exact weight_empty des
    by_cases h1 : F.card=1
    · exact weight_singleton des F h1
    by_cases hbig : q≤F.card
    · exact weight_large des hq F hbig
    by_cases hlast : F.card=q-1
    · exact False.elim (hn'.2 (mem_powersetCard.mpr ⟨mem_powerset.mp hF,hlast⟩))
    exact False.elim (hn'.1 (mem_filter.mpr ⟨hF,by omega,by omega⟩))

end Chouinard
