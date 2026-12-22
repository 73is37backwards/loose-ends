module

public import problems.nathanson_linear_forms_comparison.lean.Rank

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K V : Type*} [Field K] [Fintype K] [Fintype V] [DecidableEq V]

/-- Row for an ordered h-tuple on the pattern's distinct coordinate labels. -/
def tupleRow {h : ℕ} (u : Fin h→K) (a : Fin h→V) (z : V) : K := by
  classical
  exact ∑ i, if a i=z then u i else 0

@[simp] theorem tupleRow_on {h : ℕ} (u : Fin h→K) (a : Fin h→V)
    (hinj : Injective a) (i : Fin h) : tupleRow u a (a i)=u i := by
  classical
  unfold tupleRow
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show a j≠a i from fun H => hj (hinj H)]
  · simp

theorem tupleRow_off {h : ℕ} (u : Fin h→K) (a : Fin h→V)
    (z : V) (hz : z∉Set.range a) : tupleRow u a z=0 := by
  classical
  unfold tupleRow
  apply sum_eq_zero
  intro i _
  simp [show a i≠z from fun H => hz ⟨i,H⟩]

theorem tupleRow_support {h : ℕ} (u : Fin h→K) (hu : ∀ i,u i≠0)
    (a : Fin h→V) (hinj : Injective a) :
    rowSupp (tupleRow u a) = univ.image a := by
  classical
  ext z
  rw [mem_rowSupp,mem_image]
  constructor
  · intro H
    by_contra hn
    apply H
    apply tupleRow_off
    intro hz
    obtain ⟨i,hi⟩ := hz
    exact hn ⟨i,mem_univ _,hi⟩
  · rintro ⟨i,_,rfl⟩
    rw [tupleRow_on u a hinj i]
    exact hu i

theorem tupleRow_card {h : ℕ} (u : Fin h→K) (hu : ∀ i,u i≠0)
    (a : Fin h→V) (hinj : Injective a) :
    (rowSupp (tupleRow u a)).card=h := by
  classical
  rw [tupleRow_support u hu a hinj,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]

theorem tupleRow_nonprop {h : ℕ} (hh : 0<h)
    (u w : Fin h→K) (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (a b : Fin h→V) (ha : Injective a) (hb : Injective b)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : K), ¬ ∀ i,w i=c*u (e i))
    (c : K) : tupleRow w b ≠ c • tupleRow u a := by
  classical
  intro H
  have hc : c≠0 := by
    intro hc0
    have i : Fin h := ⟨0,hh⟩
    have H' := congrFun H (b i)
    simp [hc0,tupleRow_on w b hb i] at H'
    exact hw i H'
  have hex : ∀ i, ∃ j, a j=b i := by
    intro i
    by_contra hn
    have H' := congrFun H (b i)
    rw [tupleRow_on w b hb] at H'
    change w i=c*tupleRow u a (b i) at H'
    rw [tupleRow_off u a (b i) hn,mul_zero] at H'
    exact hw i H'
  choose e he using hex
  have hei : Injective e := by
    intro i j heq
    apply hb
    rw [←he i,←he j,heq]
  let E := Equiv.ofBijective e ((Finite.injective_iff_bijective).mp hei)
  apply hn E c
  intro i
  have H' := congrFun H (b i)
  rw [tupleRow_on w b hb] at H'
  change w i=c*tupleRow u a (b i) at H'
  rw [←he i,tupleRow_on u a ha] at H'
  exact H'

/-- For any fixed abstract incidence pattern, the rows have rank at least
(v+r)/h under the matching-and-touching assumptions. -/
theorem witness_pattern_rank {h r : ℕ} (hh : 0<h)
    (u w : Fin h→K) (hu : ∀ i,u i≠0) (hw : ∀ i,w i≠0)
    (hn : ∀ (e : Fin h ≃ Fin h) (c : K), ¬ ∀ i,w i=c*u (e i))
    (a b : Fin r→Fin h→V)
    (ha : ∀ j,Injective (a j)) (hb : ∀ j,Injective (b j))
    (hd : ∀ j j',j≠j' → Disjoint (Set.range (a j)) (Set.range (a j')))
    (htouch : ∀ j,∃ i i',a j i=b j i')
    (hcover : ∀ z,∃ j i,a j i=z ∨ b j i=z) :
    Fintype.card V+r ≤ h*Module.finrank K
      (Submodule.span K (Set.range (Sum.elim (fun j => tupleRow u (a j))
        (fun j => tupleRow w (b j)) : Fin r ⊕ Fin r→V→K))) := by
  classical
  let F : Finset (V→K) := univ.image (fun j : Fin r => tupleRow u (a j))
  let G : Finset (V→K) := univ.image (fun j : Fin r => tupleRow w (b j))
  let S := F∪G
  have hF : ∀ v∈F, ∃ j,v=tupleRow u (a j) := by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_image.mp hv
    exact ⟨j,hj.symm⟩
  have hG : ∀ v∈G, ∃ j,v=tupleRow w (b j) := by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_image.mp hv
    exact ⟨j,hj.symm⟩
  have hFm : ∀ j,tupleRow u (a j)∈F := by intro j; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hGm : ∀ j,tupleRow w (b j)∈G := by intro j; exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have hdis : ∀ j j', j≠j' →
      Disjoint (rowSupp (tupleRow u (a j))) (rowSupp (tupleRow u (a j'))) := by
    intro j j' hne
    rw [tupleRow_support u hu _ (ha _),tupleRow_support u hu _ (ha _)]
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,hi⟩ := mem_image.mp hz
    obtain ⟨i',_,hi'⟩ := mem_image.mp hz'
    exact (Set.disjoint_left.mp (hd j j' hne) ⟨i,hi⟩) ⟨i',hi'⟩
  have hfi : Injective (fun j => tupleRow u (a j)) := by
    intro j j' he
    by_contra H
    have hD := hdis j j' H
    change tupleRow u (a j)=tupleRow u (a j') at he
    rw [he] at hD
    have hcard := tupleRow_card u hu (a j') (ha j')
    obtain ⟨z,hz⟩ := card_pos.mp (hcard ▸ hh)
    exact Finset.disjoint_left.mp hD hz hz
  have hcF : F.card=r := by
    dsimp [F]
    rw [card_image_of_injective _ hfi,card_univ,Fintype.card_fin]
  have hsize : ∀ v∈S,(rowSupp v).card=h := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨j,rfl⟩ := hF v hv
      exact tupleRow_card u hu (a j) (ha j)
    · obtain ⟨j,rfl⟩ := hG v hv
      exact tupleRow_card w hw (b j) (hb j)
  have hFD : ∀ v∈F,∀ z∈F,v≠z → Disjoint (rowSupp v) (rowSupp z) := by
    intro v hv z hz hn'
    obtain ⟨j,rfl⟩ := hF v hv
    obtain ⟨j',rfl⟩ := hF z hz
    exact hdis j j' (fun he => hn' (by rw [he]))
  have hCov : ∀ z,∃ v∈S,v z≠0 := by
    intro z
    obtain ⟨j,i,hi|hi⟩ := hcover z
    · exact ⟨tupleRow u (a j),mem_union_left _ (hFm j),by rw [←hi,tupleRow_on u _ (ha j)]; exact hu i⟩
    · exact ⟨tupleRow w (b j),mem_union_right _ (hGm j),by rw [←hi,tupleRow_on w _ (hb j)]; exact hw i⟩
  have hwit : ∀ v∈F, ∃ z∈S,(∃ x,v x≠0 ∧ z x≠0) ∧ (∀ c:K,z≠c•v) := by
    intro v hv
    obtain ⟨j,rfl⟩ := hF v hv
    obtain ⟨i,i',ht⟩ := htouch j
    refine ⟨tupleRow w (b j),mem_union_right _ (hGm j),⟨a j i,?_,?_⟩,?_⟩
    · rw [tupleRow_on u _ (ha j)]; exact hu i
    · rw [ht,tupleRow_on w _ (hb j)]; exact hw i'
    · exact tupleRow_nonprop hh u w hu hw (a j) (b j) (ha j) (hb j) hn
  have H := rank_deficit h S F hh (subset_union_left) hsize hFD hCov hwit
  rw [hcF] at H
  have hEq : (S : Set (V→K)) = Set.range (Sum.elim (fun j => tupleRow u (a j))
        (fun j => tupleRow w (b j)) : Fin r ⊕ Fin r→V→K) := by
    ext z
    constructor
    · intro hz
      rcases mem_union.mp hz with hz|hz
      · obtain ⟨j,rfl⟩ := hF z hz
        exact ⟨Sum.inl j,rfl⟩
      · obtain ⟨j,rfl⟩ := hG z hz
        exact ⟨Sum.inr j,rfl⟩
    · rintro ⟨j,rfl⟩
      cases j with
      | inl j => exact mem_union_left _ (hFm j)
      | inr j => exact mem_union_right _ (hGm j)
  rwa [hEq] at H

#print axioms witness_pattern_rank
end
end NathansonComparison
