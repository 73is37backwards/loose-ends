module

public import problems.nathanson_rminimal_bases.lean.Sparse
public import problems.nathanson_rminimal_bases.lean.Coverage

@[expose] public section
open scoped BigOperators

namespace NathansonRMinimal
noncomputable section
open scoped Classical
theorem anchor_bad_count {r : ℕ} (F : ℕ→Finset ℕ) (L U : ℕ→ℕ)
    (hLU : ∀j,L j≤U j) (hgap : ∀j,U j+j<L (j+1))
    (hinterval : ∀j x, x∈F j → L j≤x ∧ x≤U j)
    (s : Fin (2*r) → ℕ) (W:ℕ) (hW : ∀i,s i≤W)
    (hcount : ∀ j Q, W≤Q → Q≠U j → ((Finset.univ.filter fun i => Q-s i∈F j).card≤r)) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, (∀j,Q≠U j) →
      ((Finset.univ.filter fun i => ∃ j, Q-s i∈F j).card≤r) := by
  classical
  obtain ⟨X₀,hX₀⟩ := separated_intervals L U hLU hgap W
  refine ⟨X₀+W,?_⟩
  intro Q hQ htarget
  let X := Q-W
  have hX : X₀≤X := by dsimp [X]; omega
  by_cases hex : ∃ i : Fin (2*r), ∃ j, Q-s i∈F j
  · obtain ⟨i₀,j₀,hij⟩ := hex
    have H₀ := hinterval j₀ _ hij
    apply (Finset.card_le_card ?_).trans (hcount j₀ Q (by omega) (htarget j₀))
    intro i hi
    obtain ⟨j,hij'⟩ := (Finset.mem_filter.mp hi).2
    have H := hinterval j _ hij'
    have hji : j=j₀ :=
      hX₀ X hX j j₀ (Q-s i) (Q-s i₀) H.1 H.2 H₀.1 H₀.2
        (by dsimp [X]; have hh := hW i; omega) (by dsimp [X]; omega)
        (by dsimp [X]; have hh := hW i₀; omega) (by dsimp [X]; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji ▸ hij'⟩
  · have he : (Finset.univ.filter fun i : Fin (2*r) => ∃ j, Q-s i∈F j)=∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun hi => hex ⟨i,hi⟩
    rw [he]
    simp
end
end NathansonRMinimal

namespace NathansonRMinimal
noncomputable section
open scoped Classical
theorem deletion_count_of_collision {r h : ℕ} (F : ℕ→Finset ℕ) (U : ℕ→ℕ)
    (D : Set ℕ) (a : Fin (2*r) → List ℕ) (W : ℕ) (hW : ∀i,(a i).sum≤W)
    (hdel : ∀ j d, d∈F j → ∃ t:List ℕ, t.length=h-1 ∧ (∀x∈t,x∈D) ∧ t.sum+d=U j)
    (hcollision : ∀ Δ:ℤ, Δ≠0 → ((Finset.univ.filter fun i =>
      ∃ t:List ℕ, t.length=h-1 ∧ (∀x∈t,x∈D) ∧ (t.sum:ℤ)=Δ+((a i).sum:ℤ)).card≤r)) :
    ∀ j Q, W≤Q → Q≠U j →
      ((Finset.univ.filter fun i => Q-(a i).sum∈F j).card≤r) := by
  classical
  intro j Q hQ hne
  let Δ : ℤ := (U j:ℤ)-(Q:ℤ)
  have hΔ : Δ≠0 := by
    dsimp [Δ]
    exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  apply (Finset.card_le_card ?_).trans (hcollision Δ hΔ)
  intro i hi
  obtain ⟨t,ht,htD,htsum⟩ := hdel j _ (Finset.mem_filter.mp hi).2
  have hh : (a i).sum ≤ Q := (hW i).trans hQ
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,htD,?_⟩
  have he : t.sum+Q=U j+(a i).sum := by omega
  have hez : (t.sum:ℤ)+(Q:ℤ)=(U j:ℤ)+((a i).sum:ℤ) := by exact_mod_cast he
  dsimp [Δ]
  linarith

theorem anchor_high_coverage {r h : ℕ} (hh : 2≤h) (A D : Set ℕ)
    (F : ℕ→Finset ℕ) (L U : ℕ→ℕ)
    (hLU : ∀j,L j≤U j) (hgap : ∀j,U j+j<L (j+1))
    (hinterval : ∀j x, x∈F j → L j≤x ∧ x≤U j)
    (a : Fin (2*r) → List ℕ) (W:ℕ) (hW : ∀i,(a i).sum≤W)
    (ha : ∀i,(a i).length+1=h)
    (haA : ∀i x, x∈a i → h*x+1∈A)
    (hC : ∀d, (∀j,d∉F j) → h*d∈A)
    (hs : Function.Injective (fun i => (a i).sum))
    (hdisj : ∀ i j, i≠j → ∀x∈a i, x∉a j)
    (hdel : ∀ j d, d∈F j → ∃ t:List ℕ, t.length=h-1 ∧ (∀x∈t,x∈D) ∧ t.sum+d=U j)
    (hcollision : ∀ Δ:ℤ, Δ≠0 → ((Finset.univ.filter fun i =>
      ∃ t:List ℕ, t.length=h-1 ∧ (∀x∈t,x∈D) ∧ (t.sum:ℤ)=Δ+((a i).sum:ℤ)).card≤r)) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀, (∀ j,Q≠U j) → ∀ S:Finset ℕ, S.card<r →
      ∃ l:List ℕ, l.length=h ∧ l.sum=h*Q+(h-1) ∧ ∀x∈l,x∈A ∧ x∉S := by
  classical
  have hcnt := deletion_count_of_collision F U D a W hW hdel hcollision
  obtain ⟨Q₀,hQ₀⟩ := anchor_bad_count F L U hLU hgap hinterval
    (fun i => (a i).sum) W hW hcnt
  refine ⟨max Q₀ W,?_⟩
  intro Q hQ htarget S hS
  have hQ' : Q₀≤Q := (le_max_left _ _).trans hQ
  have hQW : W≤Q := (le_max_right _ _).trans hQ
  let Bad := Finset.univ.filter (fun i : Fin (2*r) => ∃ j,Q-(a i).sum∈F j)
  let Good := Finset.univ \ Bad
  have hBad : Bad.card≤r := hQ₀ Q hQ' htarget
  have hGood : r≤Good.card := by
    dsimp [Good]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Bad),Finset.card_univ,Fintype.card_fin]
    omega
  let l := fun i : Fin (2*r) => anchorRep h Q (a i)
  have hl i (hi : i∈Good) : (l i).length=h ∧ (l i).sum=h*Q+(h-1) ∧ ∀x∈l i,x∈A := by
    have hNot : ∀j,Q-(a i).sum∉F j := by
      have hn := (Finset.mem_sdiff.mp hi).2
      intro j hj
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,hj⟩⟩)
    exact anchor_rep_valid h Q (a i) (ha i) ((hW i).trans hQW) A
      (haA i) (hC _ hNot)
  obtain ⟨i,hi,havoid⟩ := disjoint_reps_survive Good S l (hS.trans_le hGood)
    (fun i _ j _ hne => anchor_rep_disjoint h Q (a i) (a j) hh
      ((hW i).trans hQW) ((hW j).trans hQW) (fun he=>hne (hs he)) (hdisj i j hne))
  exact ⟨l i,(hl i hi).1,(hl i hi).2.1,fun x hx=>⟨(hl i hi).2.2 x hx,havoid x hx⟩⟩
end
end NathansonRMinimal

