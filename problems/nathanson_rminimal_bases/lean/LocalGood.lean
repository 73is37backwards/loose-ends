module

public import problems.nathanson_rminimal_bases.lean.ChainSparse
public import problems.nathanson_rminimal_bases.lean.Collision

@[expose] public section

namespace NathansonRMinimal

/-- All conditions verified by a single explicit numerical extension, rather
than by any asymptotic or global minimality premise. -/
structure StageGood (h k r : ℕ) (s : Stage) (S : Finset ℕ) (e : Extension s) : Prop where
  level_card : e.level.card≤2*r*k
  del_card : e.del.card≤e.out.D.card^k
  groups_card : e.groups.card≤r
  group_valid : ∀ G∈e.groups,G.card=k ∧ G⊆e.level
  local_sep : ∀ U V : Multiset ℕ, U.card≤2*k → V.card≤2*k →
    (∀ x∈U,x∈e.out.D) → (∀ x∈V,x∈e.out.D) → U.sum=V.sum →
    (U.filter (fun x=>x∈e.level)).card=(V.filter (fun x=>x∈e.level)).card ∧
    (∀ x∈e.level,V.count x<U.count x →
      ∃ G∈e.groups,x∈G ∧ ∀ y∈G,V.count y<U.count y)
  del_rep : ∀d∈e.del, ∃ t : Multiset ℕ,t.card=k ∧
    (∀x∈t,x∈e.out.D) ∧ t.sum+d=e.N
  witness_reps : ∃ t : Fin r → Multiset ℕ,
    (∀ i,(t i).card=h) ∧ (∀ i,(t i).sum=h*e.N+k) ∧
    (∀ i x,x∈t i → x∈AOf h e.out.D e.out.F) ∧
    (∀ i j,i≠j → Disjoint (t i).toFinset (t j).toFinset)
  witness_bad : ¬HasSumRep h (AOf h e.out.D e.out.F \ (↑S : Set ℕ)) (h*e.N+k)

namespace Chain
variable (C : Chain)

theorem groups_valid {h k r : ℕ} (T : ℕ→Finset ℕ)
    (hgood : ∀ j, StageGood h k r (C.s j) (T j) (C.e j)) :
    ∀ ℓ G,G∈C.groupLevels ℓ → G.card=k ∧ ∀ x∈G,C.lev x=ℓ := by
  intro ℓ G hg
  cases ℓ with
  | zero => simp [groupLevels] at hg
  | succ j =>
    have H := (hgood j).group_valid G hg
    refine ⟨H.1,fun x hx=>?_⟩
    have Hx := H.2 hx
    have hd := C.mem_final_of_level (j:=j+1) Hx
    exact (C.level_iff_lev hd).mp Hx

theorem groups_bounded {h k r : ℕ} (T : ℕ→Finset ℕ)
    (hgood : ∀ j, StageGood h k r (C.s j) (T j) (C.e j)) :
    ∀ j, (C.groupLevels j).card≤r := by
  intro j
  cases j with
  | zero => simp [groupLevels]
  | succ j => exact (hgood j).groups_card

theorem levelSep_of_stageGood {h k r : ℕ} (T : ℕ→Finset ℕ)
    (hgood : ∀ j, StageGood h k r (C.s j) (T j) (C.e j))
    (hanchor : ∀ U V : Multiset ℕ, U.card≤2*k → V.card≤2*k →
      (∀ x∈U,x∈(C.s 0).D) → (∀ x∈V,x∈(C.s 0).D) → U.sum=V.sum → U=V) :
    LevelSep k C.D C.lev C.groupLevels := by
  classical
  apply levelSep_of_local
  · intro ℓ U V hU hV hDU hDV hS
    have hUs : ∀x∈U,x∈(C.s ℓ).D := fun x hx =>
      (C.lev_le_iff (hDU x hx).1).mp (hDU x hx).2
    have hVs : ∀x∈V,x∈(C.s ℓ).D := fun x hx =>
      (C.lev_le_iff (hDV x hx).1).mp (hDV x hx).2
    cases ℓ with
    | zero =>
      have He := hanchor U V hU hV hUs hVs hS
      subst V
      exact ⟨rfl,fun _ _ hlt=>False.elim ((lt_irrefl _) hlt)⟩
    | succ j =>
      have hUs' : ∀ x∈U,x∈(C.e j).out.D := by rwa [C.succ_eq] at hUs
      have hVs' : ∀ x∈V,x∈(C.e j).out.D := by rwa [C.succ_eq] at hVs
      obtain ⟨hc,hm⟩ := (hgood j).local_sep U V hU hV hUs' hVs' hS
      have hUF : U.filter (fun x=>C.lev x=j+1)=U.filter (fun x=>x∈(C.e j).level) := by
        apply Multiset.ext.mpr
        intro x
        by_cases hx:x∈U
        · have H := C.level_iff_lev (j:=j+1) (hDU x hx).1
          simp only [levels] at H
          simp [Multiset.count_filter,H]
        · simp [Multiset.count_filter,Multiset.count_eq_zero_of_notMem hx]
      have hVF : V.filter (fun x=>C.lev x=j+1)=V.filter (fun x=>x∈(C.e j).level) := by
        apply Multiset.ext.mpr
        intro x
        by_cases hx:x∈V
        · have H := C.level_iff_lev (j:=j+1) (hDV x hx).1
          simp only [levels] at H
          simp [Multiset.count_filter,H]
        · simp [Multiset.count_filter,Multiset.count_eq_zero_of_notMem hx]
      refine ⟨by rw [hUF,hVF]; exact hc,?_⟩
      intro x hx hlt
      have hxU : x∈U := Multiset.count_pos.mp (by omega)
      have hd := (hDU x hxU).1
      have H := (C.level_iff_lev (j:=j+1) hd).mpr hx
      exact hm x H hlt
  · intro ℓ G hG x hx
    exact (C.groups_valid T hgood ℓ G hG).2 x hx

end Chain
#print axioms Chain.levelSep_of_stageGood
end NathansonRMinimal

