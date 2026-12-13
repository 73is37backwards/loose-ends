module

public import problems.zarankiewicz_rl_14x4.lean.obstruction
public import problems.zarankiewicz_rl_14x4.lean.p_only

/-! # A two-column vertical shadow cannot pass a double-dot anchor. -/

@[expose] public section

namespace ZarankiewiczRL

/-- If all pairs incident to a set of rows in two chosen columns
stay in the same column and within that set, no other full dot row can
couple to that set between the two columns. No path enumeration is needed. -/
theorem verticalAnchor {m : ℕ} {d : Board m} {A : Set (Fin m)} {r : Fin m}
    {a b : Fin 4} (ab : a ≠ b) (full : Full d) (grounded : Grounded d)
    (ra : d (r,a) = 1) (rb : d (r,b) = 1)
    (stay : ∀ ⦃x y : Cell m⦄, x.1 ∈ A → (x.2 = a ∨ x.2 = b) →
      Pair d x y → y.1 ∈ A ∧ y.2 = x.2)
    (nontrivial : ∃ t ∈ A, t ≠ r) : False := by
  let RowOpp (i j : Fin m) : Prop :=
    (i = r ∧ j ∈ A ∧ j ≠ r) ∨ (j = r ∧ i ∈ A ∧ i ≠ r)
  let ColOpp (i j : Fin 4) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  let U (x y : Cell m) : Prop := RowOpp x.1 y.1 ∧ ColOpp x.2 y.2
  have rust {i j} : RowOpp i j → RowOpp j i := fun h => h.elim Or.inr Or.inl
  have cs {i j} : ColOpp i j → ColOpp j i := by
    rintro (⟨u,v⟩ | ⟨u,v⟩)
    · exact .inr ⟨v,u⟩
    · exact .inl ⟨v,u⟩
  have rd {i j} : RowOpp i j → i ≠ j := by
    rintro (⟨e,_,ne⟩ | ⟨e,_,ne⟩)
    · exact fun g => ne (g.symm.trans e)
    · exact fun g => ne (g.trans e)
  have cd {i j} : ColOpp i j → i ≠ j := by
    rintro (⟨u,v⟩ | ⟨u,v⟩)
    · exact fun z => ab (u.symm.trans (z.trans v))
    · exact fun z => ab (v.symm.trans (z.symm.trans u))
  have cols {i j} : ColOpp i j → i = a ∨ i = b := fun h =>
    h.elim (fun t => .inl t.1) (fun t => .inr t.1)
  have noAnchorPair {x y : Cell m} (xr : x.1 = r) (xc : x.2 = a ∨ x.2 = b)
      (p : Pair d x y) : False := by
    have big := p.1
    rcases xc with a' | b'
    · have eq : x = (r,a) := Prod.ext xr a'
      rw [eq,ra] at big
      omega
    · have eq : x = (r,b) := Prod.ext xr b'
      rw [eq,rb] at big
      omega
  have trap : Trap d U := by
    constructor
    · intro x y u l
      exact l.elim (rd u.1) (cd u.2)
    · intro x y _
      exact full x
    · intro x y u
      exact ⟨rust u.1,cs u.2⟩
    · intro x y u
      exact ⟨u.1,cs u.2⟩
    · intro x y u p _
      rcases u.1 with h | h
      · exact noAnchorPair h.1 (cols u.2) p
      · exact noAnchorPair h.1 (cols (cs u.2)) p.symm
    · intro x y z u p
      rcases u.1 with hx | hy
      · exact (noAnchorPair hx.1 (cols u.2) p.symm).elim
      · have ⟨inA,col⟩ := stay hy.2.1 (cols u.2) p.symm
        have notR : x.1 ≠ r := fun eq => noAnchorPair eq (by rw [col]; exact cols u.2) p
        right
        exact ⟨.inr ⟨hy.1,inA,notR⟩,col.symm ▸ u.2⟩
  obtain ⟨t,tA,tr⟩ := nontrivial
  exact trap.not_ground (x := (r,a)) (y := (t,b))
    ⟨.inl ⟨rfl,tA,tr⟩,.inl ⟨rfl,rfl⟩⟩ (grounded _ _)

#print axioms verticalAnchor

end ZarankiewiczRL
