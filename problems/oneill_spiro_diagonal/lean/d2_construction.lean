module

public import problems.oneill_spiro_diagonal.lean.d2_geometry
public import problems.oneill_spiro_diagonal.lean.d2_base

/-! The Latin-square blow-up, repairs, and their D₂ saturation proof. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {m : ℕ} [NeZero m]
def Latin (a b c : BlV m) := BasePos (blk a) (blk b) (blk c) ∧ res a+res b+res c=0
def Repair (a b c : BlV m) :=
  blk a = blk b ∧ res a < res b ∧ blk c = helper (blk a) ∧ res c = res a + res b
def Chosen (a b c : BlV m) := Latin a b c ∨ Repair a b c ∨ Repair b c a ∨ Repair c a b
theorem chosen_rot {a b c : BlV m} (h : Chosen a b c) : Chosen b c a := by
  rcases h with ⟨hb,hr⟩|h|h|h
  · exact Or.inl ⟨basePos_rotate _ _ _ hb, by grind [add_comm,add_assoc]⟩
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
theorem chosen_ccw {a b c : BlV m} (h : Chosen a b c) : CCW a b c := by
  have rep {u v w : BlV m} (t : Repair u v w) : CCW u v w :=
    ccw_repair t.1 t.2.1 (t.2.2.1 ▸ helper_no_loop (blk u))
  rcases h with h|h|h|h
  · exact ccw_lift h.1.1
  · exact rep h
  · exact ccw_rotate (ccw_rotate (rep h))
  · exact ccw_rotate (rep h)

noncomputable def d2Family (m : ℕ) [NeZero m] : Finset (Finset (BlV m)) := by
  classical
  exact univ.filter (fun T => ∃ a b c, Chosen (m:=m) a b c ∧ T = {a,b,c})

theorem d2mem {a b c : BlV m} (h : Chosen a b c) : HasTri (d2Family m) a b c := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,a,b,c,h,rfl⟩

theorem d2chosen {a b c : BlV m} (h : CCW a b c) (mem : HasTri (d2Family m) a b c) :
    Chosen a b c := by
  classical
  obtain ⟨u,v,w,hh,eq⟩ := (mem_filter.mp mem).2
  rcases oriented_triple_eq h (chosen_ccw hh) eq with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact hh
  · exact chosen_rot hh
  · exact chosen_rot (chosen_rot hh)

private theorem add3_unique {a b c d : Fin m} (h : a+b+c=0) (g : a+b+d=0) : c=d :=
  add_left_cancel (h.trans g.symm)

theorem chosen_unique {a b c d : BlV m} (h : Chosen a b c) (g : Chosen a b d) : c=d := by
  have chain {i j k : D2Base} (hh : BasePos i j k) : i≠j ∧ BaseDir i j = true :=
    ⟨by have h := hh.1; unfold CCW at h; grind, basePos_dir hh⟩
  have hl := helper_no_loop
  have hn := helper_no_two
  have hd := helper_no_dir
  rcases h with h|h|h|h <;> rcases g with g|g|g|g
  · exact bl_ext (basePos_unique h.1 g.1) (add3_unique h.2 g.2)
  · have := chain h.1; exact (this.1 g.1).elim
  · have := chain h.1; have := hd (blk b); unfold Repair at g; grind
  · have := chain h.1; have := hd (blk a); unfold Repair at g; grind
  · have := chain g.1; exact (this.1 h.1).elim
  · apply bl_ext <;> unfold Repair at h g <;> grind
  · have := hl (blk b); unfold Repair at h g; grind
  · have := hl (blk c); have := hl (blk d); unfold Repair at h g; grind
  · have := chain g.1; have := hd (blk b); unfold Repair at h; grind
  · have := hl (blk b); unfold Repair at h g; grind
  · apply bl_ext
    · exact h.1.symm.trans g.1
    · exact add_left_cancel (h.2.2.2.symm.trans g.2.2.2)
  · have := hn (blk b); unfold Repair at h g; grind
  · have := chain g.1; have := hd (blk c); unfold Repair at h; grind
  · have := hl (blk c); unfold Repair at h g; grind
  · have := hn (blk c); unfold Repair at h g; grind
  · apply bl_ext
    · exact h.1.trans g.1.symm
    · exact add_right_cancel (h.2.2.2.symm.trans g.2.2.2)

private theorem d2_mark_dir {a b : BlV m} (h : BaseDir (blk a) (blk b) = true) :
    Mark (d2Family m) a b := by
  obtain ⟨k,hk⟩ := baseDir_completion _ _ h
  let c := loc k (-(res a + res b))
  have ch : Chosen a b c := Or.inl ⟨hk, add_neg_cancel _⟩
  exact ⟨c,chosen_ccw ch,d2mem ch⟩

private theorem d2_mark_block {a b : BlV m} (e : blk a = blk b) (l : res a < res b) :
    Mark (d2Family m) a b := by
  let c := loc (helper (blk a)) (res a + res b)
  have ch : Chosen a b c := Or.inr (Or.inl ⟨e,l,rfl,rfl⟩)
  exact ⟨c,chosen_ccw ch,d2mem ch⟩

theorem d2Family_sat (m : ℕ) [NeZero m] : D2Saturated (d2Family m) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro T ht
    obtain ⟨a,b,c,h,rfl⟩ := (mem_filter.mp ht).2
    have hc := chosen_ccw h
    obtain ⟨ab,ac,bc⟩ : a≠b ∧ a≠c ∧ b≠c := by unfold CCW at hc; grind
    simp [ab,ac,bc]
  · rintro ⟨a,b,c,d,ne,hc,hd,tc,td⟩
    exact ne (chosen_unique (d2chosen hc tc) (d2chosen hd td))
  · intro a b c h missing
    have marks : Mark (d2Family m) a b ∨ Mark (d2Family m) b c ∨ Mark (d2Family m) c a := by
      rcases ccw_cases h with cw|⟨e,l⟩|⟨e,l⟩|⟨e,l⟩
      · rcases baseDir_cover _ _ _ cw with t|t|t
        · exact Or.inl (d2_mark_dir t)
        · exact Or.inr (Or.inl (d2_mark_dir t))
        · exact Or.inr (Or.inr (d2_mark_dir t))
      · exact Or.inl (d2_mark_block e l)
      · exact Or.inr (Or.inl (d2_mark_block e l))
      · exact Or.inr (Or.inr (d2_mark_block e l))
    rcases marks with mark|mark|mark
    · exact d2_conflict_of_mark h missing mark
    · rw [rotate_tri a b c]
      exact d2_conflict_of_mark (ccw_rotate h) (fun u => missing (hasTri_rot (hasTri_rot u))) mark
    · rw [rotate_tri a b c,rotate_tri b c a]
      exact d2_conflict_of_mark (ccw_rotate (ccw_rotate h)) (fun u => missing (hasTri_rot u)) mark
end ConvexDiagonal
