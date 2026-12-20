module

public import problems.ivan_jaffe_fork_isolate.lean.good_child
public import problems.ivan_jaffe_fork_isolate.lean.structure
public import problems.ivan_jaffe_fork_isolate.lean.pack_defs

/-! Construction of certificate rows along a good chain. -/

@[expose] public section


namespace VHat
variable {α : Type*} [DecidableEq α]

/-- Minimize a nonunit witness: different coordinates give a 3-antichain with B. -/
theorem atom_step {L H : Finset α} {F : Finset (Finset α)} (sat : Sat L H F)
    (anti : AntiLaw L F) {B D : Finset α} (hb : B ∈ F) (hLB : L ≤ B)
    (cov : Cov F B D) (good : Good F B D) (big : 1 < (D \ B).card)
    {t : α} (ht : t ∈ D \ B) : ∃ W ∈ F, t ∈ W ∧ W ≤ insert t B ∧ Atom L F W := by
  classical
  have htb := (Finset.mem_sdiff.mp ht).2
  obtain ⟨W,hw,htw,hwB⟩ := good t (Finset.mem_sdiff.mp ht).1 htb
  obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp big
  have pick : ∃ u ∈ D \ B, u ≠ t := by
    by_cases h : a = t
    · exact ⟨b,hb',fun e => hab (h.trans e.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨u,hu,hu'⟩ := pick
  have hub := (Finset.mem_sdiff.mp hu).2
  obtain ⟨V,hv,huv,hvB⟩ := good u (Finset.mem_sdiff.mp hu).1 hub
  have uW : u ∉ W := fun h => (Finset.mem_insert.mp (hwB h)).elim hu' hub
  have tV : t ∉ V := fun h => (Finset.mem_insert.mp (hvB h)).elim (Ne.symm hu') htb
  have aux : ∀ {A : Finset α} {a b : α}, A ∈ F → a ∈ A → a ∉ B → b ∉ A →
      b ∈ D → A ≤ D → Inc B A := by
    intro A a b ha haa hab hba hbd had
    refine ⟨?_,fun h => hab (h haa)⟩
    intro hh
    exact cov.2 A ha (lt_of_le_not_ge hh (fun h => hab (h haa)))
      (lt_of_le_not_ge had (fun h => hba (h hbd)))
  have hbW := aux hw htw htb uW (Finset.mem_sdiff.mp hu).1
    (hwB.trans (Finset.insert_subset (Finset.mem_sdiff.mp ht).1 cov.1.le))
  have hbV := aux hv huv hub tV (Finset.mem_sdiff.mp ht).1
    (hvB.trans (Finset.insert_subset (Finset.mem_sdiff.mp hu).1 cov.1.le))
  have wV : Inc W V := ⟨fun h => tV (h htw),fun h => uW (h huv)⟩
  let G := F.filter fun X => L < X ∧ X ≤ W
  have hwG : W ∈ G := Finset.mem_filter.mpr
    ⟨hw,lt_of_le_not_ge (sat.bounds W hw).1 (fun h => htb (hLB (h htw))),le_rfl⟩
  obtain ⟨X,hxG,hm⟩ := Finset.exists_min_image G Finset.card ⟨W,hwG⟩
  obtain ⟨hx,hLx,hXW⟩ := Finset.mem_filter.mp hxG
  have xB : ¬ X ≤ B := anti X hx hLx W hw B hb V hv hbW.symm wV hbV hXW
  have tx : t ∈ X := by
    by_contra hn
    exact xB fun i hi => (Finset.mem_insert.mp (hwB (hXW hi))).resolve_left
      (fun hh => hn (hh ▸ hi))
  refine ⟨X,hx,tx,hXW.trans hwB,hx,hLx,?_⟩
  intro Z hz hLZ hZX
  exact (not_lt_of_ge (hm Z (Finset.mem_filter.mpr ⟨hz,hLZ,hZX.le.trans hXW⟩)))
    (Finset.card_lt_card hZX)

namespace Pack

def empty [Inhabited α] (F : Finset (Finset α)) (L M : Finset α) : Pack F L M M where
  rows := ∅
  jumps := ∅
  label := fun _ => default
  level := fun _ => 0
  rows_sub := by simp
  jumps_sub := by simp
  rows_card := by simp
  rows_inside := by simp
  rows_outside := by simp
  jumps_bounds := by simp
  separate := by simp
  exceptional := by simp
  levels := by simp
  grows := by simp

/-- Stack one cover onto the existing accounting certificate. -/
noncomputable def extend [Inhabited α] {L H : Finset α} {F : Finset (Finset α)}
    (sat : Sat L H F) (anti : AntiLaw L F)
    {M B D : Finset α} (p : Pack F L M B) (hLM : L ≤ M) (hMB : M ≤ B)
    (hb : B ∈ F) (hd : D ∈ F) (cov : Cov F B D) (good : Good F B D) : Pack F L M D := by
  classical
  let G := D \ B
  have gne : G.Nonempty := Finset.sdiff_nonempty.mpr (not_le_of_gt cov.1)
  have gpos := Finset.card_pos.mpr gne
  let fat := 1 < G.card
  have hs : ∀ t ∈ G, ∃ Z ∈ F, t ∈ Z ∧ Z ≤ insert t B ∧
        (if fat then Atom L F Z else Z = D) := by
    intro t ht
    by_cases h : fat
    · obtain ⟨Z,hz,htz,hsub,hmin⟩ := atom_step sat anti hb (hLM.trans hMB) cov good h ht
      exact ⟨Z,hz,htz,hsub,by simp [h,hmin]⟩
    · have hcard : G.card = 1 := by dsimp [fat] at h; omega
      have he := Finset.card_eq_one.mp hcard
      obtain ⟨a,ha⟩ := he
      have equ : a = t := by have h1 := ht; rw [ha] at h1; exact (Finset.mem_singleton.mp h1).symm
      have hh : D ≤ insert t B := by
        intro i hi
        by_cases hit : i ∈ B
        · exact Finset.mem_insert.mpr (.inr hit)
        · have hiG : i ∈ G := Finset.mem_sdiff.mpr ⟨hi,hit⟩
          rw [ha] at hiG
          exact Finset.mem_insert.mpr (.inl ((Finset.mem_singleton.mp hiG).trans equ))
      exact ⟨D,hd,(Finset.mem_sdiff.mp ht).1,hh,by simp [h]⟩
  let w := fun t => if h : t ∈ G then (hs t h).choose else ∅
  have wspec : ∀ t ∈ G, w t ∈ F ∧ t ∈ w t ∧ w t ≤ insert t B ∧
        (if fat then Atom L F (w t) else w t = D) := by
    intro t ht
    simpa [w,ht] using (hs t ht).choose_spec
  let N := G.image w
  have nchar : ∀ {X : Finset α}, X ∈ N → ∃ t ∈ G, w t = X := Finset.mem_image.mp
  have subsetD : ∀ {t}, t ∈ G → w t ≤ D := fun {t} ht =>
    (wspec t ht).2.2.1.trans (Finset.insert_subset (Finset.mem_sdiff.mp ht).1 cov.1.le)
  have outside : ∀ {t}, t ∈ G → ¬ w t ≤ B := fun {t} ht hh =>
    (Finset.mem_sdiff.mp ht).2 (hh (wspec t ht).2.1)
  have unique : ∀ {t u}, t ∈ G → u ∈ G → u ∈ w t → u = t := by
    intro t u ht hu h
    exact (Finset.mem_insert.mp ((wspec t ht).2.2.1 h)).resolve_right (Finset.mem_sdiff.mp hu).2
  have w_card : N.card = G.card := Finset.card_image_of_injOn (by
    intro a ha b hb he
    exact unique hb ha (he ▸ (wspec a ha).2.1))
  have ds : Disjoint p.rows N := Finset.disjoint_left.mpr (by
    intro X hx nx; obtain ⟨t,ht,rfl⟩ := nchar nx; exact outside ht (p.rows_inside _ hx))
  let J := if fat then insert D p.jumps else p.jumps
  have dJ : D ∉ p.jumps := fun h => (not_le_of_gt cov.1) (p.jumps_bounds _ h).2
  have jcard : J.card = if fat then p.jumps.card+1 else p.jumps.card := by
    by_cases h : fat <;> simp [J,h,dJ]
  have jl : p.jumps.card ≤ J.card := by rw [jcard]; split <;> omega
  let tag := fun X : Finset α => if h : X ∈ N then (nchar h).choose else p.label X
  let lv := fun X : Finset α => if X ∈ N then p.jumps.card+1 else p.level X
  have newtag : ∀ t ∈ G, tag (w t) = t := by
    intro t ht
    have hh : w t ∈ N := Finset.mem_image.mpr ⟨t,ht,rfl⟩
    simp only [tag,dite_eq_left hh]
    obtain ⟨hj,he⟩ := (nchar hh).choose_spec
    exact unique ht hj (he.le (wspec _ hj).2.1)
  have newlv : ∀ t ∈ G, lv (w t) = p.jumps.card + 1 := by
    intro t ht; simp [lv,show w t ∈ N from Finset.mem_image.mpr ⟨t,ht,rfl⟩]
  have oldtag : ∀ X ∈ p.rows, tag X = p.label X := fun X hx => by
    simp [tag,Finset.disjoint_left.mp ds hx]
  have oldlv : ∀ X ∈ p.rows, lv X = p.level X := fun X hx => by
    simp [lv,Finset.disjoint_left.mp ds hx]
  have gapcard : G.card + (B \ M).card = (D \ M).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card cov.1.le
    have h2 := Finset.card_sdiff_add_card_eq_card hMB
    have h3 := Finset.card_sdiff_add_card_eq_card (hMB.trans cov.1.le)
    dsimp [G]; omega
  have fatof : ∀ {t}, t ∈ G → ¬ M ≤ w t → fat := by
    intro t ht hm
    by_contra nf
    have he : w t = D := by simpa [nf] using (wspec t ht).2.2.2
    exact hm (he ▸ hMB.trans cov.1.le)
  refine {
    rows := p.rows ∪ N, jumps := J, label := tag, level := lv
    rows_sub := ?_, jumps_sub := ?_, rows_card := ?_, rows_inside := ?_, rows_outside := ?_
    jumps_bounds := ?_, separate := ?_, exceptional := ?_, levels := ?_, grows := ?_ }
  · intro X h; rcases Finset.mem_union.mp h with h | h
    · exact p.rows_sub h
    · obtain ⟨t,ht,rfl⟩ := nchar h; exact (wspec t ht).1
  · intro X h
    by_cases hf : fat
    · simp only [J,ite_eq_left hf,Finset.mem_insert] at h
      rcases h with rfl | h
      · exact hd
      · exact p.jumps_sub h
    · exact p.jumps_sub (by simpa [J,hf] using h)
  · rw [Finset.card_union_of_disjoint ds,p.rows_card,w_card,Nat.add_comm,gapcard]
  · intro X h; rcases Finset.mem_union.mp h with h | h
    · exact (p.rows_inside _ h).trans cov.1.le
    · obtain ⟨t,ht,rfl⟩ := nchar h; exact subsetD ht
  · intro X h; rcases Finset.mem_union.mp h with h | h
    · exact p.rows_outside _ h
    · obtain ⟨t,ht,rfl⟩ := nchar h; exact fun h => outside ht (h.trans hMB)
  · intro X h
    have hh : X = D ∨ X ∈ p.jumps := by by_cases hf : fat <;> simp_all [J]
    rcases hh with rfl | hh
    · exact ⟨lt_of_le_of_lt hMB cov.1,le_rfl⟩
    · exact ⟨(p.jumps_bounds _ hh).1,(p.jumps_bounds _ hh).2.trans cov.1.le⟩
  · intro X hx hj
    have hh : (X = D ∧ fat) ∨ X ∈ p.jumps := by by_cases hf : fat <;> simp_all [J]
    rcases Finset.mem_union.mp hx with hOld | hNew <;> rcases hh with ⟨hEq,hf⟩ | hJ
    · exact (not_le_of_gt cov.1) (hEq.ge.trans (p.rows_inside _ hOld))
    · exact p.separate _ hOld hJ
    · obtain ⟨t,ht,hew⟩ := nchar hNew
      have he := hew.trans hEq
      obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp hf
      have ha' := unique ht ha (he.ge (Finset.mem_sdiff.mp ha).1)
      have hb'' := unique ht hb' (he.ge (Finset.mem_sdiff.mp hb').1)
      exact hab (ha'.trans hb''.symm)
    · obtain ⟨t,ht,rfl⟩ := nchar hNew; exact outside ht (p.jumps_bounds _ hJ).2
  · intro X hx hn; rcases Finset.mem_union.mp hx with hx | hx
    · simpa [oldtag _ hx] using p.exceptional X hx hn
    · obtain ⟨t,ht,rfl⟩ := nchar hx
      have hf := fatof ht hn
      have hA : Atom L F (w t) := by simpa [hf] using (wspec t ht).2.2.2
      rw [newtag _ ht]
      exact ⟨hA,(wspec t ht).2.1,fun h => (Finset.mem_sdiff.mp ht).2 (hMB h)⟩
  · intro X hx hn; rcases Finset.mem_union.mp hx with hx | hx
    · rw [oldlv _ hx]; exact ⟨(p.levels X hx hn).1,(p.levels X hx hn).2.trans jl⟩
    · obtain ⟨t,ht,rfl⟩ := nchar hx; rw [newlv _ ht,jcard,ite_eq_left (fatof ht hn)]; omega
  · intro X hx hn Y hy hn' hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · rw [oldlv _ hx,oldlv _ hy]; rw [oldtag _ hx] at hxy; exact p.grows _ hx hn _ hy hn' hxy
    · obtain ⟨t,ht,rfl⟩ := nchar hy; rw [oldlv _ hx,newlv _ ht]; right; have := (p.levels X hx hn).2; omega
    · obtain ⟨t,ht,rfl⟩ := nchar hx; rw [newtag _ ht] at hxy
      exact False.elim ((Finset.mem_sdiff.mp ht).2 (p.rows_inside Y hy hxy))
    · obtain ⟨t,ht,rfl⟩ := nchar hx; obtain ⟨u,hu,rfl⟩ := nchar hy; rw [newtag _ ht] at hxy
      exact Or.inl (congrArg w (unique hu ht hxy))

end Pack

/-- Descend until reaching an atom and stack the good steps back up.
    All hypotheses here refer to the unmodified saturated interval family. -/
theorem exists_pack {L H : Finset α} {F : Finset (Finset α)}
    (sat : Sat L H F) (ns : ¬ Sep L H F) {D : Finset α} (hd : D ∈ F) (hl : L < D) :
    ∃ M, Atom L F M ∧ M ≤ D ∧ Nonempty (Pack F L M D) := by
  classical
  have hdne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => (not_le_of_gt hl) (by simp [h]))
  let _ : Inhabited α := ⟨hdne.choose⟩
  have anti := anti_of_inseparable sat ns
  suffices all : ∀ k (C : Finset α), C.card = k → C ∈ F → L < C →
      ∃ M, Atom L F M ∧ M ≤ C ∧ Nonempty (Pack F L M C) by exact all D.card D rfl hd hl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C hc hcF hLC
    by_cases h : ∃ T ∈ F, L < T ∧ T < C
    · obtain ⟨B,hb,hlb,hbc,hgood⟩ := good_child sat anti hcF h
      have hh := Finset.card_lt_card hbc.1
      obtain ⟨M,hm,hmb,⟨pack⟩⟩ := ih B.card (by omega) B rfl hb hlb
      exact ⟨M,hm,hmb.trans hbc.1.le,⟨pack.extend sat anti hm.2.1.le hmb hb hcF hbc hgood⟩⟩
    · have hcov : Cov F L C := ⟨hLC,fun T ht hlt htc => h ⟨T,ht,hlt,htc⟩⟩
      exact ⟨C,⟨hcF,hcov⟩,le_rfl,⟨Pack.empty F L C⟩⟩

end VHat
