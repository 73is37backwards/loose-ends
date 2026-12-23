module

public import problems.eberhard_nonschurian_cameron.lean.StrongAut

@[expose] public section

set_option warningAsError true

namespace Cameron.Blocks
open Cameron.Signed
variable {α R : Type*} [Fintype α] [DecidableEq α] [Field R] [CharZero R]

/-- An admissible old move can send any designated position to any other. -/
theorem move_sends_position (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (s t : Fin 4 × α) : ∃ m : Move α, m.Valid ∧ m.place t = s := by
  obtain ⟨m,hm,he⟩ := oneMark_related a b c hab hac hbc s t
  refine ⟨m,hm,?_⟩
  have heq := congrFun he t
  change (if t=t then b else a) = (if m.place t=s then b else a) at heq
  by_contra hn
  simp [hn] at heq
  exact hab heq.symm

/-- Every nonzero fission cell has a representative whose entry at an
arbitrarily prescribed position is nonzero. Here z is the base diagonal label. -/
theorem split_support_cover (a b c z : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (w : Wrd α) (hn : ∃ s : Fin 4 × α, w s ≠ z) (t : Fin 4 × α) :
    ∃ w' : Wrd α, splitLabel R w' = splitLabel R w ∧ w' t ≠ z := by
  by_cases ht : Transversal w
  · obtain ⟨u,hu⟩ : ∃ u : α, u ≠ z := by
      by_cases ha : a=z
      · exact ⟨b,by rw [← ha]; exact hab.symm⟩
      · exact ⟨a,ha⟩
    obtain ⟨i,hi⟩ := (ht t.1).surjective u
    obtain ⟨p,hp,hmap⟩ := perm_sign_send a b c hab hac hbc t.2 i false
    let m : Move α := ⟨0,fun j => if j=t.1 then p else Equiv.refl _⟩
    have hm : m.Valid := by
      have he : m.signed=unit := by
        apply Prod.ext
        · rfl
        · funext j
          change negBit (if j=t.1 then p else Equiv.refl _) = false
          by_cases h : j=t.1 <;> simp [h,hp]
      change valid m.signed=true
      rw [he]
      exact unit_valid
    have hs : SplitStrong R m.place := evenMove_splitStrong m hm (Or.inl rfl)
    refine ⟨w ∘ m.place,hs w,?_⟩
    change w (m.place t) ≠ z
    have heq : m.place t=(t.1,i) := by
      apply Prod.ext
      · change t.1-0=t.1
        simp
      · change (if t.1=t.1 then p else Equiv.refl α) t.2=i
        simp [hmap]
    change w (t.1,i)=u at hi
    rw [heq,hi]
    exact hu
  · obtain ⟨s,hs⟩ := hn
    obtain ⟨m,hm,hmove⟩ := move_sends_position a b c hab hac hbc s t
    let w' := w ∘ m.place
    have hre : Related w w' := ⟨m,hm,rfl⟩
    have he : label w = label w' := Quotient.sound hre
    have hnt : ¬Transversal w' := fun h => ht ((same_transversal_cell w).mp (he.trans ((same_transversal_cell _).mpr h)))
    have hz : fourAlt (R := R) w=0 := by
      by_contra h
      exact ht ((fourAlt_nonzero _).mp h)
    have hz' : fourAlt (R := R) w'=0 := by
      by_contra h
      exact hnt ((fourAlt_nonzero _).mp h)
    refine ⟨w',?_,?_⟩
    · apply Prod.ext
      · exact he.symm
      · change fourAlt (R := R) w'=fourAlt (R := R) w
        rw [hz',hz]
    · change w (m.place t) ≠ z
      simpa [hmove] using hs

end Cameron.Blocks
