module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
@[expose] public section

namespace LSZTightCycles.GeneralCycle

theorem step_step {n : ℕ} (i : Fin n) (a b : ℕ) : step (step i a) b=step i (a+b) := by
  apply Fin.ext
  change (((i.val+a)%n+b)%n)=((i.val+(a+b))%n)
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem next_step {n : ℕ} (i : Fin n) (a : ℕ) : step (next i) a=next (step i a) := by
  unfold next
  rw [step_step,step_step,Nat.add_comm 1 a]

/-- Rotate the assigned vertex ranks by s physical positions. -/
def shiftRank (n s : ℕ) (P : ℕ→ℕ) : ℕ→ℕ := fun i=>P ((i+s)%n)

theorem shiftRank_order {n s : ℕ} {P : ℕ→ℕ} (hP : RankOrder n P) (hs : s<n) :
    RankOrder n (shiftRank n s P) := by
  constructor
  · intro i
    exact hP.1 (step i s)
  · intro i j h
    have H : step i s=step j s := hP.2 h
    have hr (a : Fin n) : step a s=step (⟨s,hs⟩ : Fin n) a.val := by
      apply Fin.ext
      change ((a.val+s)%n)=((s+a.val)%n)
      rw [Nat.add_comm a.val s]
    rw [hr i,hr j] at H
    exact Fin.ext (step_inj ⟨s,hs⟩ i.isLt j.isLt H)

theorem rankAt_shift {n : ℕ} (k s : ℕ) (P : ℕ→ℕ) (i : Fin n) (a : ℕ) :
    rankAt n k (shiftRank n s P) i.val a=rankAt n k P (step i s).val a := by
  have H (b : ℕ) : (((i.val+b)%n+s)%n)=(((step i s).val+b)%n) := by
    change (((i.val+b)%n+s)%n)=(((i.val+s)%n+b)%n)
    rw [Nat.mod_add_mod,Nat.mod_add_mod]
    congr 1
    omega
  unfold rankAt shiftRank
  simp only [H]

theorem rankPair_shift {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (s : ℕ) (P : ℕ→ℕ) (i : Fin n) :
    rankPair k (shiftRank n s P) i=rankPair k P (step i s) := by
  rw [rankPair_eq_rankAt hk hn (shiftRank n s P) i,rankPair_eq_rankAt hk hn P (step i s)]
  change (rankAt n k (shiftRank n s P) i.val 0,rankAt n k (shiftRank n s P) (next i).val (k-1)) =
    (rankAt n k P (step i s).val 0,rankAt n k P (next (step i s)).val (k-1))
  rw [rankAt_shift,rankAt_shift,next_step]

theorem wordRealized_rotate {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (U V : List (ℕ×ℕ)) (h : WordRealized n k (U++V)) :
    WordRealized n k (V++U) := by
  obtain ⟨P,hP,hE⟩ := h
  by_cases hv : V=[]
  · subst V
    simpa using (show WordRealized n k (U++[]) from ⟨P,hP,hE⟩)
  have hvlen : 0<V.length := List.length_pos_iff.mpr hv
  have hlen : U.length+V.length=n := by
    have H := congrArg List.length hE
    simpa only [tape_length,List.length_append,eq_comm] using H
  refine ⟨shiftRank n U.length P,shiftRank_order hP (by omega),?_⟩
  apply List.ext_getElem
  · rw [tape_length,List.length_append]
    omega
  · intro j hj hj'
    have hjn : j<n := by rw [tape_length] at hj; exact hj
    let i : Fin n := ⟨j,hjn⟩
    have H := tape_get n k (shiftRank n U.length P) i
    rw [rankPair_shift hk hn] at H
    have H' := tape_get n k P (step i U.length)
    rw [←H'] at H
    have hval : (step i U.length).val = (j+U.length)%n := rfl
    by_cases h : j<V.length
    · have hlt : j+U.length<n := by omega
      have hh : (step i U.length).val=j+U.length := by rw [hval,Nat.mod_eq_of_lt hlt]
      have hR : (tape n k P)[(step i U.length).val]'(by rw [tape_length]; exact (step i U.length).isLt) =
          V[j] := by
        simp only [hE,hh,List.getElem_append_right (by omega : U.length≤j+U.length),Nat.add_sub_cancel]
      rw [hR] at H
      show (tape n k (shiftRank n U.length P))[j]=_
      rw [H,List.getElem_append_left h]
    · have hlt : n≤j+U.length := by omega
      have hlt' : j+U.length-n<n := by omega
      have hh : (step i U.length).val=j-V.length := by
        rw [hval,Nat.mod_eq_sub_mod hlt,Nat.mod_eq_of_lt hlt']
        omega
      have hR : (tape n k P)[(step i U.length).val]'(by rw [tape_length]; exact (step i U.length).isLt) =
          U[j-V.length]'(by omega) := by
        simp only [hE,hh,List.getElem_append_left (by omega : j-V.length<U.length)]
      rw [hR] at H
      show (tape n k (shiftRank n U.length P))[j]=_
      rw [H,List.getElem_append_right (by omega : V.length≤j)]

def reflectPair (k : ℕ) (p : ℕ×ℕ) : ℕ×ℕ := (k+1-p.1,k+1-p.2)

theorem rankPair_reverse {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) :
    rankPair k (reverseRank n P) i = reflectPair k (rankPair k P i) := by
  have h1 := rankCount_reverse hn hP i i (current_mem hk hn i)
  have h2 := rankCount_reverse hn hP (next i) (incoming k i) (incoming_mem hk hn i)
  apply Prod.ext
  · unfold rankPair reflectPair
    dsimp
    omega
  · unfold rankPair reflectPair
    dsimp
    omega

theorem wordRealized_reflect {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (W : List (ℕ×ℕ)) (h : WordRealized n k W) :
    WordRealized n k (W.map (reflectPair k)) := by
  obtain ⟨P,hP,hE⟩ := h
  refine ⟨reverseRank n P,reverseRank_order hP,?_⟩
  rw [←hE]
  unfold tape
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  exact rankPair_reverse hk hn hP i


end LSZTightCycles.GeneralCycle
