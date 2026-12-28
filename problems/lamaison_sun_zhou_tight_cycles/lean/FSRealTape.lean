module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeData
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCComplementRank
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsPair_actual {n k : ℕ} (hn : 0<n) (P : ℕ→ℕ) (a : ℕ) :
    fsPair (tape n k P) a=rankPair k P (⟨a%n,Nat.mod_lt _ hn⟩ : Fin n) := by
  let i : Fin n := ⟨a%n,Nat.mod_lt _ hn⟩
  have H := tape_get n k P i
  unfold fsPair
  rw [tape_length]
  rw [List.getElem?_eq_getElem (by rw [tape_length]; exact i.isLt)]
  exact H

theorem fsPair_actual_shift {n k : ℕ} (hn : 0<n) (P : ℕ→ℕ) (a d : ℕ) :
    fsPair (tape n k P) (a+d)=rankPair k P (step (⟨a%n,Nat.mod_lt _ hn⟩ : Fin n) d) := by
  rw [fsPair_actual hn]
  congr 1
  apply Fin.ext
  change (a+d)%n=((a%n+d)%n)
  rw [Nat.mod_add_mod]

theorem rankCount_lt_of_between {n : ℕ} (P : ℕ→ℕ) (E : Finset (Fin n)) (x y v : Fin n)
    (hx : P x.val≤P v.val) (hy : P v.val<P y.val) (hv : v∈E) :
    rankCount P E x<rankCount P E y := by
  unfold rankCount
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hze,hp⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hze,by omega⟩
  · intro h
    have H : v∈E.filter (fun z=>P z.val<P y.val) := mem_filter.mpr ⟨hv,hy⟩
    rw [←h] at H
    exact (not_lt_of_ge hx) (mem_filter.mp H).2

/-- A diagonal transition preserves the rank of every continuing vertex. -/
theorem rankCount_diagonal {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i v : Fin n)
    (hv : v∈shadow k i i) (hd : (rankPair k P i).1=(rankPair k P i).2) :
    rankCount P (edge k i) v=rankCount P (edge k (next i)) v := by
  let x := incoming k i
  let E := shadow k i i
  have hv' : v∈shadow k (next i) x := (consecutive_shadow_eq hk hn i) ▸ hv
  have H1 := rankCount_erase_add P (edge k i) i i (current_mem hk hn i)
  have H2 := rankCount_erase_add P (edge k (next i)) x x (incoming_mem hk hn i)
  change rankCount P E i+(if P i.val<P i.val then 1 else 0)=_ at H1
  change rankCount P (shadow k (next i) x) x+(if P x.val<P x.val then 1 else 0)=_ at H2
  rw [←consecutive_shadow_eq hk hn i] at H2
  simp at H1 H2
  change rankCount P E i=rankCount P (edge k i) i at H1
  change rankCount P E x=rankCount P (edge k (next i)) x at H2
  change rankCount P (edge k i) i+1=rankCount P (edge k (next i)) x+1 at hd
  have hEq : rankCount P E i=rankCount P E x := by omega
  have H3 := rankCount_erase_add P (edge k i) i v (current_mem hk hn i)
  have H4 := rankCount_erase_add P (edge k (next i)) x v (incoming_mem hk hn i)
  change rankCount P E v+(if P i.val<P v.val then 1 else 0)=_ at H3
  change rankCount P (shadow k (next i) x) v+(if P x.val<P v.val then 1 else 0)=_ at H4
  rw [←consecutive_shadow_eq hk hn i] at H4
  change rankCount P E v+(if P x.val<P v.val then 1 else 0)=rankCount P (edge k (next i)) v at H4
  have hvi : v≠i := (mem_erase.mp hv).1
  have hvx : v≠x := (mem_erase.mp hv').1
  have hPvi : P v.val≠P i.val := fun h=>hvi (hP.2 h)
  have hPvx : P v.val≠P x.val := fun h=>hvx (hP.2 h)
  by_cases h : P i.val<P v.val
  · have h' : P x.val<P v.val := by
      by_contra hn'
      have hl := rankCount_lt_of_between P E i x v (by omega) (by omega) hv
      omega
    rw [ite_eq_left h] at H3
    rw [ite_eq_left h'] at H4
    omega
  · have h' : ¬P x.val<P v.val := by
      intro hx
      have hl := rankCount_lt_of_between P E x i v (by omega) (by omega) hv
      omega
    rw [ite_eq_right h] at H3
    rw [ite_eq_right h'] at H4
    omega

theorem next_step_eq {n : ℕ} (i : Fin n) (d : ℕ) :
    next (step i d)=step i (d+1) := by unfold next; exact step_step i d 1

/-- The vertex entering the first transition keeps its rank until it exits,
provided all intervening transitions are diagonal. -/
theorem rankCount_persist {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) (d : ℕ)
    (hpos : 1≤d) (hdk : d≤k)
    (hdiag : ∀ a,1≤a → a<d → (rankPair k P (step i a)).1=(rankPair k P (step i a)).2) :
    rankCount P (edge k (step i d)) (incoming k i)=
      rankCount P (edge k (next i)) (incoming k i) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h0 : d=0
    · subst d
      rfl
    have hmem : incoming k i∈edge k (step i d) := by
      rw [mem_edge (by omega)]
      unfold incoming
      rw [dist_step_step i (a:=d) (b:=k) (by omega) (by omega),ite_eq_left (by omega : d≤k)]
      omega
    have hne : incoming k i≠step i d := by
      intro he
      have := step_inj i (a:=k) (b:=d) (by omega) (by omega) he
      omega
    have hh := rankCount_diagonal hk hn hP (step i d) (incoming k i)
      (mem_erase.mpr ⟨hne,hmem⟩) (hdiag d (by omega) (by omega))
    rw [next_step_eq] at hh
    exact hh.symm.trans (ih (by omega) (by omega) (fun a ha ha' => hdiag a ha (by omega)))

/-- A short intervening diagonal gap forces different incoming/outgoing ranks. -/
theorem rankPair_gap_distinct {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {P : ℕ→ℕ} (hP : RankOrder n P) (i : Fin n) (d : ℕ)
    (hpos : 1≤d) (hdk : d<k)
    (hdiag : ∀ a,1≤a → a<d → (rankPair k P (step i a)).1=(rankPair k P (step i a)).2) :
    (rankPair k P i).2≠(rankPair k P (step i d)).1 := by
  intro he
  have hp := rankCount_persist hk hn hP i d hpos (by omega) hdiag
  have hmem : incoming k i∈edge k (step i d) := by
    rw [mem_edge (by omega)]
    unfold incoming
    rw [dist_step_step i (a:=d) (b:=k) (by omega) (by omega),ite_eq_left (by omega : d≤k)]
    omega
  have hmem' := current_mem hk hn (step i d)
  let v : {v : Fin n // v∈edge k (step i d)} := ⟨incoming k i,hmem⟩
  let u : {v : Fin n // v∈edge k (step i d)} := ⟨step i d,hmem'⟩
  have H : rankIdx hn P (step i d) v.val v.property=rankIdx hn P (step i d) u.val u.property := by
    apply Fin.ext
    unfold rankPair at he
    change rankCount P (edge k (step i d)) (incoming k i)=rankCount P (edge k (step i d)) (step i d)
    omega
  have H' := rankIdx_injective hn hP (step i d) H
  have H'' : incoming k i=step i d := congrArg Subtype.val H'
  have := step_inj i (a:=k) (b:=d) (by omega) (by omega) H''
  omega

theorem fsPair_gap_distinct {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (i d : ℕ)
    (hpos : 1≤d) (hdk : d<k)
    (hdiag : ∀ a,1≤a → a<d → fsDiagonal W (i+a)) :
    (fsPair W i).2≠(fsPair W (i+d)).1 := by
  obtain ⟨P,hP,rfl⟩ := hW
  rw [fsPair_actual (by omega),fsPair_actual_shift (by omega)]
  apply rankPair_gap_distinct hk hn hP _ d hpos hdk
  intro a ha h'a
  have H := hdiag a ha h'a
  unfold fsDiagonal at H
  rw [fsPair_actual_shift (by omega)] at H
  exact H

theorem fsPair_bounds {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (i : ℕ) :
    1≤(fsPair W i).1 ∧ (fsPair W i).1≤k ∧ 1≤(fsPair W i).2 ∧ (fsPair W i).2≤k := by
  obtain ⟨P,hP,rfl⟩ := hW
  rw [fsPair_actual (by omega)]
  unfold rankPair
  have H1 := rankCount_lt hn P (⟨i%n,Nat.mod_lt _ (by omega)⟩ : Fin n) _ (current_mem hk hn _)
  have H2 := rankCount_lt hn P (next (⟨i%n,Nat.mod_lt _ (by omega)⟩ : Fin n)) _ (incoming_mem hk hn _)
  omega


end LSZTightCycles.GeneralCycle
