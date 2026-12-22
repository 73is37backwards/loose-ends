module

public import problems.bras_amoros_even_gap_growth.lean.Words
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


namespace EvenGapGrowth

def succEmb : ℕ ↪ ℕ := ⟨fun x => x+1, by intro x y h; change x+1=y+1 at h; omega⟩

def marks (f : Symbol → Bool) : Word → Finset ℕ
  | [] => ∅
  | s::w => if f s then insert 1 ((marks f w).map succEmb) else (marks f w).map succEmb

theorem marks_mem_bound {f : Symbol → Bool} {w : Word} {k : ℕ}
    (h : k ∈ marks f w) : 1 ≤ k ∧ k ≤ w.length := by
  induction w generalizing k with
  | nil => simp [marks] at h
  | cons s w ih =>
    cases hs : f s
    · simp [marks,hs,Finset.mem_map,succEmb] at h
      obtain ⟨j,hj,rfl⟩ := h
      obtain ⟨h1,h2⟩ := ih hj
      change 1 ≤ j+1 ∧ j+1 ≤ w.length+1
      omega
    · simp [marks,hs,Finset.mem_map,succEmb] at h
      rcases h with rfl | ⟨j,hj,rfl⟩
      · simp
      · obtain ⟨h1,h2⟩ := ih hj
        change 1 ≤ j+1 ∧ j+1 ≤ w.length+1
        omega

theorem marks_one {f : Symbol → Bool} {s : Symbol} {w : Word} :
    1 ∈ marks f (s::w) ↔ f s = true := by
  have hn : 1 ∉ (marks f w).map succEmb := by
    intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    have := (marks_mem_bound hj).1
    change j+1=1 at he
    omega
  cases hs : f s <;> simp [marks,hs,hn]

theorem marks_succ {f : Symbol → Bool} {s : Symbol} {w : Word} {k : ℕ}
    (hk : k ≥ 1) : k+1 ∈ marks f (s::w) ↔ k ∈ marks f w := by
  have hm : k+1 ∈ (marks f w).map succEmb ↔ k ∈ marks f w := by
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
      change j+1=k+1 at he
      have : j=k := by omega
      simpa [this] using hj
    · intro h
      exact Finset.mem_map.mpr ⟨k,h,rfl⟩
  cases hs : f s
  · simpa only [marks,hs,Bool.false_eq_true,ite_false] using hm
  · rw [marks,hs,ite_eq_left rfl,Finset.mem_insert,hm]
    have : k ≠ 0 := by omega
    simp [this]

theorem marks_card_le (f : Symbol → Bool) (w : Word) :
    (marks f w).card ≤ w.length := by
  have h : marks f w ⊆ Finset.Icc 1 w.length := by
    intro x hx
    simpa using marks_mem_bound hx
  simpa using Finset.card_le_card h

theorem marks_card_cons (f : Symbol → Bool) (s : Symbol) (w : Word) :
    (marks f (s::w)).card = (if f s then 1 else 0)+(marks f w).card := by
  have hn : 1 ∉ (marks f w).map succEmb := by
    intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp h
    have := (marks_mem_bound hj).1
    change j+1=1 at he
    omega
  cases hs : f s <;> simp [marks,hs,Finset.card_insert_of_notMem hn,Nat.add_comm]

def high (w : Word) := marks Prod.fst w
def low (w : Word) := marks Prod.snd w

theorem weight_length (w : Word) : weight w = w.length + (high w).card := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rcases s with ⟨b,c⟩
    cases b <;> simp [weight,high,marks_card_cons,ih,high] <;> omega

theorem marks_injective {w v : Word} (hl : w.length = v.length)
    (hh : high w = high v) (hj : low w = low v) : w = v := by
  induction w generalizing v with
  | nil => exact List.eq_nil_of_length_eq_zero (by simpa using hl.symm) |>.symm
  | cons s w ih =>
    cases v with
    | nil => simp at hl
    | cons t v =>
      have h1 : s.1 = t.1 := by
        have h := SetLike.ext_iff.mp hh 1
        change (1 ∈ marks Prod.fst (s::w)) ↔ (1 ∈ marks Prod.fst (t::v)) at h
        rw [marks_one,marks_one] at h
        exact Bool.eq_iff_iff.mpr h
      have h2 : s.2 = t.2 := by
        have h := SetLike.ext_iff.mp hj 1
        change (1 ∈ marks Prod.snd (s::w)) ↔ (1 ∈ marks Prod.snd (t::v)) at h
        rw [marks_one,marks_one] at h
        exact Bool.eq_iff_iff.mpr h
      have htail (f : Symbol → Bool) (he : marks f (s::w) = marks f (t::v)) :
          marks f w = marks f v := by
        ext k
        by_cases hk : k ≥ 1
        · rw [← marks_succ (s:=s) hk, ← marks_succ (s:=t) hk,he]
        · constructor <;> intro H <;> have := (marks_mem_bound H).1 <;> omega
      exact congrArg₂ List.cons (Prod.ext h1 h2) (ih (by simpa using hl) (htail _ hh) (htail _ hj))

end EvenGapGrowth
