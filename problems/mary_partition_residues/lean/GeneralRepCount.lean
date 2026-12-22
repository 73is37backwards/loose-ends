module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Mary

/-- Finite coefficient lists in ascending exponent order, with the last coefficient nonzero
unless the list is empty. Interior zeros are allowed. -/
def normalized : List ℕ → Prop
  | [] => True
  | a :: xs => (xs = [] → 0 < a) ∧ normalized xs

def weight (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: xs => a + m * weight m xs

theorem normalized_weight_zero (m : ℕ) (hm : 2 ≤ m) (xs : List ℕ) (hn : normalized xs)
    (hw : weight m xs = 0) : xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [normalized] at hn
    simp only [weight] at hw
    have hmul : m * weight m xs = 0 := by omega
    have hz : weight m xs = 0 := (Nat.mul_eq_zero.mp hmul).resolve_left (by omega)
    have h : xs = [] := ih hn.2 hz
    have := hn.1 h
    omega

/-- Exact finite enumeration: choose the quotient weight, then prepend the uniquely
determined number of ones. -/
def reps (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : Finset (List ℕ) :=
  if _h : n = 0 then {[]}
  else (Finset.range (n / m + 1)).attach.biUnion fun j =>
    (reps m hm j.val).image (List.cons (n - m*j.val))
termination_by n
decreasing_by
  have hj := Finset.mem_range.mp j.property
  have := Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by omega : 1 < m)
  omega

theorem mem_reps (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (xs : List ℕ) :
    xs ∈ reps m hm n ↔ normalized xs ∧ weight m xs = n := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    rw [reps]
    split_ifs with h
    · subst n
      constructor
      · intro hm
        have : xs = [] := Finset.mem_singleton.mp hm
        subst xs
        exact ⟨trivial,rfl⟩
      · rintro ⟨hn,hw⟩
        exact Finset.mem_singleton.mpr (normalized_weight_zero m hm xs hn hw)
    · have hpos : 0 < n := Nat.pos_of_ne_zero h
      constructor
      · intro hm
        obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨ys,hy,rfl⟩ := Finset.mem_image.mp hj
        have hjb : j.val ≤ n/m := by have := Finset.mem_range.mp j.property; omega
        have hjlt : j.val < n := lt_of_le_of_lt hjb (Nat.div_lt_self hpos (by omega))
        obtain ⟨hn,hw⟩ := (ih j.val hjlt ys).mp hy
        refine ⟨⟨?_,hn⟩,?_⟩
        · intro hz
          subst ys
          simp [weight] at hw
          simp [← hw, hpos]
        · simp only [weight,hw]
          have hmul : j.val * m ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hjb
          rw [Nat.mul_comm m j.val]
          omega
      · rintro ⟨hn,hw⟩
        cases xs with
        | nil => simp [weight] at hw; omega
        | cons a ys =>
          simp only [normalized] at hn
          simp only [weight] at hw
          have hjb : weight m ys ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [Nat.mul_comm]; omega)
          have hjlt : weight m ys < n := lt_of_le_of_lt hjb (Nat.div_lt_self hpos (by omega))
          let j : {x // x ∈ Finset.range (n/m+1)} :=
            ⟨weight m ys,Finset.mem_range.mpr (by omega)⟩
          apply Finset.mem_biUnion.mpr
          refine ⟨j,Finset.mem_attach _ _,Finset.mem_image.mpr ⟨ys,?_,?_⟩⟩
          · exact (ih (weight m ys) hjlt ys).mpr ⟨hn.2,rfl⟩
          · congr 1
            change n - m * weight m ys = a
            omega

def b (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : ℕ := (reps m hm n).card

theorem b_zero (m : ℕ) (hm : 2 ≤ m) : b m hm 0 = 1 := by rw [b,reps]; simp

theorem b_sum (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : b m hm n = ∑ j ∈ Finset.range (n/m+1), b m hm j := by
  by_cases hn : n=0
  · subst n; simp
  unfold b
  rw [reps]
  simp only [dite_eq_right hn]
  rw [Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
    exact Finset.sum_attach _ (fun j => (reps m hm j).card)
  · intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro xs hjx hkx
    rcases Finset.mem_image.mp hjx with ⟨ys,hy,hyx⟩
    rcases Finset.mem_image.mp hkx with ⟨zs,hz,hzx⟩
    have hh := hyx.trans hzx.symm
    have heq := (List.cons.inj hh).2
    have hwy := ((mem_reps m hm _ _).mp hy).2
    have hwz := ((mem_reps m hm _ _).mp hz).2
    subst zs
    apply hjk
    exact Subtype.ext (hwy.symm.trans hwz)

theorem b_succ (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    b m hm (n+1) = b m hm n + (if (n+1)%m=0 then b m hm ((n+1)/m) else 0) := by
  calc
    b m hm (n+1) = ∑ j ∈ Finset.range ((n+1)/m+1), b m hm j := b_sum m hm _
    _ = (∑ j ∈ Finset.range (n/m+1), b m hm j) +
        (if (n+1)%m=0 then b m hm ((n+1)/m) else 0) := by
          split_ifs with h
          · have heq : (n+1)/m = n/m+1 := Nat.succ_div_of_mod_eq_zero h
            rw [heq,Finset.sum_range_succ]
          · have heq : (n+1)/m = n/m := Nat.succ_div_of_mod_ne_zero h
            rw [heq,add_zero]
    _ = _ := by rw [← b_sum m hm n]

end Mary
