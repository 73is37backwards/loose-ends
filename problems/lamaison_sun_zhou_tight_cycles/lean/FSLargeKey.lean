module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCComplementRank
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open Finset

/-- Compress an injective natural-valued order key to the ranks 1,...,n. -/
def fsKeyRank (n : ℕ) (Q : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((univ : Finset (Fin n)).filter (fun v => Q v.val < Q x)).card + 1

theorem fsKeyRank_strict {n : ℕ} {Q : ℕ → ℕ} {a b : Fin n}
    (h : Q a.val < Q b.val) : fsKeyRank n Q a.val < fsKeyRank n Q b.val := by
  unfold fsKeyRank
  have H : ((univ : Finset (Fin n)).filter (fun v => Q v.val < Q a.val)).card <
      ((univ : Finset (Fin n)).filter (fun v => Q v.val < Q b.val)).card := by
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hv).2 h⟩
    · intro e
      have ha : a ∈ (univ : Finset (Fin n)).filter (fun v => Q v.val < Q b.val) :=
        mem_filter.mpr ⟨mem_univ _,h⟩
      rw [←e] at ha
      exact (lt_irrefl _) (mem_filter.mp ha).2
  omega

theorem fsKeyRank_lt_iff {n : ℕ} {Q : ℕ → ℕ}
    (a b : Fin n) : fsKeyRank n Q a.val < fsKeyRank n Q b.val ↔ Q a.val < Q b.val := by
  constructor
  · intro h
    by_contra! h'
    rcases lt_or_eq_of_le h' with hlt | he
    · have h'' := fsKeyRank_strict (n:=n) (Q:=Q) (a:=b) (b:=a) hlt
      omega
    · unfold fsKeyRank at h
      rw [he] at h
      exact (lt_irrefl _) h
  · exact fsKeyRank_strict (n:=n) (Q:=Q) (a:=a) (b:=b)

theorem fsKeyRank_order {n : ℕ} {Q : ℕ → ℕ}
    (hQ : Function.Injective (fun i : Fin n => Q i.val)) : RankOrder n (fsKeyRank n Q) := by
  constructor
  · intro a
    unfold fsKeyRank
    have H : ((univ : Finset (Fin n)).filter (fun v => Q v.val < Q a.val)).card <
        (univ : Finset (Fin n)).card := by
      apply card_lt_card
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _,?_⟩
      intro e
      have H : a ∈ (univ : Finset (Fin n)) := mem_univ _
      rw [←e] at H
      exact (lt_irrefl _) (mem_filter.mp H).2
    rw [card_univ,Fintype.card_fin] at H
    omega
  · intro a b h
    change fsKeyRank n Q a.val=fsKeyRank n Q b.val at h
    apply hQ
    change Q a.val=Q b.val
    rcases lt_trichotomy (Q a.val) (Q b.val) with H|H|H
    · have H' := fsKeyRank_strict (n:=n) (Q:=Q) (a:=a) (b:=b) H
      omega
    · exact H
    · have H' := fsKeyRank_strict (n:=n) (Q:=Q) (a:=b) (b:=a) H
      omega

theorem fsKeyRank_count {n : ℕ} (Q : ℕ → ℕ) (E : Finset (Fin n)) (v : Fin n) :
    rankCount (fsKeyRank n Q) E v = (E.filter (fun x => Q x.val < Q v.val)).card := by
  unfold rankCount
  congr 1
  ext x
  simp only [mem_filter,fsKeyRank_lt_iff]

/-- A transition is diagonal whenever its two deleted keys cut the common face identically. -/
theorem fs_diagonal_of_cut {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    (Q : ℕ → ℕ) (i : Fin n)
    (h : ∀ x∈shadow k i i, (Q x.val < Q i.val ↔ Q x.val < Q (incoming k i).val)) :
    (rankPair k (fsKeyRank n Q) i).1 = (rankPair k (fsKeyRank n Q) i).2 := by
  let j := incoming k i
  let P := fsKeyRank n Q
  have H1 := rankCount_erase_add P (edge k i) i i (current_mem hk hn i)
  have H2 := rankCount_erase_add P (edge k (next i)) j j (incoming_mem hk hn i)
  simp only [lt_irrefl,ite_false,Nat.add_zero] at H1 H2
  change rankCount P (shadow k i i) i=rankCount P (edge k i) i at H1
  change rankCount P (shadow k (next i) j) j=rankCount P (edge k (next i)) j at H2
  rw [←consecutive_shadow_eq hk hn i] at H2
  change rankCount P (edge k i) i+1=rankCount P (edge k (next i)) j+1
  rw [←H1,←H2,fsKeyRank_count,fsKeyRank_count]
  congr 1
  congr 1
  ext x
  simp only [mem_filter,and_congr_right_iff]
  exact h x

/-- Lexicographic natural key with bounded second component. -/
def fsBlockKey (m : ℕ) (A B : ℕ → ℕ) (v : ℕ) : ℕ := m*A v+B v

theorem fsBlockKey_lt {m : ℕ} {A B : ℕ → ℕ} {a b : ℕ} (ha : B a < m) (hb : B b < m) :
    fsBlockKey m A B a < fsBlockKey m A B b ↔
      A a < A b ∨ (A a=A b ∧ B a<B b) := by
  unfold fsBlockKey
  rcases lt_trichotomy (A a) (A b) with h|h|h
  · have H : m*A a+B a < m*A b+B b := by
      have H' := Nat.mul_le_mul_left m (show A a+1≤A b by omega)
      rw [Nat.mul_add,Nat.mul_one] at H'
      omega
    simp [h,H]
  · rw [h]
    simp
  · have H : m*A b+B b < m*A a+B a := by
      have H' := Nat.mul_le_mul_left m (show A b+1≤A a by omega)
      rw [Nat.mul_add,Nat.mul_one] at H'
      omega
    have h' : ¬ A a<A b := not_lt_of_gt h
    have h'' : A a≠A b := ne_of_gt h
    simp [h',h'',not_lt_of_gt H]

theorem fsBlockKey_inj {m : ℕ} {A B : ℕ → ℕ} {a b : ℕ}
    (ha : B a < m) (hb : B b < m) (h : fsBlockKey m A B a=fsBlockKey m A B b) :
    A a=A b ∧ B a=B b := by
  have f := fsBlockKey_lt (A:=A) ha hb
  have g := fsBlockKey_lt (A:=A) hb ha
  have H1 : ¬(A a<A b ∨ (A a=A b ∧ B a<B b)) := fun H=> (lt_irrefl _) (h ▸ f.mpr H)
  have H2 : ¬(A b<A a ∨ (A b=A a ∧ B b<B a)) := fun H=> (lt_irrefl _) (h.symm ▸ g.mpr H)
  have hA : A a=A b := by omega
  exact ⟨hA,by omega⟩

end LSZTightCycles.GeneralCycle
