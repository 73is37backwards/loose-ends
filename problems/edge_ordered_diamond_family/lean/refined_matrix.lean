module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic

@[expose] public section

namespace OrderedDiamondFamily

inductive Pattern
  | separated
  | alternating
  | nested
  deriving DecidableEq

abbrev Row : ℕ → Type
  | 0 => Empty
  | k+1 => Option (Row k)

abbrev Column : ℕ → Type
  | 0 => Unit
  | k+1 => Column k × Fin (k+1)

instance rowFinite : ∀ k, Fintype (Row k)
  | 0 => inferInstanceAs (Fintype Empty)
  | k+1 => by
      change Fintype (Option (Row k))
      letI := rowFinite k
      infer_instance

instance columnFinite : ∀ k, Fintype (Column k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => by
      change Fintype (Column k × Fin (k+1))
      letI := columnFinite k
      infer_instance

@[simp] theorem card_row (k : ℕ) : Fintype.card (Row k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Option (Row k)) = k+1
    simp [ih]

@[simp] theorem card_column (k : ℕ) : Fintype.card (Column k) = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Column k × Fin (k+1)) = (k+1).factorial
    rw [Fintype.card_prod, ih, Fintype.card_fin, Nat.factorial_succ, Nat.mul_comm]

abbrev Matrix (k : ℕ) := Row k × Column k → ℕ

/-- Distinct reordered pairs correspond to D₀, D₁, D₂, respectively,
with a new smallest edge joining the two columns. -/
def MatrixWitness {k : ℕ} (kind : Pattern) (L : Matrix k)
    (x y : Column k) (a b : Row k) : Prop :=
  match kind with
  | .separated => L (a,x) < L (b,x) ∧ L (b,x) < L (b,y) ∧ L (b,y) < L (a,y)
  | .alternating => L (a,x) < L (b,y) ∧ L (b,y) < L (b,x) ∧ L (b,x) < L (a,y)
  | .nested => L (a,x) < L (b,y) ∧ L (b,y) < L (a,y) ∧ L (a,y) < L (b,x)

private noncomputable def rankOrder {k : ℕ} (L : Matrix k) (hL : Function.Injective L)
    (x : Column k) : Fin k ≃ Row k := by
  letI : LinearOrder (Row k) := LinearOrder.lift' (fun r : Row k => L (r,x))
    (fun _ _ h => congrArg Prod.fst (hL h))
  exact (Fintype.orderIsoFinOfCardEq (Row k) (card_row k)).toEquiv

private theorem rank_lt {k : ℕ} (L : Matrix k) (hL : Function.Injective L)
    (x : Column k) {a b : Fin k} (h : a < b) :
    L (rankOrder L hL x a,x) < L (rankOrder L hL x b,x) := by
  let _ : LinearOrder (Row k) := LinearOrder.lift' (fun r : Row k => L (r,x))
    (fun _ _ h => congrArg Prod.fst (hL h))
  exact (Fintype.orderIsoFinOfCardEq (Row k) (card_row k)).strictMono h

private def span (k : ℕ) : ℕ := 2*(k+1)+2

private def oldOffset {k : ℕ} (kind : Pattern) (s : Fin (k+1)) : ℕ :=
  match kind with
  | .separated => 2*(s.val+1)
  | _ => 2*(k+1-s.val)

private def newOffset {k : ℕ} (kind : Pattern) (s : Fin (k+1)) : ℕ :=
  match kind with
  | .nested => oldOffset kind s+1
  | _ => 2*(k+1)+1

private theorem old_lt_span {k : ℕ} (kind : Pattern) (s : Fin (k+1)) :
    oldOffset kind s < span k := by
  have hs := s.isLt
  cases kind <;> simp only [oldOffset,span] <;> omega

private theorem new_lt_span {k : ℕ} (kind : Pattern) (s : Fin (k+1)) :
    newOffset kind s < span k := by
  have hs := s.isLt
  cases kind <;> simp only [newOffset,oldOffset,span] <;> omega

private theorem old_inj {k : ℕ} (kind : Pattern) : Function.Injective (@oldOffset k kind) := by
  intro s t h
  have hs := s.isLt
  have ht := t.isLt
  apply Fin.ext
  cases kind <;> simp only [oldOffset] at h <;> omega

private theorem offsets_disjoint {k : ℕ} (kind : Pattern) (s t : Fin (k+1)) :
    oldOffset kind s ≠ newOffset kind t := by
  cases kind <;> simp only [oldOffset,newOffset] <;> omega

private def band (k : ℕ) (a r : ℕ) : ℕ :=
  Fintype.card (Column k) + span k*a + r

private theorem lt_band {k a b u v : ℕ} (hab : a < b) (hu : u < span k) :
    band k a u < band k b v := by
  have h := Nat.mul_le_mul_left (span k) (Nat.succ_le_of_lt hab)
  rw [Nat.mul_succ] at h
  unfold band
  omega

private theorem eq_band {k a b u v : ℕ} (hu : u < span k) (hv : v < span k)
    (h : band k a u = band k b v) : a = b ∧ u = v := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hl | he | hr
    · exact False.elim ((lt_band (v:=v) hl hu).ne h)
    · exact he
    · exact False.elim ((lt_band (v:=u) hr hv).ne h.symm)
  subst b
  exact ⟨rfl, Nat.add_left_cancel h⟩

private def oldIndex {k : ℕ} (s : Fin (k+1)) (h : s.val ≠ 0) : Fin k :=
  ⟨s.val-1, by have := s.isLt; omega⟩

private noncomputable def anchor {k : ℕ} (L : Matrix k) (hL : Function.Injective L)
    (x : Column k) (s : Fin (k+1)) (h : s.val ≠ 0) : Row k :=
  rankOrder L hL x (oldIndex s h)

private noncomputable def refineMatrix {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) : Matrix (k+1) :=
  fun p =>
    let q : Option (Row k) × (Column k × Fin (k+1)) := p
    match q.1 with
    | some a => band k (L (a,q.2.1)) (oldOffset kind q.2.2)
    | none => if h : q.2.2.val ≠ 0
      then band k (L (anchor L hL q.2.1 q.2.2 h,q.2.1)) (newOffset kind q.2.2)
      else (Fintype.equivFin (Column k) q.2.1).val

@[simp] private theorem refine_old {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) (a : Row k) (x : Column k) (s : Fin (k+1)) :
    refineMatrix kind L hL (some a,(x,s)) = band k (L (a,x)) (oldOffset kind s) := rfl

private theorem refine_new_pos {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) (x : Column k) (s : Fin (k+1)) (h : s.val ≠ 0) :
    refineMatrix kind L hL (none,(x,s)) =
      band k (L (anchor L hL x s h,x)) (newOffset kind s) := by
  simp [refineMatrix,h]

private theorem refine_new_zero {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) (x : Column k) (s : Fin (k+1)) (h : s.val = 0) :
    refineMatrix kind L hL (none,(x,s)) = (Fintype.equivFin (Column k) x).val := by
  simp [refineMatrix,h]

end OrderedDiamondFamily

namespace OrderedDiamondFamily

private theorem base_le_band (k a r : ℕ) : Fintype.card (Column k) ≤ band k a r := by
  unfold band
  omega

private theorem refine_injective {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) : Function.Injective (refineMatrix kind L hL) := by
  intro p q hh
  change Option (Row k) × (Column k × Fin (k+1)) at p q
  rcases p with ⟨a,x,s⟩
  rcases q with ⟨b,y,t⟩
  cases a with
  | none =>
    cases b with
    | none =>
      by_cases hs : s.val = 0 <;> by_cases ht : t.val = 0
      · rw [refine_new_zero kind L hL x s hs, refine_new_zero kind L hL y t ht] at hh
        have hxy := (Fintype.equivFin (Column k)).injective (Fin.ext hh)
        have hst : s = t := Fin.ext (hs.trans ht.symm)
        subst y
        subst t
        rfl
      · rw [refine_new_zero kind L hL x s hs, refine_new_pos kind L hL y t ht] at hh
        have h := (Fintype.equivFin (Column k) x).isLt
        have hband := base_le_band k (L (anchor L hL y t ht,y)) (newOffset kind t)
        omega
      · rw [refine_new_pos kind L hL x s hs, refine_new_zero kind L hL y t ht] at hh
        have h := (Fintype.equivFin (Column k) y).isLt
        have hband := base_le_band k (L (anchor L hL x s hs,x)) (newOffset kind s)
        omega
      · rw [refine_new_pos kind L hL x s hs, refine_new_pos kind L hL y t ht] at hh
        have h := hL (eq_band (new_lt_span kind s) (new_lt_span kind t) hh).1
        have hxy : x = y := congrArg Prod.snd h
        subst y
        have hst := (rankOrder L hL x).injective (congrArg Prod.fst h)
        have hv : s = t := by
          apply Fin.ext
          have h := congrArg Fin.val hst
          change s.val-1 = t.val-1 at h
          omega
        subst t
        rfl
    | some b =>
      rw [refine_old] at hh
      by_cases hs : s.val = 0
      · rw [refine_new_zero kind L hL x s hs] at hh
        have h := (Fintype.equivFin (Column k) x).isLt
        have hband := base_le_band k (L (b,y)) (oldOffset kind t)
        omega
      · rw [refine_new_pos kind L hL x s hs] at hh
        exact False.elim (offsets_disjoint kind t s
          (eq_band (new_lt_span kind s) (old_lt_span kind t) hh).2.symm)
  | some a =>
    cases b with
    | none =>
      rw [refine_old] at hh
      by_cases ht : t.val = 0
      · rw [refine_new_zero kind L hL y t ht] at hh
        have h := (Fintype.equivFin (Column k) y).isLt
        have hband := base_le_band k (L (a,x)) (oldOffset kind s)
        omega
      · rw [refine_new_pos kind L hL y t ht] at hh
        exact False.elim (offsets_disjoint kind s t
          (eq_band (old_lt_span kind s) (new_lt_span kind t) hh).2)
    | some b =>
      rw [refine_old,refine_old] at hh
      obtain ⟨hm,hc⟩ := eq_band (old_lt_span kind s) (old_lt_span kind t) hh
      have hab : a = b := congrArg Prod.fst (hL hm)
      have hxy : x = y := congrArg Prod.snd (hL hm)
      have hst := old_inj kind hc
      subst b
      subst y
      subst t
      rfl

/-- All previously witnessed comparisons survive the replacement of each old
edge by a small, disjoint ordered interval of new labels. -/
private theorem preserve_witness {k : ℕ} {kind : Pattern} {L : Matrix k}
    (hL : Function.Injective L) {x y : Column k} {a b : Row k}
    (hw : MatrixWitness kind L x y a b) (s t : Fin (k+1)) :
    MatrixWitness kind (refineMatrix kind L hL) (x,s) (y,t) (some a) (some b) := by
  have lift {u v : Row k} {p q : Column k} {i j : Fin (k+1)}
      (h : L (u,p) < L (v,q)) : refineMatrix kind L hL (some u,(p,i)) <
        refineMatrix kind L hL (some v,(q,j)) := by
    exact lt_band h (old_lt_span kind i)
  cases kind <;> exact ⟨lift hw.1,lift hw.2.1,lift hw.2.2⟩

/-- If two children of the same column have different insertion ranks, the
old row anchored by the later rank supplies the second row of their witness. -/
private theorem sibling_witness {k : ℕ} (kind : Pattern) (L : Matrix k)
    (hL : Function.Injective L) (x : Column k) {r s : Fin (k+1)} (hrs : r < s) :
    ∃ b : Row k, MatrixWitness kind (refineMatrix kind L hL) (x,r) (x,s) none (some b) := by
  have hrs' : r.val < s.val := hrs
  have hs : s.val ≠ 0 := by omega
  let a := anchor L hL x s hs
  have low (u : Fin (k+1)) :
      refineMatrix kind L hL (none,(x,r)) < refineMatrix kind L hL (some a,(x,u)) := by
    rw [refine_old]
    by_cases hr : r.val = 0
    · rw [refine_new_zero kind L hL x r hr]
      exact lt_of_lt_of_le (Fintype.equivFin (Column k) x).isLt
        (base_le_band k (L (a,x)) (oldOffset kind u))
    · rw [refine_new_pos kind L hL x r hr]
      have hlt : oldIndex r hr < oldIndex s hs := by
        change r.val-1 < s.val-1
        omega
      exact lt_band (rank_lt L hL x hlt) (new_lt_span kind r)
  have he : refineMatrix kind L hL (none,(x,s)) =
      band k (L (a,x)) (newOffset kind s) := refine_new_pos kind L hL x s hs
  refine ⟨a,?_⟩
  cases kind
  · refine ⟨low r,?_,?_⟩
    · change band k (L (a,x)) (oldOffset .separated r) <
        band k (L (a,x)) (oldOffset .separated s)
      simp only [band, oldOffset]
      omega
    · rw [refine_old, he]
      simp only [band, oldOffset, newOffset]
      have ht := s.isLt
      omega
  · refine ⟨low s,?_,?_⟩
    · change band k (L (a,x)) (oldOffset .alternating s) <
        band k (L (a,x)) (oldOffset .alternating r)
      simp only [band, oldOffset]
      have hr := r.isLt
      have ht := s.isLt
      omega
    · rw [refine_old, he]
      simp only [band, oldOffset, newOffset]
      omega
  · refine ⟨low s,?_,?_⟩
    · rw [refine_old,he]
      simp only [band,oldOffset,newOffset]
      omega
    · rw [refine_old,he]
      simp only [band,oldOffset,newOffset]
      have hr := r.isLt
      have ht := s.isLt
      omega

/-- k! columns and k rows suffice for each reversed ordering of the diamond.
Every distinct column pair supplies the prescribed strict four-edge order. -/
theorem matrices (kind : Pattern) (k : ℕ) :
    ∃ L : Matrix k, Function.Injective L ∧ ∀ x y, x ≠ y →
      ∃ a b, a ≠ b ∧ (MatrixWitness kind L x y a b ∨ MatrixWitness kind L y x a b) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro p
      exact Empty.elim p.1
    · intro x y h
      exact False.elim (h (Subsingleton.elim (α:=Unit) x y))
  | succ k ih =>
    obtain ⟨L,hL,hW⟩ := ih
    refine ⟨refineMatrix kind L hL, refine_injective kind L hL, ?_⟩
    intro x y h
    change Column k × Fin (k+1) at x y
    rcases x with ⟨x,r⟩
    rcases y with ⟨y,s⟩
    by_cases hxy : x = y
    · subst y
      have hrs : r ≠ s := fun hr => h (by rw [hr])
      rcases lt_or_gt_of_ne hrs with hl | hr
      · obtain ⟨a,hA⟩ := sibling_witness kind L hL x hl
        exact ⟨none,some a,by simp,Or.inl hA⟩
      · obtain ⟨a,hA⟩ := sibling_witness kind L hL x hr
        exact ⟨none,some a,by simp,Or.inr hA⟩
    · obtain ⟨a,b,hab,hW⟩ := hW x y hxy
      refine ⟨some a,some b,by simpa using hab,?_⟩
      rcases hW with hl | hr
      · exact Or.inl (preserve_witness hL hl r s)
      · exact Or.inr (preserve_witness hL hr s r)

end OrderedDiamondFamily

