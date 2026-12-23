module

public import problems.parnas_shraibman_circulant_rank.lean.OrderTwo

set_option warningAsError true
@[expose] public section

open scoped BigOperators

namespace ParnasRank

def ZeroOne {α β : Type*} (M : Matrix α β ℕ) : Prop := ∀ i j, M i j=0 ∨ M i j=1

/-- Factorisation under ordinary arithmetic (equivalently over the nonnegative
integers or the reals for factors whose entries are zero or one). -/
def NatBinaryFactorization {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ A : Matrix α (Fin k) ℕ, ∃ B : Matrix (Fin k) α ℕ,
    ZeroOne A ∧ ZeroOne B ∧ A*B=M

/-- The Boolean matrix product uses OR instead of summation and AND instead
of multiplication. `sup` of Booleans is OR, including the empty OR as false. -/
def BooleanFactorization {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ A : Matrix α (Fin k) Bool, ∃ B : Matrix (Fin k) α Bool,
    ∀ i j, decide (M i j=1) = Finset.univ.sup (fun z => A i z && B z j)

private theorem bool_sup_true {k : ℕ} (f : Fin k → Bool) :
    Finset.univ.sup f = true ↔ ∃ z, f z=true := by
  have h : Finset.univ.sup f = false ↔ ∀ z, f z=false := by
    simpa using (Finset.sup_eq_bot_iff f Finset.univ)
  cases he : Finset.univ.sup f with
  | false =>
      have hn := h.mp he
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨z,hz⟩
      rw [hn z] at hz
      exact Bool.false_ne_true hz
  | true =>
      simp only [true_iff]
      by_contra hn
      have hf : ∀ z, f z=false := by
        intro z
        cases hz : f z <;> simp_all
      have hf' := h.mpr hf
      rw [he] at hf'
      contradiction

/-- Exact equivalence of Boolean factorisation and covering by all-one rectangles. -/
theorem boolean_factorization_iff_rectCover {α : Type*} (M : Matrix α α ℕ) (k : ℕ) :
    BooleanFactorization M k ↔ RectCover M k := by
  classical
  constructor
  · rintro ⟨A,B,h⟩
    refine ⟨fun z => {i | A i z=true}, fun z => {j | B z j=true}, ?_⟩
    intro i j
    have H := bool_sup_true (fun z => A i z && B z j)
    rw [← h i j] at H
    simpa using H
  · rintro ⟨R,C,h⟩
    refine ⟨fun i z => decide (i∈R z), fun z j => decide (j∈C z), ?_⟩
    intro i j
    have H := bool_sup_true (fun z => decide (i∈R z) && decide (j∈C z))
    have he : decide (M i j=1)=true ↔
        Finset.univ.sup (fun z => decide (i∈R z) && decide (j∈C z))=true := by
      rw [H]
      simpa using h i j
    change decide (M i j=1) = Finset.univ.sup (fun z => decide (i∈R z) && decide (j∈C z))
    cases hb : decide (M i j=1) <;>
      cases hs : Finset.univ.sup (fun z => decide (i∈R z) && decide (j∈C z)) <;>
      rw [hb,hs] at he <;> simp_all only [Bool.false_eq_true, true_iff, iff_true]

private theorem binary_mul_eq_count {α : Type*} {k : ℕ}
    {A : Matrix α (Fin k) ℕ} {B : Matrix (Fin k) α ℕ} (ha : ZeroOne A) (hb : ZeroOne B)
    (i j : α) :
    (A*B) i j = (Finset.univ.filter (fun z => A i z=1 ∧ B z j=1)).card := by
  calc
    (A*B) i j = ∑ z, A i z * B z j := Matrix.mul_apply ..
    _ = ∑ z, if A i z=1 ∧ B z j=1 then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rcases ha i z with h|h <;> rcases hb z j with h'|h' <;> simp [h,h']
    _ = _ := by simp

private theorem rect_card_of_partition {α : Type*} {M : Matrix α α ℕ} {k : ℕ}
    (hM : ZeroOne M) (R C : Fin k → Set α)
    (hc : ∀ i j, M i j=1 ↔ ∃ z, i ∈ R z ∧ j ∈ C z)
    (hu : ∀ i j z w, (i ∈ R z ∧ j ∈ C z) → (i ∈ R w ∧ j ∈ C w) → z=w)
    (i j : α) : by
      classical
      exact (Finset.univ.filter (fun z => i∈R z ∧ j∈C z)).card = M i j := by
  classical
  by_cases hm : M i j=1
  · rw [hm, Finset.card_eq_one_iff_existsUnique]
    obtain ⟨z,hz⟩ := (hc i j).mp hm
    exact ⟨z, by simpa using hz, fun y hy => hu i j y z (by simpa using hy) hz⟩
  · have hm' : M i j=0 := (hM i j).resolve_right hm
    rw [hm',Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hm ((hc i j).mpr ⟨z, by simpa using hz⟩)

/-- Exact equivalence of ordinary zero-one factorisation and partitioning
ones into all-one rectangles. The hypothesis on the entries excludes arbitrary
non-binary products. -/
theorem nat_binary_factorization_iff_rectPartition {α : Type*} {M : Matrix α α ℕ}
    (hM : ZeroOne M) (k : ℕ) : NatBinaryFactorization M k ↔ RectPartition M k := by
  classical
  constructor
  · rintro ⟨A,B,ha,hb,h⟩
    let R : Fin k → Set α := fun z => {i | A i z=1}
    let C : Fin k → Set α := fun z => {j | B z j=1}
    have hcard (i j : α) : (Finset.univ.filter (fun z => i∈R z ∧ j∈C z)).card=M i j := by
      rw [← h]
      exact (binary_mul_eq_count ha hb i j).symm
    have hcover (i j : α) : M i j=1 ↔ ∃ z, i∈R z ∧ j∈C z := by
      constructor
      · intro hm
        have he := (hcard i j).trans hm
        obtain ⟨z,hz,_⟩ := Finset.card_eq_one_iff_existsUnique.mp he
        exact ⟨z, by simpa using hz⟩
      · rintro ⟨z,hz⟩
        have hp : 0 < (Finset.univ.filter (fun z => i∈R z ∧ j∈C z)).card :=
          Finset.card_pos.mpr ⟨z, by simpa using hz⟩
        rw [hcard i j] at hp
        rcases hM i j with he|he <;> omega
    refine ⟨R,C,hcover, ?_⟩
    intro i j z w hz hw
    have he := (hcard i j).trans ((hcover i j).mpr ⟨z,hz⟩)
    obtain ⟨a,_,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp he
    exact (hu z (by simpa using hz)).trans (hu w (by simpa using hw)).symm
  · rintro ⟨R,C,hc,hu⟩
    let A : Matrix α (Fin k) ℕ := fun i z => if i∈R z then 1 else 0
    let B : Matrix (Fin k) α ℕ := fun z j => if j∈C z then 1 else 0
    have ha : ZeroOne A := by intro i z; simp [A]; tauto
    have hb : ZeroOne B := by intro z j; simp [B]; tauto
    refine ⟨A,B,ha,hb,?_⟩
    ext i j
    rw [binary_mul_eq_count ha hb]
    simpa [A,B] using rect_card_of_partition hM R C hc hu i j

/-- The literal original binary-factorisation definition, with operations over ℤ. -/
def BinaryFactorization {α : Type*} (M : Matrix α α ℕ) (k : ℕ) : Prop :=
  ∃ A : Matrix α (Fin k) ℤ, ∃ B : Matrix (Fin k) α ℤ,
    (∀ i z, A i z=0 ∨ A i z=1) ∧ (∀ z j, B z j=0 ∨ B z j=1) ∧
    A*B=M.map (fun x : ℕ => (x:ℤ))

theorem binary_factorization_iff_nat {α : Type*} (M : Matrix α α ℕ) (k : ℕ) :
    BinaryFactorization M k ↔ NatBinaryFactorization M k := by
  constructor
  · rintro ⟨A,B,ha,hb,hm⟩
    let A' := A.map Int.toNat
    let B' := B.map Int.toNat
    have ha' (i z) : ((A' i z : ℕ):ℤ)=A i z := by
      rcases ha i z with h|h <;> simp [A',h]
    have hb' (z j) : ((B' z j : ℕ):ℤ)=B z j := by
      rcases hb z j with h|h <;> simp [B',h]
    refine ⟨A',B',?_,?_,?_⟩
    · intro i z
      rcases ha i z with h|h <;> simp [A',h]
    · intro z j
      rcases hb z j with h|h <;> simp [B',h]
    · ext i j
      have he := congrFun (congrFun hm i) j
      apply Int.ofNat_inj.mp
      simp only [Matrix.mul_apply]
      push_cast
      simp only [ha',hb']
      simpa [Matrix.mul_apply] using he
  · rintro ⟨A,B,ha,hb,hm⟩
    refine ⟨A.map (fun x : ℕ => (x:ℤ)), B.map (fun x : ℕ => (x:ℤ)), ?_,?_,?_⟩
    · intro i z
      rcases ha i z with h|h <;> simp [h]
    · intro z j
      rcases hb z j with h|h <;> simp [h]
    · ext i j
      have he := congrArg (fun x : ℕ => (x:ℤ)) (congrFun (congrFun hm i) j)
      simpa [Matrix.mul_apply] using he

theorem binary_factorization_iff_rectPartition {α : Type*} {M : Matrix α α ℕ}
    (hM : ZeroOne M) (k : ℕ) : BinaryFactorization M k ↔ RectPartition M k :=
  (binary_factorization_iff_nat M k).trans (nat_binary_factorization_iff_rectPartition hM k)

/-- In the counterexamples, the two factorisation ranks are exactly the order. -/
theorem witness_factorization_ranks {h : ℕ} (hh : 4 ≤ h) :
    IsLeast {k : ℕ | BinaryFactorization (witness h) k} (2*h) ∧
    IsLeast {k : ℕ | BooleanFactorization (witness h) k} (2*h) := by
  have hr := rectangle_ranks_exact (witness_fooling hh)
  rw [Fintype.card_fin] at hr
  convert And.intro hr.2 hr.1 using 2
  · ext k
    exact binary_factorization_iff_rectPartition (witness_zero_one h) k
  · ext k
    exact boolean_factorization_iff_rectCover _ k

/-- The main result with the original integer and Boolean factorisation definitions. -/
theorem counterexample_original_ranks {h : ℕ} (hh : 4 ≤ h) :
    ∃ M : Matrix (Fin (2*h)) (Fin (2*h)) ℕ,
      ZeroOne M ∧ (M.map (fun x : ℕ => (x : ℝ))).rank = h+1 ∧
      IsLeast {k : ℕ | BinaryFactorization M k} (2*h) ∧
      IsLeast {k : ℕ | BooleanFactorization M k} (2*h) ∧
      IsGreatest {k : ℕ | HasIsolation M k} (2*h) ∧
      (∀ er ec : Fin (2*h) ≃ Fin (2*h),
        M ≠ (fun i j => circleMat h (er i) (ec j)) ∧
        M ≠ (fun i j => (circleMat h).transpose (er i) (ec j))) := by
  have hi := isolation_exact (witness_fooling hh)
  rw [Fintype.card_fin] at hi
  have hr := witness_factorization_ranks hh
  exact ⟨witness h,witness_zero_one h,witness_real_rank hh,hr.1,hr.2,hi,witness_not_circulant hh⟩

theorem order_two_original_ranks :
    ∃ M : Matrix (Fin 2) (Fin 2) ℕ,
      ZeroOne M ∧ (M.map (fun x : ℕ => (x : ℝ))).rank = 2 ∧
      IsLeast {k : ℕ | BinaryFactorization M k} 2 ∧
      IsLeast {k : ℕ | BooleanFactorization M k} 2 ∧
      IsGreatest {k : ℕ | HasIsolation M k} 2 ∧
      (∀ er ec : Fin 2 ≃ Fin 2,
        M ≠ (fun i j => circleMat 1 (er i) (ec j)) ∧
        M ≠ (fun i j => (circleMat 1).transpose (er i) (ec j))) := by
  obtain ⟨M,hM,hr,hc,hp,hi,he⟩ := counterexample_order_two
  have hb : {k : ℕ | BinaryFactorization M k} = {k : ℕ | RectPartition M k} := by
    ext k
    exact binary_factorization_iff_rectPartition hM k
  have hbo : {k : ℕ | BooleanFactorization M k} = {k : ℕ | RectCover M k} := by
    ext k
    exact boolean_factorization_iff_rectCover M k
  rw [←hb] at hp
  rw [←hbo] at hc
  exact ⟨M,hM,hr,hp,hc,hi,he⟩

end ParnasRank
