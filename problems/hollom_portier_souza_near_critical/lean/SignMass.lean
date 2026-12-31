module
public import problems.hollom_portier_souza_near_critical.lean.Binomial
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section

namespace RLOUpper
open Finset
open scoped BigOperators Classical
noncomputable section

/-- The number of positive signs in one indexed block. -/
def trueCount {N : ℕ} (s : Fin N → Bool) : ℕ :=
  (univ.filter fun i => s i = true).card

theorem trueCount_le {N : ℕ} (s : Fin N → Bool) : trueCount s ≤ N := by
  unfold trueCount
  exact (card_filter_le _ _).trans (by simp)

def signSupportEquiv (N : ℕ) : (Fin N → Bool) ≃ Finset (Fin N) where
  toFun s := univ.filter fun i => s i = true
  invFun A i := decide (i ∈ A)
  left_inv s := by
    funext i
    cases h : s i <;> simp [h]
  right_inv A := by
    ext i
    simp

/-- Literally count Boolean sign assignments by the support of their true bits. -/
theorem trueCount_card (N j : ℕ) :
    Fintype.card {s : Fin N → Bool // trueCount s = j} = N.choose j := by
  let e := signSupportEquiv N
  let F : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard j
  let e' : {s : Fin N → Bool // trueCount s = j} ≃ F :=
    { toFun := fun s => ⟨e s, by exact mem_powersetCard.mpr ⟨subset_univ _, s.property⟩⟩
      invFun := fun A => ⟨e.symm A, by
        change (e (e.symm (A : Finset (Fin N)))).card = j
        rw [e.apply_symm_apply]
        exact (mem_powersetCard.mp A.property).2⟩
      left_inv := fun s => Subtype.ext (e.symm_apply_apply s)
      right_inv := fun A => Subtype.ext (e.apply_symm_apply A) }
  rw [Fintype.card_congr e', Fintype.card_coe]
  simp [F, card_powersetCard]

theorem trueCount_filter_card (N j : ℕ) :
    ((univ : Finset (Fin N → Bool)).filter (fun s => trueCount s = j)).card = N.choose j := by
  rw [← Fintype.card_subtype]
  exact trueCount_card N j

def signInt (b : Bool) : ℤ := if b then 1 else -1
def signReal (b : Bool) : ℝ := if b then 1 else -1

theorem signInt_sum {N : ℕ} (s : Fin N → Bool) :
    ∑ i, signInt (s i) = 2*(trueCount s : ℤ) - (N : ℤ) := by
  have h (i : Fin N) : signInt (s i) = 2*(if s i = true then (1:ℤ) else 0)-1 := by
    cases s i <;> simp [signInt]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one]
  simp only [trueCount, Finset.sum_boole]

theorem signReal_sum {N : ℕ} (s : Fin N → Bool) :
    ∑ i, signReal (s i) = 2*(trueCount s : ℝ) - (N : ℝ) := by
  have h (b : Bool) : (signInt b : ℝ) = signReal b := by cases b <;> norm_num [signInt, signReal]
  have H := congrArg (fun z : ℤ => (z:ℝ)) (signInt_sum s)
  push_cast at H
  simpa only [h] using H

/-- Independent indexed Boolean sign blocks. -/
abbrev BlockSigns (A B C : ℕ) := (Fin A → Bool) × (Fin B → Bool) × (Fin C → Bool)

def blockCount {A B C : ℕ} (s : BlockSigns A B C) : ℕ × ℕ × ℕ :=
  (trueCount s.2.2, trueCount s.1, trueCount s.2.1)

theorem blockFrequency_card (A B C i j l : ℕ) :
    ((univ : Finset (BlockSigns A B C)).filter (fun s => blockCount s = (l,i,j))).card =
      A.choose i * (B.choose j * C.choose l) := by
  have he : (univ : Finset (BlockSigns A B C)).filter (fun s => blockCount s = (l,i,j)) =
      (univ.filter (fun s : Fin A → Bool => trueCount s = i)).product
        ((univ.filter (fun s : Fin B → Bool => trueCount s = j)).product
          (univ.filter (fun s : Fin C → Bool => trueCount s = l))) := by
    ext s
    simp [blockCount, and_assoc, and_comm]
  simp only [he, product_eq_sprod, card_product, trueCount_filter_card]

/-- Exact frequency law for three independent blocks, without an analytic counting hypothesis. -/
theorem blockFrequency_mass (A B C : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    (((univ : Finset (BlockSigns A B C)).filter (fun s =>
      P (trueCount s.1) (trueCount s.2.1) (trueCount s.2.2))).card : ℝ) / (2:ℝ)^(A+B+C) =
      ∑ l ∈ range (C+1), ∑ i ∈ range (A+1), ∑ j ∈ range (B+1),
        if P i j l then binomMass A i * binomMass B j * binomMass C l else 0 := by
  let T := ((range (C+1)).product ((range (A+1)).product (range (B+1)))).filter
    (fun x : ℕ × ℕ × ℕ => P x.2.1 x.2.2 x.1)
  have he : ((univ : Finset (BlockSigns A B C)).filter (fun s =>
      P (trueCount s.1) (trueCount s.2.1) (trueCount s.2.2))) =
      univ.filter (fun s => blockCount s ∈ T) := by
    ext s
    have h1 := trueCount_le s.1
    have h2 := trueCount_le s.2.1
    have h3 := trueCount_le s.2.2
    simp [T, blockCount, h1, h2, h3]
  rw [he, ← Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (BlockSigns A B C)) T blockCount]
  have hc : ∀ x : ℕ × ℕ × ℕ,
      ((univ : Finset (BlockSigns A B C)).filter (fun s => blockCount s = x)).card =
        A.choose x.2.1 * (B.choose x.2.2 * C.choose x.1) := by
    rintro ⟨l,i,j⟩
    exact blockFrequency_card A B C i j l
  simp_rw [hc, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_div]
  simp only [T, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : P i j l
  · simp [h, binomMass, pow_add]; ring
  · simp [h]

/-- Canonical splitting of a single indexed sign array into its three blocks. -/
def splitBlockSigns (A B C : ℕ) : (Fin (A+B+C) → Bool) ≃ BlockSigns A B C where
  toFun s := (fun i => s (Fin.castAdd C (Fin.castAdd B i)),
    fun j => s (Fin.castAdd C (Fin.natAdd A j)), fun l => s (Fin.natAdd (A+B) l))
  invFun s := Fin.append (Fin.append s.1 s.2.1) s.2.2
  left_inv s := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp
    · simp
  right_inv s := by
    apply Prod.ext
    · funext i; simp
    · apply Prod.ext
      · funext j; simp
      · funext l; simp

/-- A scalar coordinate of the signed sum of three constant-vector blocks. -/
def blockCoordinate (A B C : ℕ) (a b c : ℝ) : Fin (A+B+C) → ℝ :=
  Fin.append (Fin.append (fun _ : Fin A => a) (fun _ : Fin B => b)) (fun _ : Fin C => c)

theorem blockCoordinate_eq (A B C : ℕ) (a b c : ℝ) (s : Fin (A+B+C) → Bool) :
    (∑ i, signReal (s i) * blockCoordinate A B C a b c i) =
      (2*(trueCount ((splitBlockSigns A B C s).1) : ℝ)-A)*a +
      (2*(trueCount ((splitBlockSigns A B C s).2.1) : ℝ)-B)*b +
      (2*(trueCount ((splitBlockSigns A B C s).2.2) : ℝ)-C)*c := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [blockCoordinate, Fin.append_left, Fin.append_right, ← Finset.sum_mul, signReal_sum]
  rfl

/-- Thus the same mass law holds for the original, unsplit array. -/
theorem flatBlockFrequency_mass (A B C : ℕ) (P : ℕ → ℕ → ℕ → Prop) :
    (((univ : Finset (Fin (A+B+C) → Bool)).filter (fun s =>
      P (trueCount ((splitBlockSigns A B C s).1))
        (trueCount ((splitBlockSigns A B C s).2.1))
        (trueCount ((splitBlockSigns A B C s).2.2)))).card : ℝ) / (2:ℝ)^(A+B+C) =
      ∑ l ∈ range (C+1), ∑ i ∈ range (A+1), ∑ j ∈ range (B+1),
        if P i j l then binomMass A i * binomMass B j * binomMass C l else 0 := by
  let e := splitBlockSigns A B C
  let Q : BlockSigns A B C → Prop := fun s => P (trueCount s.1) (trueCount s.2.1) (trueCount s.2.2)
  have h : ((univ : Finset (Fin (A+B+C)→Bool)).filter (fun s => Q (e s))).card =
      ((univ : Finset (BlockSigns A B C)).filter Q).card := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs; simpa using hs
    · intro s _ t _ h; exact e.injective h
    · intro t ht; refine ⟨e.symm t, ?_, by simp⟩; simpa using ht
  change (((univ : Finset (Fin (A+B+C)→Bool)).filter (fun s => Q (e s))).card : ℝ) / _ = _
  rw [h]
  exact blockFrequency_mass A B C P

end
#print axioms trueCount_card
#print axioms signInt_sum
#print axioms blockFrequency_mass
#print axioms blockCoordinate_eq
#print axioms flatBlockFrequency_mass
end RLOUpper
