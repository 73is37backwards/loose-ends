module

public import problems.parnas_shraibman_circulant_rank.lean.RealRank
public import problems.parnas_shraibman_circulant_rank.lean.NearRows

set_option warningAsError true
@[expose] public section

namespace ParnasRank

/-- The example in the ordinary indexing of a square matrix of order `2*h`. -/
def witness (h : ℕ) : Matrix (Fin (2*h)) (Fin (2*h)) ℕ :=
  (blockMat (F:=ℕ) (flipSign (h:=h))).reindex (pairIndex h) (pairIndex h)

theorem witness_zero_one (h : ℕ) (i j : Fin (2*h)) :
    witness h i j = 0 ∨ witness h i j = 1 := by
  simp only [witness, Matrix.reindex_apply, Matrix.submatrix_apply, blockMat]
  split_ifs <;> simp

theorem witness_real_rank {h : ℕ} (hh : 4 ≤ h) :
    ((witness h).map (fun x : ℕ => (x : ℝ))).rank = h+1 := by
  change (((blockMat (F:=ℕ) (flipSign (h:=h))).map (fun x : ℕ => (x : ℝ))).reindex
    (pairIndex h) (pairIndex h)).rank = h+1
  rw [Matrix.rank_reindex]
  exact real_rank_flip hh

theorem witness_fooling {h : ℕ} (hh : 4 ≤ h) : FoolingDiag (witness h) := by
  have hf := blockMat_fooling (flipSign_good hh)
  constructor
  · intro i
    exact hf.1 ((pairIndex h).symm i)
  · intro i j hne
    exact hf.2 ((pairIndex h).symm i) ((pairIndex h).symm j)
      (fun he => hne ((pairIndex h).symm.injective he))

theorem witness_not_circulant {h : ℕ} (hh : 4 ≤ h)
    (er ec : Fin (2*h) ≃ Fin (2*h)) :
    witness h ≠ (fun i j => circleMat h (er i) (ec j)) ∧
    witness h ≠ (fun i j => (circleMat h).transpose (er i) (ec j)) := by
  have H := flip_not_circulant hh ((pairIndex h).trans er) ((pairIndex h).trans ec)
  constructor
  · intro he
    apply H.1
    ext i j
    have he' := congrFun (congrFun he (pairIndex h i)) (pairIndex h j)
    simpa [witness] using he'
  · intro he
    apply H.2
    ext i j
    have he' := congrFun (congrFun he (pairIndex h i)) (pairIndex h j)
    simpa [witness] using he'

/-- Every even order at least eight admits a zero-one counterexample to the
uniqueness question of Parnas and Shraibman. Real rank, Boolean rank (rectangle
cover), binary rank (rectangle partition) and isolation number are exact. -/
theorem counterexample_all_even {h : ℕ} (hh : 4 ≤ h) :
    ∃ M : Matrix (Fin (2*h)) (Fin (2*h)) ℕ,
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (M.map (fun x : ℕ => (x : ℝ))).rank = h+1 ∧
      IsLeast {k : ℕ | RectCover M k} (2*h) ∧
      IsLeast {k : ℕ | RectPartition M k} (2*h) ∧
      IsGreatest {k : ℕ | HasIsolation M k} (2*h) ∧
      (∀ er ec : Fin (2*h) ≃ Fin (2*h),
        M ≠ (fun i j => circleMat h (er i) (ec j)) ∧
        M ≠ (fun i j => (circleMat h).transpose (er i) (ec j))) := by
  have hr := rectangle_ranks_exact (witness_fooling hh)
  have hi := isolation_exact (witness_fooling hh)
  rw [Fintype.card_fin] at hr hi
  exact ⟨witness h, witness_zero_one h, witness_real_rank hh, hr.1, hr.2, hi,
    witness_not_circulant hh⟩

end ParnasRank
