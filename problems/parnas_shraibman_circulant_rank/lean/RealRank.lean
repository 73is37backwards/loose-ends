module

public import problems.parnas_shraibman_circulant_rank.lean.IsolationRank
public import Mathlib.Basic.Real.Basic

set_option warningAsError true
@[expose] public section

namespace ParnasRank

/-- The natural zero-one matrix is exactly the same matrix after viewing its entries as real. -/
theorem cast_blockMat {h : ℕ} (S : Fin h → Fin h → Bool) :
    (blockMat (F:=ℕ) S).map (fun x : ℕ => (x:ℝ)) = blockMat (F:=ℝ) S := by
  ext x y
  simp [blockMat]

theorem real_rank_flip {h : ℕ} (hh : 4≤h) :
    ((blockMat (F:=ℕ) (flipSign (h:=h))).map (fun x : ℕ => (x:ℝ))).rank = h+1 := by
  rw [cast_blockMat]
  exact rank_blockMat (by omega) (flipSign_good hh)

/-- The constructed matrix has the exact four ranks required by the original question. -/
theorem flip_exact_ranks {h : ℕ} (hh : 4≤h) :
    ((blockMat (F:=ℕ) (flipSign (h:=h))).map (fun x : ℕ => (x:ℝ))).rank = h+1 ∧
    IsLeast {k : ℕ | RectCover (blockMat (F:=ℕ) (flipSign (h:=h))) k} (2*h) ∧
    IsLeast {k : ℕ | RectPartition (blockMat (F:=ℕ) (flipSign (h:=h))) k} (2*h) ∧
    IsGreatest {k : ℕ | HasIsolation (blockMat (F:=ℕ) (flipSign (h:=h))) k} (2*h) :=
  ⟨real_rank_flip hh,blockMat_other_ranks (flipSign_good hh)⟩

end ParnasRank
