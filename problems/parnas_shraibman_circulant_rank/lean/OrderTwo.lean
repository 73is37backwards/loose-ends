module

public import problems.parnas_shraibman_circulant_rank.lean.EvenOrders

set_option warningAsError true
@[expose] public section

namespace ParnasRank

/-- The order-two boundary case: the triangular zero-one matrix. -/
def twoWitness : Matrix (Fin 2) (Fin 2) ℕ := fun i j => if i ≤ j then 1 else 0

theorem twoWitness_fooling : FoolingDiag twoWitness := by
  constructor
  · intro i; simp [twoWitness]
  · intro i j hne
    rintro ⟨hi,hj⟩
    have he : i ≤ j := by simpa [twoWitness] using hi
    have he' : j ≤ i := by simpa [twoWitness] using hj
    exact hne (le_antisymm he he')

theorem circle_two_eq_one : circleMat 1 = (1 : Matrix (Fin 2) (Fin 2) ℕ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem twoWitness_not_equiv (er ec : Fin 2 ≃ Fin 2) :
    twoWitness ≠ (fun i j => circleMat 1 (er i) (ec j)) ∧
    twoWitness ≠ (fun i j => (circleMat 1).transpose (er i) (ec j)) := by
  have h (he : twoWitness = (fun i j => (1 : Matrix (Fin 2) (Fin 2) ℕ) (er i) (ec j))) : False := by
    have h0 := congrFun (congrFun he 0) 0
    have h1 := congrFun (congrFun he 0) 1
    have e0 : er 0 = ec 0 := by
      simpa [twoWitness, Matrix.one_apply] using h0.symm
    have e1 : er 0 = ec 1 := by
      simpa [twoWitness, Matrix.one_apply] using h1.symm
    exact (by decide : (0 : Fin 2) ≠ 1) (ec.injective (e0.symm.trans e1))
  rw [circle_two_eq_one, Matrix.transpose_one]
  exact ⟨h,h⟩

/-- Order two also fails uniqueness. -/
theorem counterexample_order_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (M.map (fun x : ℕ => (x : ℝ))).rank = 2 ∧
      IsLeast {k : ℕ | RectCover M k} 2 ∧
      IsLeast {k : ℕ | RectPartition M k} 2 ∧
      IsGreatest {k : ℕ | HasIsolation M k} 2 ∧
      (∀ er ec : Fin 2 ≃ Fin 2,
        M ≠ (fun i j => circleMat 1 (er i) (ec j)) ∧
        M ≠ (fun i j => (circleMat 1).transpose (er i) (ec j))) := by
  have hr := rectangle_ranks_exact twoWitness_fooling
  have hi := isolation_exact twoWitness_fooling
  rw [Fintype.card_fin] at hr hi
  refine ⟨twoWitness, ?_, ?_, hr.1, hr.2, hi, twoWitness_not_equiv⟩
  · intro i j
    by_cases h : i ≤ j <;> simp [twoWitness, h]
  · have H : (twoWitness.map (fun x : ℕ => (x : ℝ))).det ≠ 0 := by
      norm_num [Matrix.det_fin_two, Matrix.map_apply, twoWitness]
    simpa using Matrix.rank_of_det_ne_zero H

end ParnasRank
