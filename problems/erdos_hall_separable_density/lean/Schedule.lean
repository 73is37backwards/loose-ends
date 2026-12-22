module

public import Mathlib.Tactic

@[expose] public section
namespace ErdosHall
open Finset
noncomputable section

/-- Finite disjoint prime blocks with the prescribed power-scale endpoints. -/
def blockY (Y C j : ℕ) : ℕ := Y^((20*C)^j)

theorem blockY_zero (Y C : ℕ) : blockY Y C 0=Y := by simp [blockY]

theorem blockY_succ (Y C j : ℕ) : blockY Y C (j+1)=(blockY Y C j)^(20*C) := by
  simp [blockY,pow_succ,pow_mul]

theorem blockY_mono {Y C : ℕ} (hY:1≤Y) (hC:0<C) :
    Monotone (blockY Y C) := by
  intro i j hij
  unfold blockY
  exact pow_le_pow_right₀ hY (pow_le_pow_right₀ (by omega:1≤20*C) hij)

theorem blockY_ge {Y C : ℕ} (hY:1≤Y) (hC:0<C) (j : ℕ) : Y≤blockY Y C j := by
  calc
    Y = blockY Y C 0 := (blockY_zero Y C).symm
    _ ≤ _ := blockY_mono hY hC (Nat.zero_le j)

theorem choose_blocks (ε γ : ℝ) (hε:0<ε) (hγ:0<γ) :
    ∃ k:ℕ,0<k ∧ 4<ε*((k:ℝ)*γ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/(ε*γ))
  have hkpos : 0<(k:ℝ) := (div_pos (by norm_num) (mul_pos hε hγ)).trans hk
  refine ⟨k,by exact_mod_cast hkpos,?_⟩
  have H := (div_lt_iff₀ (mul_pos hε hγ)).1 hk
  nlinarith

#print axioms blockY_mono
#print axioms choose_blocks
end
end ErdosHall

