module

public import problems.zarankiewicz_rl_14x4.lean.arrow_cost
public import problems.zarankiewicz_rl_14x4.lean.reduction

/-!
# Rank accounting and the sum-zero arrow

The dimension starts at 4m. Charge at most three dimensions per
activated pair. In a packed four-column board on fewer than sixteen rows,
at least two dimensions remain; one may therefore ask for zero total sum.
This argument uses the activation order, not a simultaneous rank assumption
on a final matching.
-/

@[expose] public section

namespace ZarankiewiczRL


noncomputable section

open Finset Module
variable {m : ℕ} {d : Board m} {U : Used m}

theorem arrow_start (d : Board m) : arrowDim d ∅ = 4*m := by
  have top : arrows d ∅ = ⊤ := by
    apply top_unique
    intro F _
    rw [mem_arrows]
    intro x y _ h _
    exact (notMem_empty _ h).elim
  rw [arrowDim,top,finrank_top,finrank_pi]
  simp [Cell,Nat.mul_comm]

theorem History.arrow_budget (w : History d U) (s : Simple d) :
    8*m ≤ 2*arrowDim d U + 3*U.card := by
  induction w with
  | start => rw [arrow_start,card_empty]; omega
  | @step U x y b _ a ih =>
    have cost := a.arrow_cost s
    rw [a.card]
    cases b <;> simp at cost ⊢ <;> omega

theorem Packed.arrow_bound (h : Packed d) (hg : Grounded d) :
    18 ≤ m + 2*arrowDim d (ends d) := by
  have dim := ((activation_iff h.simple h.full).mp hg).1.arrow_budget h.simple
  have count : (ends d).card + 6 = 3*m := h.cells
  omega

theorem compatible_final (h : Packed d) (hg : Grounded d) (F : Arrow m)
    (f : F ∈ arrows d (ends d)) :
    Collinear F ∧ (∀ ⦃x y⦄, Pair d x y → Agree F x y) := by
  have c := mem_arrows.mp f
  refine ⟨c.collinear (((activation_iff h.simple h.full).mp hg).2),?_⟩
  intro x y p
  exact c p (mem_filter.mpr ⟨mem_univ _,p.1⟩) (mem_filter.mpr ⟨mem_univ _,p.symm.1⟩)

theorem exists_arrow_small (h : Packed d) (hg : Grounded d) (small : m < 18) :
    ∃ F : Arrow m, F ≠ 0 ∧ Collinear F ∧
      (∀ ⦃x y⦄, Pair d x y → Agree F x y) := by
  by_contra hn
  have zero : arrows d (ends d) = ⊥ := by
    apply eq_bot_iff.mpr
    intro F f
    rw [Submodule.mem_bot]
    by_contra nz
    exact hn ⟨F,nz,compatible_final h hg F f⟩
  have t := h.arrow_bound hg
  rw [arrowDim,zero,finrank_bot] at t
  omega

theorem exists_arrow_sum_small (h : Packed d) (hg : Grounded d) (small : m < 16) :
    ∃ F : Arrow m, F ≠ 0 ∧ Collinear F ∧
      (∀ ⦃x y⦄, Pair d x y → Agree F x y) ∧ (∑ x : Cell m, F x) = 0 := by
  let L : arrows d (ends d) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ x, f.val x
      map_add' := by
        intro u v
        simp only [Submodule.coe_add,Pi.add_apply,Finset.sum_add_distrib]
      map_smul' := by
        intro t u
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply,smul_sum] }
  by_contra hn
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro F zero
    apply Subtype.ext
    change F.val = 0
    by_contra nz
    have r := compatible_final h hg F.val F.property
    exact hn ⟨F.val,nz,r.1,r.2,zero⟩
  have dim : arrowDim d (ends d) ≤ finrank ℚ ℚ :=
    LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at dim
  have := h.arrow_bound hg
  omega

theorem exists_arrow_sum {d : Board 14} (h : Packed d) (hg : Grounded d) :
    ∃ F : Arrow 14, F ≠ 0 ∧ Collinear F ∧
      (∀ ⦃x y⦄, Pair d x y → Agree F x y) ∧ (∑ x : Cell 14, F x) = 0 :=
  exists_arrow_sum_small h hg (by decide +kernel)

theorem exists_arrow {d : Board 14} (h : Packed d) (hg : Grounded d) :
    ∃ F : Arrow 14, F ≠ 0 ∧ Collinear F ∧ (∀ ⦃x y⦄, Pair d x y → Agree F x y) :=
  exists_arrow_small h hg (by decide +kernel)

#print axioms History.arrow_budget
#print axioms Packed.arrow_bound
#print axioms exists_arrow_sum_small
#print axioms exists_arrow_sum

end

end ZarankiewiczRL
