module

public import problems.pure_sparse_gapsets_growth.lean.SingletonGrid
public import problems.pure_sparse_gapsets_growth.lean.DominantFiniteSeries

@[expose] public section

open Finset PowerSeries
open scoped PowerSeries
namespace GapsetGrowth

abbrev GridFibre (v d : ℕ) := {p : Param // p.Positive v d ∧ p.C.card=1}

/-- Coefficients count the fibre of a parameter weight, with no unspecified
multiplicities. -/
theorem coeff_grid_fibre (v d n:ℕ) [Fintype (GridFibre v d)] :
    coeff n (∑ p : GridFibre v d,(X:ℝ⟦X⟧)^p.val.weight) =
      (Fintype.card {p : GridFibre v d // p.val.weight=n}:ℝ) := by
  classical
  rw [coeff_sum_monomials]
  norm_cast
  exact (Fintype.card_subtype _).symm

/-- The coefficient of the entire bounded grid is the literal number of
singleton parameters. The dependent finite type uses the exact fibre equivalence. -/
theorem singleton_grid_coeff (n : ℕ)
    [inst : ∀ (v:Fin (2*(n+1))) (d:Fin (n+1)), Fintype (GridFibre (v.val+1) d.val)] :
    coeff n (∑ v : Fin (2*(n+1)),∑ d:Fin (n+1),
        ∑ p : GridFibre (v.val+1) d.val,(X:ℝ⟦X⟧)^p.val.weight) =
      ((singletonParams n).card:ℝ) := by
  classical
  have hInner (v:Fin (2*(n+1))) :
      coeff n (∑ d:Fin (n+1),∑ p:GridFibre (v.val+1) d.val,(X:ℝ⟦X⟧)^p.val.weight) =
          ∑ d:Fin (n+1),(Fintype.card {p : GridFibre (v.val+1) d.val // p.val.weight=n}:ℝ) := by
    rw [map_sum]
    apply sum_congr rfl
    intro d _
    exact coeff_grid_fibre _ _ _
  rw [map_sum]
  simp_rw [hInner]
  norm_cast
  have hh := Fintype.card_congr (singletonGridEquiv n)
  rw [Fintype.card_coe] at hh
  simpa only [SingletonGrid,Fintype.card_sigma] using hh

#print axioms singleton_grid_coeff
end GapsetGrowth
