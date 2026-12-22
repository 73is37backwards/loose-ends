module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
open scoped ENNReal NNReal
namespace Occupancy
theorem prime_activation_divergence (e:ℕ≃Nat.Primes) :
    (∑' i, ENNReal.ofReal (2/((e i).val:ℝ)))=∞ := by
  let g : Nat.Primes→ℝ≥0 := fun p=>Real.toNNReal (1/(p:ℝ))
  have hg : ¬Summable (fun p:Nat.Primes=>(g p:ℝ)) := by
    have he : (fun p:Nat.Primes=>(g p:ℝ)) = fun p:Nat.Primes=>1/(p:ℝ) := by
      funext p
      simp [g]
    rw [he]
    exact Nat.Primes.not_summable_one_div
  have H := ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hg
  have H' : (∑' i:ℕ, ((g (e i)):ℝ≥0∞))=∞ := (e.tsum_eq (fun p=>((g p):ℝ≥0∞))).trans H
  apply top_unique
  rw [←H']
  apply tsum_le_tsum
  intro i
  change ENNReal.ofReal (1/((e i).val:ℝ))≤_
  apply ENNReal.ofReal_le_ofReal
  have hp : (0:ℝ)<(e i).val := by exact_mod_cast (e i).property.pos
  exact (div_le_div_iff_of_pos_right hp).2 (by norm_num)
#print axioms prime_activation_divergence
end Occupancy

