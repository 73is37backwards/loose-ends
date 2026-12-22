module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Arithmetic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

open Filter Set
open scoped Topology
namespace Occupancy
noncomputable section

/-- Strict loss after a fixed overlapping core survives the limit of arbitrary
coprime finite tail extensions. -/
theorem limiting_insertion_strict (m p : ℕ) (r : ℕ → ℕ)
    (hm:0<m) (hr:∀ j,0<r j) (hp:p.Prime)
    (hc:∀ j,m.Coprime (r j)) (hpc:∀ j,(m*r j).Coprime p)
    (u δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (hover:Ico u (u+δ) ⊆ cover 1 (divisorCenters m) ∩
        shift (cover 1 (divisorCenters m)) (Real.logb 2 p))
    (z w:ℝ) (hz:0<z)
    (hlim:Tendsto (fun j=>occupancy (m*r j)) atTop (𝓝 z))
    (hlim':Tendsto (fun j=>occupancy (m*r j*p)) atTop (𝓝 w)) :
    w<z := by
  let c:ℝ:=δ/(2*(m.divisors.card:ℝ))
  have hcM : (0:ℝ) < m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd m,hm.ne'⟩⟩
  have hc0 : 0<c := by dsimp [c]; positivity
  have hLoss : ∀ j,occupancy (m*r j*p) ≤ occupancy (m*r j)-c*occupancy (m*r j) := by
    intro j
    have H := occupancy_insertion_loss m (r j) p hm (hr j) hp (hc j) (hpc j) u δ hδ.le hδ1 hover
    have H' := occupancy_mul_le (r j) m (hr j) hm ((hc j).symm)
    rw [mul_comm (r j) m] at H'
    have h := mul_le_mul_of_nonneg_left H' hc0.le
    dsimp [c] at h ⊢
    simp only [div_mul_eq_mul_div] at h ⊢
    linarith
  have H := le_of_tendsto_of_tendsto hlim' (hlim.sub (tendsto_const_nhds.mul hlim))
    (Eventually.of_forall hLoss)
  nlinarith [mul_pos hc0 hz]

#print axioms limiting_insertion_strict
end
end Occupancy
