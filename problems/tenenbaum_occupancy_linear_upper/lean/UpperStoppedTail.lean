module
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperStop
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section
variable {Ω:Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
/-- Markov and the split into hit and no-hit paths. -/
theorem stopped_tail_bound (B:ℝ) (Y E:Ω→ℕ→ℝ) (N:ℕ)
    (x H M:ℝ) (hx:0<x)
    (hHit:eventProb (univ.filter (fun ω=>¬alive B Y ω N))≤H)
    (hMoment:expect (fun ω=>(E ω (stopIndex B Y ω N))^2)≤M) :
    eventProb (univ.filter (fun ω=>x≤E ω N))≤H+M/x^2 := by
  let hit:=univ.filter (fun ω=>¬alive B Y ω N)
  let stop:=univ.filter (fun ω=>x≤E ω (stopIndex B Y ω N))
  have hs:univ.filter (fun ω=>x≤E ω N)⊆hit∪stop:=by
    intro ω hω
    by_cases h:alive B Y ω N
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _,by rw [stopIndex_no_hit h];exact (mem_filter.mp hω).2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have HM : x^2*eventProb stop≤expect (fun ω=>(E ω (stopIndex B Y ω N))^2) := by
    apply expect_markov stop _ _ (fun ω=>sq_nonneg _) (sq_nonneg _)
    intro ω hw
    have H:= (mem_filter.mp hw).2
    exact (sq_le_sq₀ hx.le (hx.le.trans H)).mpr H
  have Hstop : eventProb stop≤M/x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
    (by simpa only [mul_comm] using HM.trans hMoment)
  exact (eventProb_mono hs).trans ((eventProb_union_le hit stop).trans (add_le_add hHit Hstop))

#print axioms stopped_tail_bound

end
end Occupancy

