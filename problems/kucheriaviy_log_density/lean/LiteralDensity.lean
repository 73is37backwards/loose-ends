module
public import problems.kucheriaviy_log_density.lean.CriticalLimit

@[expose] public section

namespace Kucheriaviy
open Finset Filter
open scoped Topology

/-- The set of values in the literal finite maximum of Kucheriaviy §1.4.
In particular {1} and the empty set are both admissible. -/
def densityValues (z : ℝ) (N : ℕ) : Set ℝ :=
  {r | ∃ A : Finset ℕ, A⊆Icc 1 N ∧ Primitive A ∧ r=density z A N}

/-- The maximum weighted primitive density, expressed as a supremum of its
exact finite admissible family. -/
noncomputable def Dz (z : ℝ) (N : ℕ) : ℝ := sSup (densityValues z N)

theorem densityValues_finite (z : ℝ) (N : ℕ) : (densityValues z N).Finite := by
  classical
  let S := ((Icc 1 N).powerset.filter Primitive).image (fun A => density z A N)
  have he : densityValues z N = (↑S : Set ℝ) := by
    ext r
    simp only [densityValues,Set.mem_ofPred_eq,S,Finset.mem_coe,mem_image,mem_filter,mem_powerset]
    constructor
    · rintro ⟨A,ha,hp,rfl⟩; exact ⟨A,⟨ha,hp⟩,rfl⟩
    · rintro ⟨A,⟨ha,hp⟩,rfl⟩; exact ⟨A,ha,hp,rfl⟩
  rw [he]
  exact S.finite_toSet

theorem densityValues_nonempty (z : ℝ) (N : ℕ) : (densityValues z N).Nonempty := by
  refine ⟨density z ∅ N,∅,empty_subset _,?_,rfl⟩
  simp [Primitive]

theorem densityValues_greatest (z : ℝ) (hz : 2≤z) (N : ℕ) :
    IsGreatest (densityValues z N) (density z (topInterval N) N) := by
  refine ⟨⟨topInterval N,topInterval_sub N,topInterval_primitive N,rfl⟩,?_⟩
  rintro r ⟨A,hA,hP,rfl⟩
  exact (density_maximum_topInterval z hz N).2.2 A hA hP

/-- For every z≥2 and positive N (indeed also the degenerate N=0), the literal
maximal density is attained by all integers in (N/2,N]. -/
theorem Dz_eq_top (z : ℝ) (hz : 2≤z) (N : ℕ) : Dz z N = density z (topInterval N) N :=
  (densityValues_greatest z hz N).csSup_eq

/-- Answer to Kucheriaviy's open question: the critical maximal density is
asymptotic to 3 log(2)/log(N). The only analytic premise is the positive
cubic total-weight asymptotic from the original Lemma 6.2. -/
theorem critical_Dz_limit {c : ℝ} (hc : 0<c)
    (hS : Tendsto (fun N : ℕ => totalWeight 2 N/(Real.log (N:ℝ))^3) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => Real.log (N:ℝ)*Dz 2 N) atTop (𝓝 (3*Real.log 2)) := by
  simpa only [Dz_eq_top 2 (by norm_num)] using critical_density_natural_log hc hS

end Kucheriaviy
