module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators

noncomputable def H (A:Set ℕ) (n:ℕ) : ℝ := by
  classical
  exact ∑ a∈(Icc 1 n).filter (·∈A), (1:ℝ)/a

noncomputable def d (A:Set ℕ) (n:ℕ) : ℕ := by
  classical
  exact (n.divisors.filter (·∈A)).card

noncomputable def D (A:Set ℕ) (n:ℕ) : ℕ := (Icc 1 n).sup (d A)
noncomputable def ell (n:ℕ) : ℝ := log (log (n:ℝ))
noncomputable def score (A:Set ℕ) (n:ℕ) : ℝ := log (D A n:ℝ)/(log (H A n))^2

/-- The nonzero root determining the sharp constant. -/
def IsRoot (a:ℝ) : Prop := 1<a ∧ a<2 ∧ (2-a)*exp a=2

noncomputable def sharpConstant (a:ℝ) : ℝ := a^2*exp 2/(16*(exp a-1))

/-- The sharp constant as an infimum of limsup scores, expressed in
strict frequent/eventual form rather than an extended-real convention. -/
def Sharp (c:ℝ) : Prop :=
  (∀ A:Set ℕ,Tendsto (H A) atTop atTop → ∀ b<c,∃ᶠ n in atTop,b<score A n) ∧
  (∀ b>c,∃ A:Set ℕ,Tendsto (H A) atTop atTop ∧ ∀ᶠ n in atTop,score A n<b)

noncomputable def primeHarmonic (n:ℕ) : ℝ := ∑ p∈n.primesLE, (1:ℝ)/p
noncomputable def primeLogHarmonic (n:ℕ) : ℝ := ∑ p∈n.primesLE, log (p:ℝ)/p

/-- Classical published Mertens estimates, explicit inputs for the analytic
partial-summation steps. They contain no assertion about generalized divisors. -/
def PublishedMertens : Prop :=
  (∃ C:ℝ,0≤C ∧ ∀ n:ℕ,2≤n→|primeHarmonic n-ell n|≤C) ∧
  (∃ C:ℝ,0<C ∧ ∀ n:ℕ,2≤n→primeLogHarmonic n≤C*log (n:ℝ))

theorem H_nonneg (A:Set ℕ) (n:ℕ) : 0≤H A n := by
  unfold H
  exact sum_nonneg (fun _ _=>by positivity)

theorem H_mono (A:Set ℕ) : Monotone (H A) := by
  classical
  intro m n h
  unfold H
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right h)) (fun _ _ _=>by positivity)

theorem d_le_D {A:Set ℕ} {n N:ℕ} (hn:1≤n) (hN:n≤N) : d A n≤D A N :=
  le_sup (f:=d A) (mem_Icc.mpr ⟨hn,hN⟩)

theorem D_mono (A:Set ℕ) : Monotone (D A) := by
  intro m n h
  unfold D
  exact sup_mono (Icc_subset_Icc_right h)

end ErdosSarkozySharp
