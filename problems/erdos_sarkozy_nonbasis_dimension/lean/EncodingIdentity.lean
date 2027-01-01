module
public import problems.erdos_sarkozy_nonbasis_dimension.lean.Definitions
public import Mathlib.Data.Nat.Nth

@[expose] public section
open scoped Classical
namespace NonbasisDimension

theorem encode_eq_tsum (A : Set ℕ) :
    encode A = ∑' n : ℕ, if n∈A then ((2:ℝ)^(n+1))⁻¹ else 0 := by
  unfold encode Real.ofDigits
  congr 1
  funext n
  by_cases hn : n∈A <;> simp [Real.ofDigitsTerm,hn]

/-- Every infinite subset has the increasing enumeration used in the original article. -/
theorem encode_eq_increasing_sequence {A : Set ℕ} (hA : A.Infinite) :
    ∃ a : ℕ→ℕ, StrictMono a ∧ Set.range a = A ∧
      encode A = ∑' i : ℕ, ((2:ℝ)^(a i+1))⁻¹ := by
  classical
  let a := Nat.nth fun n=>n∈A
  have ha : StrictMono a := Nat.nth_strictMono hA
  have hr : Set.range a=A := Nat.range_nth_of_infinite hA
  let f : ℕ→A := fun i=>⟨a i,by rw [←hr]; exact ⟨i,rfl⟩⟩
  have hi : Function.Injective f := fun i j h => ha.injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := (show (x:ℕ)∈Set.range a by rw [hr]; exact x.property)
    exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨a,ha,hr,?_⟩
  rw [encode_eq_tsum]
  change (∑' n : ℕ, A.indicator (fun j => ((2:ℝ)^(j+1))⁻¹) n) = _
  rw [← tsum_subtype A (fun n : ℕ => ((2:ℝ)^(n+1))⁻¹)]
  exact (e.tsum_eq (fun x : A => ((2:ℝ)^((x:ℕ)+1))⁻¹)).symm

end NonbasisDimension
