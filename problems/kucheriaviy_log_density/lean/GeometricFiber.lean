module
public import problems.kucheriaviy_log_density.lean.GeometricArithmetic

@[expose] public section
namespace Kucheriaviy
open Finset
noncomputable section

def selectedFiber {d : ℕ} (p : Fin d → ℕ) (A : Finset ℕ) (b : ℕ) : Finset ℕ :=
  A.filter (fun a => selectedCore p a = b)

def fiberExponents {d : ℕ} (p : Fin d → ℕ) (A : Finset ℕ) (b : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (selectedFiber p A b).image (selectedExponent p)

theorem mem_selectedFiber {d : ℕ} {p : Fin d → ℕ} {A : Finset ℕ} {a b : ℕ} :
    a ∈ selectedFiber p A b ↔ a ∈ A ∧ selectedCore p a = b := by
  simp [selectedFiber]

theorem selectedExponent_injectiveOn_fiber {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≠ 0) (b : ℕ) :
    Set.InjOn (selectedExponent p) (↑(selectedFiber p A b) : Set ℕ) := by
  intro a ha c hc he
  have ha' := mem_selectedFiber.mp ha
  have hc' := mem_selectedFiber.mp hc
  calc
    a = selectedCore p a * primeMonomial p (selectedExponent p a) :=
      (selected_repr hp hinj (hA a ha'.1)).symm
    _ = selectedCore p c * primeMonomial p (selectedExponent p c) := by rw [ha'.2, hc'.2, he]
    _ = c := selected_repr hp hinj (hA c hc'.1)

theorem fiberExponents_antichain {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≠ 0) (hP : Primitive A) (b : ℕ) :
    ∀ e ∈ fiberExponents p A b, ∀ f ∈ fiberExponents p A b, e ≤ f → e = f := by
  classical
  intro e he f hf hle
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf
  have ha' := mem_selectedFiber.mp ha
  have hc' := mem_selectedFiber.mp hc
  have had : a ∣ c := by
    rw [← selected_repr hp hinj (hA a ha'.1), ← selected_repr hp hinj (hA c hc'.1)]
    rw [ha'.2, hc'.2]
    exact Nat.mul_dvd_mul_left b (primeMonomial_dvd_of_le p hle)
  exact congrArg (selectedExponent p) (hP a ha'.1 c hc'.1 had)

theorem selectedFiber_weight_identity {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≠ 0) (z : ℝ) {b : ℕ} (hb : b ≠ 0) :
    ∑ a ∈ selectedFiber p A b, weight z a =
      weight z b * ∑ e ∈ fiberExponents p A b, WeightedSperner.vectorWeight (selectedRatio z p) e := by
  classical
  unfold fiberExponents
  rw [Finset.mul_sum, Finset.sum_image (selectedExponent_injectiveOn_fiber hp hinj hA b)]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := mem_selectedFiber.mp ha
  calc
    weight z a = weight z (selectedCore p a * primeMonomial p (selectedExponent p a)) := by
      rw [selected_repr hp hinj (hA a ha'.1)]
    _ = weight z b * WeightedSperner.vectorWeight (selectedRatio z p) (selectedExponent p a) := by
      rw [ha'.2, weight_mul_primeMonomial z hp hb]

theorem primitive_fiber_bound {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {z H : ℝ} (hz : 0 < z)
    (hAnti : ∀ E : Finset (Fin d → ℕ),
      (∀ e ∈ E, ∀ f ∈ E, e ≤ f → e = f) →
        ∑ e ∈ E, WeightedSperner.vectorWeight (selectedRatio z p) e ≤ H)
    {A : Finset ℕ} (hA : ∀ a ∈ A, a ≠ 0) (hP : Primitive A) {b : ℕ} (hb : b ≠ 0) :
    ∑ a ∈ selectedFiber p A b, weight z a ≤ weight z b * H := by
  rw [selectedFiber_weight_identity hp hinj hA z hb]
  exact mul_le_mul_of_nonneg_left (hAnti _ (fiberExponents_antichain hp hinj hA hP b))
    (weight_nonneg hz.le b)

end
end Kucheriaviy
