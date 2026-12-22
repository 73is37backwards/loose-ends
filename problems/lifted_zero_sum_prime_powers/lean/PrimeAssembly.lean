module

public import problems.lifted_zero_sum_prime_powers.lean.PrimeRemainder
public import Mathlib.Data.Finset.Max

@[expose] public section

open scoped BigOperators
namespace PrimeLift

/-- Select a largest collection whose signed count at zero is nonzero.
    A maximal-adjustment lemma gives all the corrections needed by the unused
    positions. The signed-count vanishing bound limits the selected collection,
    and the equal-lift bound limits all unused positions. -/
theorem bound_assembly {p q m r : ℕ} (A : Fin m → Fin r → ℤ)
    (hbad : Bad (p:=q) A)
    (coeff : Finset (Fin m) → (Fin r → ZMod q) → ZMod p)
    (hempty : coeff ∅ 0 ≠ 0)
    (hvan : ∀ S : Finset (Fin m), r*(q-1) < S.card → coeff S 0 = 0)
    (hadjust : ∀ B : Finset (Fin m), coeff B 0 ≠ 0 →
      (∀ U : Finset (Fin m), B.card < U.card → coeff U 0 = 0) →
      ∀ T : Finset (Fin m), Disjoint T B → ∃ I ⊆ B,
        ∑ i ∈ I, res (p:=q) A i = -(∑ i ∈ T, res (p:=q) A i))
    (hbound : ∀ (m' r' : Nat) (D : Fin m' → Fin r' → ℤ),
       (∀ i, res (p:=q) D i ≠ 0) →
       (∀ P Q : Finset (Fin m'),
          (∑ i∈P,res (p:=q) D i) = (∑ i∈Q,res (p:=q) D i) →
          ∀ j, ((q:ℤ)^2) ∣ (∑ i∈P,D i j) - ∑ i∈Q,D i j) →
       m' ≤ r'*(q-1)) :
    m ≤ 2*r*(q-1) := by
  classical
  let family : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun S => coeff S 0 ≠ 0)
  have hfamily : family.Nonempty := ⟨∅, by simp [family,hempty]⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image family Finset.card hfamily
  have hnonzero : coeff B 0 ≠ 0 := (Finset.mem_filter.mp hB).2
  have hbig : ∀ U : Finset (Fin m), B.card < U.card → coeff U 0 = 0 := by
    intro U hU
    by_contra hn
    have hu : U ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact (not_le_of_gt hU) (hmax _ hu)
  have hBcard : B.card ≤ r*(q-1) := by
    by_contra! h
    exact hnonzero (hvan B h)
  have hCcard := unused_bound hbad B (hadjust B hnonzero hbig) hbound
  have hLe : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hmain : m ≤ 2*(r*(q-1)) := by omega
  calc
    m ≤ 2*(r*(q-1)) := hmain
    _ = 2*r*(q-1) := (Nat.mul_assoc _ _ _).symm

end PrimeLift
