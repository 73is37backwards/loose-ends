module
public import problems.kucheriaviy_log_density.lean.GeometricMassSandwich
public import problems.kucheriaviy_log_density.lean.RoughMoment

@[expose] public section
namespace Kucheriaviy
open Finset WeightedSperner
noncomputable section

theorem roughSet_eq_cutoff {d Y N : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hple : ∀ i, p i ≤ Y)
    (hcover : ∀ r : ℕ, r.Prime → r ≤ Y → ∃ i, p i = r) :
    roughSet p N = roughSetCutoff Y N := by
  ext b
  rw [mem_roughSet, mem_roughSetCutoff]
  constructor
  · rintro ⟨hb, hr⟩
    refine ⟨hr.1,(mem_Icc.mp hb).2,?_⟩
    intro r hpr hdr
    by_contra! hle
    obtain ⟨i,hi⟩ := hcover r hpr hle
    exact hr.2 i (by rwa [hi])
  · rintro ⟨hb0,hbN,hr⟩
    refine ⟨mem_Icc.mpr ⟨hb0,hbN⟩,hb0,?_⟩
    intro i hi
    exact (not_lt_of_ge (hple i)) (hr (p i) (hp i) hi)

theorem roughOddSet_eq_cutoff {d Y N : ℕ} {p : Fin d → ℕ} (hY : 2 ≤ Y)
    (hp : ∀ i, (p i).Prime) (_hpOdd : ∀ i, Odd (p i)) (hple : ∀ i, p i ≤ Y)
    (hcover : ∀ r : ℕ, r.Prime → Odd r → r ≤ Y → ∃ i, p i = r) :
    roughOddSet p N = roughSetCutoff Y N := by
  ext b
  rw [mem_roughOddSet, mem_roughSet, mem_roughSetCutoff]
  constructor
  · rintro ⟨⟨hb,hr⟩,ho⟩
    refine ⟨hr.1,(mem_Icc.mp hb).2,?_⟩
    intro r hpr hdr
    by_contra! hle
    rcases hpr.eq_two_or_odd' with rfl | hro
    · exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdr)) ho
    · obtain ⟨i,hi⟩ := hcover r hpr hro hle
      exact hr.2 i (by rwa [hi])
  · rintro ⟨hb0,hbN,hr⟩
    have ho : Odd b := by
      by_contra hno
      have hd : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
      exact (not_lt_of_ge hY) (hr 2 Nat.prime_two hd)
    exact ⟨⟨mem_Icc.mpr ⟨hb0,hbN⟩,hb0,
      fun i hi => (not_lt_of_ge (hple i)) (hr (p i) (hp i) hi)⟩,ho⟩

theorem roughMass_eq_cutoff {d Y N : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hple : ∀ i, p i ≤ Y)
    (hcover : ∀ r : ℕ, r.Prime → r ≤ Y → ∃ i, p i = r) (z : ℝ) :
    roughMass z p N = roughMassCutoff z Y N := by
  unfold roughMass roughMassCutoff
  rw [roughSet_eq_cutoff hp hple hcover]

theorem roughOddMass_eq_cutoff {d Y N : ℕ} {p : Fin d → ℕ} (hY : 2 ≤ Y)
    (hp : ∀ i, (p i).Prime) (hpOdd : ∀ i, Odd (p i)) (hple : ∀ i, p i ≤ Y)
    (hcover : ∀ r : ℕ, r.Prime → Odd r → r ≤ Y → ∃ i, p i = r) (z : ℝ) :
    roughOddMass z p N = roughMassCutoff z Y N := by
  unfold roughOddMass roughMassCutoff
  rw [roughOddSet_eq_cutoff hY hp hpOdd hple hcover]

end
end Kucheriaviy
