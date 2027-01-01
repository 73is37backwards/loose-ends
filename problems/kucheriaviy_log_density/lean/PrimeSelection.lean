module
public import problems.kucheriaviy_log_density.lean.PrimeEstimates
public import problems.kucheriaviy_log_density.lean.GeometricArithmetic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace Kucheriaviy
noncomputable section
open Finset WeightedSperner

def oddPrimeCount (Y : ℕ) : ℕ := (roughPrimes 2 Y).card

def oddPrimeAt (Y : ℕ) (i : Fin (oddPrimeCount Y)) : ℕ :=
  ((roughPrimes 2 Y).equivFin.symm i).val

theorem oddPrimeAt_mem (Y : ℕ) (i : Fin (oddPrimeCount Y)) :
    oddPrimeAt Y i∈roughPrimes 2 Y :=
  ((roughPrimes 2 Y).equivFin.symm i).property

theorem oddPrimeAt_spec (Y : ℕ) (i : Fin (oddPrimeCount Y)) :
    (oddPrimeAt Y i).Prime ∧ 2<oddPrimeAt Y i ∧ oddPrimeAt Y i≤Y := by
  obtain ⟨h,hp⟩ := mem_filter.mp (oddPrimeAt_mem Y i)
  exact ⟨hp,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

theorem oddPrimeAt_injective (Y : ℕ) : Function.Injective (oddPrimeAt Y) := by
  intro i j h
  apply (roughPrimes 2 Y).equivFin.symm.injective
  exact Subtype.ext h

theorem oddPrimeAt_surj {Y p : ℕ} (hp : p∈roughPrimes 2 Y) :
    ∃ i, oddPrimeAt Y i=p := by
  refine ⟨(roughPrimes 2 Y).equivFin ⟨p,hp⟩,?_⟩
  unfold oddPrimeAt
  simp

theorem oddPrimeAt_odd (Y : ℕ) (i : Fin (oddPrimeCount Y)) : Odd (oddPrimeAt Y i) := by
  rcases (oddPrimeAt_spec Y i).1.eq_two_or_odd' with h|h
  · have := (oddPrimeAt_spec Y i).2.1; omega
  · exact h

theorem oddPrimeAt_cover {Y p : ℕ} (hp : p.Prime) (ho : Odd p) (hY : p≤Y) :
    ∃ i,oddPrimeAt Y i=p := by
  apply oddPrimeAt_surj
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,hY⟩,hp⟩
  have hh := hp.two_le
  obtain ⟨k,hk⟩ := ho
  omega

theorem oddPrime_sum (Y : ℕ) (f : ℕ→ℝ) :
    (∑ i, f (oddPrimeAt Y i))=∑ p∈roughPrimes 2 Y,f p := by
  classical
  have he : (univ : Finset (Fin (oddPrimeCount Y))).image (oddPrimeAt Y)=roughPrimes 2 Y := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact oddPrimeAt_mem Y i
    · intro hp
      obtain ⟨i,hi⟩ := oddPrimeAt_surj hp
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  rw [←he,sum_image (fun x _ y _ h=>oddPrimeAt_injective Y h)]

def allPrimeAt (Y : ℕ) : Fin (oddPrimeCount Y+1)→ℕ := Fin.cons 2 (oddPrimeAt Y)

theorem allPrimeAt_prime (Y : ℕ) (i : Fin (oddPrimeCount Y+1)) :
    (allPrimeAt Y i).Prime := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [allPrimeAt] using Nat.prime_two
  · simpa [allPrimeAt] using (oddPrimeAt_spec Y j).1

theorem allPrimeAt_injective (Y : ℕ) : Function.Injective (allPrimeAt Y) := by
  apply Fin.cons_injective_of_injective _ (oddPrimeAt_injective Y)
  rintro ⟨i,hi⟩
  have := (oddPrimeAt_spec Y i).2.1
  omega

theorem allPrimeAt_le {Y : ℕ} (hY : 2≤Y) (i : Fin (oddPrimeCount Y+1)) :
    allPrimeAt Y i≤Y := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa [allPrimeAt] using hY
  · simpa [allPrimeAt] using (oddPrimeAt_spec Y j).2.2

theorem allPrimeAt_cover {Y p : ℕ} (hp : p.Prime) (hY : p≤Y) :
    ∃ i,allPrimeAt Y i=p := by
  rcases hp.eq_two_or_odd' with h|h
  · exact ⟨0,by simp [allPrimeAt,h]⟩
  · obtain ⟨i,hi⟩ := oddPrimeAt_cover hp h hY
    exact ⟨i.succ,by simpa [allPrimeAt] using hi⟩

theorem oddPrimeRatio_bounds {z : ℝ} (hz : 0<z) (hz2 : z≤2) (Y : ℕ)
    (i : Fin (oddPrimeCount Y)) : 0<selectedRatio z (oddPrimeAt Y) i ∧ selectedRatio z (oddPrimeAt Y) i≤2/3 := by
  have hp : (3:ℝ)≤oddPrimeAt Y i := by
    exact_mod_cast (show 3≤oddPrimeAt Y i from (oddPrimeAt_spec Y i).2.1)
  unfold selectedRatio
  exact ⟨div_pos hz (by linarith), (div_le_iff₀ (by linarith : 0<(oddPrimeAt Y i:ℝ))).2 (by linarith)⟩

theorem allPrimeRatio_bounds {z : ℝ} (hz : 0<z) (hz2 : z<2) (Y : ℕ)
    (i : Fin (oddPrimeCount Y+1)) : 0<selectedRatio z (allPrimeAt Y) i ∧ selectedRatio z (allPrimeAt Y) i<1 := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp only [selectedRatio,allPrimeAt,Fin.cons_zero,Nat.cast_ofNat]
    constructor <;> linarith
  · have h := oddPrimeRatio_bounds hz hz2.le Y j
    simpa [selectedRatio,allPrimeAt] using ⟨h.1,h.2.trans_lt (by norm_num : (2:ℝ)/3<1)⟩

theorem oddPrime_recip_sum_eq {Y : ℕ} (hY : 2≤Y) :
    (∑ i : Fin (oddPrimeCount Y),(oddPrimeAt Y i:ℝ)⁻¹)=primeRecip Y-1/2 := by
  rw [oddPrime_sum Y (fun p=>(p:ℝ)⁻¹)]
  have he : roughPrimes 2 Y=primesLE Y \ {2} := by
    ext p
    simp only [roughPrimes,mem_filter,mem_Ioc,mem_sdiff,mem_primesLE,mem_singleton,Nat.cast_le]
    constructor
    · intro h
      exact ⟨⟨h.2,h.1.2⟩,by omega⟩
    · intro h
      have hh := h.1.1.two_le
      exact ⟨⟨by omega,h.1.2⟩,h.1.1⟩
  have hs : ({2}:Finset ℕ)⊆primesLE Y := by
    intro p hp
    rw [mem_singleton] at hp; subst p
    exact mem_primesLE.mpr ⟨Nat.prime_two,by exact_mod_cast hY⟩
  rw [he]
  have h := sum_sdiff (f:=fun p : ℕ => (p:ℝ)⁻¹) hs
  unfold primeRecip
  simp at h
  linarith

theorem oddPrime_mean_eq {Y : ℕ} (hY : 2≤Y) (z : ℝ) :
    (∑ i : Fin (oddPrimeCount Y),selectedRatio z (oddPrimeAt Y) i) = z*(primeRecip Y-1/2) := by
  simp only [selectedRatio,div_eq_mul_inv,←mul_sum,oddPrime_recip_sum_eq hY]

def primeSquareConstant : ℝ := ∑' n:ℕ, ((n:ℝ)^2)⁻¹

theorem primeSquareConstant_nonneg : 0≤primeSquareConstant := tsum_nonneg fun n=>by positivity

theorem oddPrime_residual_mean_bound {z : ℝ} (hz : 0<z) (hz2 : z≤2) (Y : ℕ) :
    (∑ i : Fin (oddPrimeCount Y),
      (selectedRatio z (oddPrimeAt Y) i)^2/(1-selectedRatio z (oddPrimeAt Y) i))
      ≤ 3*z^2*primeSquareConstant := by
  have hs : Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  calc
    _ ≤ ∑ i : Fin (oddPrimeCount Y),3*z^2*((oddPrimeAt Y i:ℝ)^2)⁻¹ := by
      apply sum_le_sum
      intro i _
      have h := (oddPrimeRatio_bounds hz hz2 Y i).2
      have hp0 : 0<(oddPrimeAt Y i:ℝ) := by exact_mod_cast (oddPrimeAt_spec Y i).1.pos
      have hden : 0<1-selectedRatio z (oddPrimeAt Y) i := by linarith
      have ha : (selectedRatio z (oddPrimeAt Y) i)^2 ≤
          3*(selectedRatio z (oddPrimeAt Y) i)^2*(1-selectedRatio z (oddPrimeAt Y) i) := by
        nlinarith [mul_nonneg (sq_nonneg (selectedRatio z (oddPrimeAt Y) i))
          (show 0≤3*(1-selectedRatio z (oddPrimeAt Y) i)-1 by linarith)]
      apply (div_le_iff₀ hden).2
      convert ha using 1
      unfold selectedRatio
      field_simp [hp0.ne']
    _ = 3*z^2*∑ p∈roughPrimes 2 Y,((p:ℝ)^2)⁻¹ := by rw [←mul_sum,oddPrime_sum Y (fun p=>((p:ℝ)^2)⁻¹)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _=>by positivity)) (by positivity)

end
end Kucheriaviy
