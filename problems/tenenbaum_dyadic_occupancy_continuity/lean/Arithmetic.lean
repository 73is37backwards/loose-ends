module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Monotonic
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

open Set MeasureTheory Finset
namespace Occupancy
noncomputable section

def divisorCenters (n : ℕ) : Finset ℝ :=
  n.divisors.image (fun d : ℕ=>Real.logb 2 (d:ℝ))

def occupancy (n:ℕ) : ℝ := length 1 (divisorCenters n) / (n.divisors.card:ℝ)

theorem divisorCenters_mul (m n : ℕ) :
    divisorCenters (m*n) = sumCenters (divisorCenters m) (divisorCenters n) := by
  classical
  unfold divisorCenters sumCenters
  rw [Nat.divisors_mul,Finset.mul_def]
  ext x
  constructor
  · intro hx
    obtain ⟨_,hprod,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_image.mp hprod
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hb).ne'
    apply Finset.mem_image.mpr
    refine ⟨(Real.logb 2 a,Real.logb 2 b),Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,?_⟩
    rw [Nat.cast_mul,Real.logb_mul ha0 hb0]
  · intro hx
    obtain ⟨⟨y,z⟩,hyz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨hy,hz⟩:=Finset.mem_product.mp hyz
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hz
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hb).ne'
    exact Finset.mem_image.mpr ⟨a*b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,by rw [Nat.cast_mul,Real.logb_mul ha0 hb0]⟩

theorem divisor_count_mul {m n : ℕ} (h : m.Coprime n) :
    (m*n).divisors.card=m.divisors.card*n.divisors.card := by
  rw [h.divisors_mul,Finset.card_map,Finset.card_attach,Finset.card_product]

theorem divisorCenters_prime_pow (p k : ℕ) (hp : p.Prime) :
    divisorCenters (p^k) = (Finset.range (k+1)).image (fun i : ℕ=>(i:ℝ)*Real.logb 2 p) := by
  unfold divisorCenters
  rw [Nat.divisors_prime_pow hp,Finset.map_eq_image,Finset.image_image]
  congr 1
  funext i
  simp [Nat.cast_pow,Real.logb_pow]

theorem cover_mul_prime_pow (n p k : ℕ) (hp : p.Prime) :
    cover 1 (divisorCenters (n*p^k)) =
      copies (cover 1 (divisorCenters n)) (Real.logb 2 p) (k+1) := by
  rw [divisorCenters_mul,cover_sum,divisorCenters_prime_pow p k hp]
  ext x
  simp only [Set.mem_iUnion,Finset.mem_image,Finset.mem_range,mem_copies,shift,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t,⟨i,hi,rfl⟩,hx⟩
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨_,⟨i,hi,rfl⟩,hx⟩

theorem occupancy_prime_pow_decreasing (n p k : ℕ) (hn:0<n) (hp : p.Prime) (hcp : n.Coprime p) :
    occupancy (n*p^(k+1)) ≤ occupancy (n*p^k) := by
  have H := normalized_copies_decreasing (cover_measurable 1 (divisorCenters n))
    (cover_finite 1 (divisorCenters n)) (Real.logb 2 p) (k+1) (by omega)
  unfold occupancy length
  rw [cover_mul_prime_pow n p (k+1) hp,cover_mul_prime_pow n p k hp]
  rw [divisor_count_mul (hcp.pow_right (k+1)),divisor_count_mul (hcp.pow_right k)]
  simp only [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  push_cast at H
  have hcard : (0:ℝ) < n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  rw [mul_comm (n.divisors.card:ℝ),mul_comm (n.divisors.card:ℝ),←div_div,←div_div]
  exact div_le_div_of_nonneg_right H hcard.le

theorem occupancy_mul_le (m n : ℕ) (hm:0<m) (hn:0<n) (hc:m.Coprime n) :
    occupancy (m*n) ≤ occupancy m := by
  have H := measureReal_biUnion_finset_le (μ:=volume) (divisorCenters n)
    (fun t=>shift (cover 1 (divisorCenters m)) t)
  simp_rw [shift_length] at H
  rw [←cover_sum,←divisorCenters_mul,Finset.sum_const,nsmul_eq_mul] at H
  have hcM : (0:ℝ) < m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd m,hm.ne'⟩⟩
  have hcN : (0:ℝ) < n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hn.ne'⟩⟩
  have Hcard : (divisorCenters n).card≤n.divisors.card := Finset.card_image_le
  have H' : volume.real (cover 1 (divisorCenters (m*n))) ≤
      (n.divisors.card:ℝ)*volume.real (cover 1 (divisorCenters m)) :=
    H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Hcard) measureReal_nonneg)
  unfold occupancy length
  rw [divisor_count_mul hc,Nat.cast_mul]
  apply (div_le_div_iff₀ (mul_pos hcM hcN) hcM).mpr
  nlinarith [mul_le_mul_of_nonneg_right H' hcM.le]

theorem cover_mul_prime (n p : ℕ) (hp : p.Prime) :
    cover 1 (divisorCenters (n*p)) =
      cover 1 (divisorCenters n) ∪ shift (cover 1 (divisorCenters n)) (Real.logb 2 p) := by
  have H := cover_mul_prime_pow n p 1 hp
  rw [pow_one] at H
  rw [H,copies_succ,copies_succ]
  simp [copies,shift]

theorem occupancy_insertion_loss (m r p : ℕ) (hm:0<m) (hr:0<r) (hp:p.Prime)
    (hc:m.Coprime r) (hpc:(m*r).Coprime p)
    (u δ:ℝ) (hδ:0≤δ) (hδ1:δ≤1)
    (hover:Ico u (u+δ) ⊆ cover 1 (divisorCenters m) ∩
        shift (cover 1 (divisorCenters m)) (Real.logb 2 p)) :
    occupancy (m*r*p) ≤ occupancy (m*r) - δ*occupancy r/(2*(m.divisors.card:ℝ)) := by
  have H := insertion_loss (divisorCenters m) (divisorCenters r) (Real.logb 2 p) u δ hδ hδ1 hover
  rw [←divisorCenters_mul,←cover_mul_prime _ _ hp] at H
  have hcardP : p.divisors.card=2 := by
    rw [←pow_one p,Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  have hcM : (0:ℝ) < m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd m,hm.ne'⟩⟩
  have hcR : (0:ℝ) < r.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd r,hr.ne'⟩⟩
  unfold occupancy length
  rw [divisor_count_mul hpc,divisor_count_mul hc,hcardP]
  push_cast
  dsimp [length] at H
  have he : volume.real (cover 1 (divisorCenters (m*r*p))) /
        ((m.divisors.card:ℝ)*r.divisors.card*2) ≤
      (2*volume.real (cover 1 (divisorCenters (m*r))) -
        δ*volume.real (cover 1 (divisorCenters r))) /
        ((m.divisors.card:ℝ)*r.divisors.card*2) :=
    div_le_div_of_nonneg_right H (by positivity)
  convert he using 1
  field_simp

#print axioms occupancy_prime_pow_decreasing
#print axioms occupancy_mul_le
#print axioms occupancy_insertion_loss
end
end Occupancy
