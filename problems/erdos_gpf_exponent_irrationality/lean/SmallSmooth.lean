module

public import problems.erdos_gpf_exponent_irrationality.lean.SmoothIE
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset Filter
open scoped Topology

theorem sum_factorization_le (X : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ n∈Ico 1 (X+1), (n.factorization p : ℝ) ≤ (X:ℝ)/((p:ℝ)-1) := by
  have hset : Ico 1 (X+1) = (range X).image (fun n => n+1) := by
    ext n; simp only [mem_Ico,mem_image,mem_range]
    constructor
    · intro h; exact ⟨n-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩; omega
  rw [hset,sum_image (fun _ _ _ _ h => by omega)]
  have he : X.factorial.factorization p = ∑ n∈range X, (n+1).factorization p := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.factorization_prod (by intro n hn; omega)]
    simp
  rw [←Nat.cast_sum, ←he]
  have h1 : (X.factorial.factorization p : ℝ) ≤ ((X/(p-1) : ℕ):ℝ) := by
    exact_mod_cast Nat.factorization_factorial_le_div_pred hp X
  exact h1.trans (by simpa [Nat.cast_sub hp.one_lt.le] using (Nat.cast_div_le (m:=X) (n:=p-1) (α:=ℝ)))

theorem log_eq_smooth_prime_sum {n Y : ℕ} (_hn : 1≤n) (hy : n.maxPrimeFac≤Y) :
    Real.log n = ∑ p∈primesUpTo Y, (n.factorization p : ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · rw [Nat.support_factorization]
    intro q hq
    obtain ⟨hp,hpd,hnd⟩ := Nat.mem_primeFactors.mp hq
    exact mem_primesUpTo.mpr ⟨(Nat.le_maxPrimeFac hnd hp hpd).trans hy,hp⟩
  · intro p hp; simp

theorem smooth_log_sum_le {C : ℝ} (_hC : 0<C)
    (hlog : ∀ x:ℕ,2≤x → ∑ p∈primesUpTo x, Real.log p / ((p:ℝ)-1) ≤ C*Real.log x)
    (X Y : ℕ) (hY : 2≤Y) :
    ∑ n∈smoothSet X Y, Real.log n ≤ C*X*Real.log Y := by
  calc
    _ = ∑ n∈smoothSet X Y, ∑ p∈primesUpTo Y, (n.factorization p : ℝ)*Real.log p := by
      apply sum_congr rfl
      intro n hn
      exact log_eq_smooth_prime_sum (mem_smoothSet.mp hn).1 (mem_smoothSet.mp hn).2.2
    _ = ∑ p∈primesUpTo Y, ∑ n∈smoothSet X Y, (n.factorization p : ℝ)*Real.log p := sum_comm
    _ ≤ ∑ p∈primesUpTo Y, (X:ℝ)/((p:ℝ)-1)*Real.log p := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_primesUpTo.mp hp).2
      rw [←sum_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      have hsub : smoothSet X Y⊆Ico 1 (X+1) := filter_subset _ _
      exact (sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hnot; positivity)).trans (sum_factorization_le X hp')
    _ = (X:ℝ)*∑ p∈primesUpTo Y, Real.log p/((p:ℝ)-1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ C*X*Real.log Y := by
      rw [mul_comm C (X:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlog Y hY) (Nat.cast_nonneg X)

theorem small_smooth_count {C e : ℝ} (hC : 0<C) (_he : 0<e)
    (hlog : ∀ x:ℕ,2≤x → ∑ p∈primesUpTo x, Real.log p / ((p:ℝ)-1) ≤ C*Real.log x)
    {X : ℕ} (hX : 2≤X) (hY : 2≤powFloor X e) :
    ((smoothSet X (powFloor X e)).card:ℝ) ≤ (X:ℝ)^(1/2:ℝ) + 2*C*e*X := by
  let Y := powFloor X e
  let Z := powFloor X (1/2)
  let A := (smoothSet X Y).filter (fun n => Z<n)
  let B := (smoothSet X Y).filter (fun n => ¬ Z<n)
  have hsplit : A.card+B.card=(smoothSet X Y).card := card_filter_add_card_filter_not _
  have hb : B.card≤Z := by
    rw [←show (Ico 1 (Z+1)).card=Z by simp]
    apply card_le_card
    intro n hn
    obtain ⟨hs,hn'⟩ := mem_filter.mp hn
    have hl := (mem_smoothSet.mp hs).1
    exact mem_Ico.mpr ⟨hl,by omega⟩
  have hb' : (B.card:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := (by exact_mod_cast hb : (B.card:ℝ)≤Z).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _))
  have hx' : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hlogx := Real.log_pos hx'
  have ha : (A.card:ℝ)* (Real.log X/2) ≤ ∑ n∈A, Real.log n := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro n hn
    have hn' := (mem_filter.mp hn).2
    have hreal : (X:ℝ)^(1/2:ℝ)<n := (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg X) _)).mp hn'
    have hle := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0<(X:ℝ)) _) hreal.le
    rw [Real.log_rpow (by linarith : 0<(X:ℝ))] at hle
    linarith
  have hsub : A⊆smoothSet X Y := filter_subset _ _
  have hsum : ∑ n∈A, Real.log n ≤ C*X*Real.log Y := by
    apply (sum_le_sum_of_subset_of_nonneg hsub ?_).trans (smooth_log_sum_le hC hlog X Y hY)
    intro n hn hnot
    exact Real.log_nonneg (by exact_mod_cast (mem_smoothSet.mp hn).1)
  have hY' : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hfloor : (Y:ℝ)≤(X:ℝ)^e := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hlogY := Real.log_le_log hY' hfloor
  rw [Real.log_rpow (by linarith : 0<(X:ℝ))] at hlogY
  have ha' : (A.card:ℝ) ≤ 2*C*e*X := by
    have h := (ha.trans hsum).trans (mul_le_mul_of_nonneg_left hlogY (by positivity : 0≤C*(X:ℝ)))
    apply (le_of_mul_le_mul_right ?_ hlogx)
    nlinarith only [h]
  have hs : (A.card:ℝ)+(B.card:ℝ)=(smoothSet X Y).card := by exact_mod_cast hsplit
  change ((smoothSet X Y).card:ℝ) ≤ _
  linarith

end ErdosGPF
