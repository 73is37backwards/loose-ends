module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset
namespace DenseBinary.Fringe
noncomputable section

theorem finite_geom_le (r : ℝ) (hr : 0≤r) (hr1 : r<1) (n : ℕ) :
    ∑ k∈range n,r^k ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr hr1)).2
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr n]

theorem geom_interval_le (r : ℝ) (hr : 0≤r) (hr1 : r<1) (L U : ℕ) :
    ∑ k∈Icc L U,r^k ≤ r^L/(1-r) := by
  have he : Icc L U = Ico L (U+1) := by ext k; simp
  rw [he,sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← mul_sum]
  calc
    _ ≤ r^L*(1/(1-r)) := mul_le_mul_of_nonneg_left (finite_geom_le r hr hr1 _) (pow_nonneg hr L)
    _ = _ := by ring

/-- Every value of the quotient by C occurs in at most C consecutive integer slots. -/
theorem div_fiber_card_le (C : ℕ) (hC : 0<C) (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun t=>t/C=k)).card≤C := by
  have hs : S.filter (fun t=>t/C=k) ⊆ Ico (k*C) ((k+1)*C) := by
    intro t ht
    obtain ⟨_,hk⟩:=mem_filter.mp ht
    apply mem_Ico.mpr
    constructor
    · simpa only [hk] using Nat.div_mul_le_self t C
    · apply (Nat.div_lt_iff_lt_mul hC).mp
      omega
  exact (card_le_card hs).trans (by rw [Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left])

/-- Summing a geometric tail with integer floor exponents costs at most C times
the ordinary geometric tail. -/
theorem floor_geom_interval (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (C : ℕ) (hC : 0<C) (T U : ℕ) :
    ∑ t∈Icc T U,r^(t/C) ≤ C*r^(T/C)/(1-r) := by
  classical
  have hm : ∀ t∈Icc T U,t/C∈Icc (T/C) (U/C) := by
    intro t ht
    obtain ⟨hl,hu⟩:=mem_Icc.mp ht
    exact mem_Icc.mpr ⟨Nat.div_le_div_right hl,Nat.div_le_div_right hu⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ = ∑ k∈Icc (T/C) (U/C),(((Icc T U).filter fun t=>t/C=k).card:ℝ)*r^k := by
      apply sum_congr rfl
      intro k hk
      rw [show (∑ t∈(Icc T U).filter (fun t=>t/C=k),r^(t/C)) =
          ∑ _t∈(Icc T U).filter (fun t=>t/C=k),r^k by
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]]
      simp
    _ ≤ ∑ k∈Icc (T/C) (U/C),(C:ℝ)*r^k := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_fiber_card_le C hC (Icc T U) k)
        (pow_nonneg hr k)
    _ = (C:ℝ)*(∑ k∈Icc (T/C) (U/C),r^k) := by rw [mul_sum]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (geom_interval_le r hr hr1 _ _) (Nat.cast_nonneg _)

/-- Reflection preserves the finite interval of targets away from both ends. -/
theorem sum_reflect (f : ℕ→ℝ) (B T : ℕ) :
    ∑ t∈Icc T (B-T),f (B-t) = ∑ t∈Icc T (B-T),f t := by
  classical
  by_cases h : T≤B
  · apply sum_bij (fun t _=>B-t)
    · intro t ht
      have hh := mem_Icc.mp ht
      exact mem_Icc.mpr (by omega)
    · intro a ha b hb he
      have h1:=mem_Icc.mp ha
      have h2:=mem_Icc.mp hb
      omega
    · intro b hb
      have he:=mem_Icc.mp hb
      exact ⟨B-b,mem_Icc.mpr (by omega),by omega⟩
    · intro a ha
      rfl
  · have hh : Icc T (B-T)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a
      simp only [mem_Icc]
      omega
    simp [hh]

theorem min_pow_bound (r : ℝ) (hr : 0≤r) (C a b M : ℕ) :
    r^(min a (min b M)/C) ≤ r^(a/C)+r^(b/C)+r^(M/C) := by
  by_cases h : a≤min b M
  · rw [min_eq_left h]
    linarith [pow_nonneg hr (b/C),pow_nonneg hr (M/C)]
  · rw [min_eq_right (by omega)]
    by_cases h' : b≤M
    · rw [min_eq_left h']
      linarith [pow_nonneg hr (a/C),pow_nonneg hr (M/C)]
    · rw [min_eq_right (by omega)]
      linarith [pow_nonneg hr (a/C),pow_nonneg hr (b/C)]

/-- Explicit two-sided fringe tail for missing-target probabilities. -/
theorem fringe_tail_sum (r : ℝ) (hr : 0≤r) (hr1 : r<1)
    (C : ℕ) (hC : 0<C) (B T M : ℕ) :
    ∑ t∈Icc T (B-T),r^(min t (min (B-t) M)/C) ≤
      2*C*r^(T/C)/(1-r)+(B+1)*r^(M/C) := by
  refine (sum_le_sum (fun t ht=>min_pow_bound r hr C t (B-t) M)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [sum_reflect (fun t=>r^(t/C)) B T]
  have h := floor_geom_interval r hr hr1 C hC T (B-T)
  have hc : (Icc T (B-T)).card≤B+1 := by rw [Nat.card_Icc]; omega
  have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
      ((Icc T (B-T)).card:ℝ)≤(B:ℝ)+1) (pow_nonneg hr (M/C))
  rw [show (2:ℝ)*C*r^(T/C)/(1-r) = 2*((C:ℝ)*r^(T/C)/(1-r)) by ring]
  linarith

#print axioms floor_geom_interval
#print axioms fringe_tail_sum
end
end DenseBinary.Fringe
