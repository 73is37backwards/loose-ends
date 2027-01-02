module
public import problems.erdos_straus_consecutive_products.lean.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Tactic
@[expose] public section

namespace ErdosStrausProducts
open Finset
open scoped BigOperators

private theorem log_factorial_upper (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k-1).factorial : ℝ) ≤ (k:ℝ) * Real.log k - k + 1 := by
  have he : Finset.Ioc 0 (k-1) = Finset.Ico 1 k := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [← Real.sum_log_eq_log_factorial (k-1), he]
  have hmono : MonotoneOn Real.log (Set.Icc ((1:ℕ):ℝ) (k:ℝ)) :=
    Real.strictMonoOn_log.monotoneOn.mono (by intro x hx; exact lt_of_lt_of_le zero_lt_one (by simpa using hx.1))
  have hh := hmono.sum_le_integral_Ico hk
  calc
    _ ≤ ∫ x in (1:ℝ)..(k:ℝ), Real.log x := by exact_mod_cast hh
    _ = _ := by rw [integral_log]; simp

private theorem log_one_plus_lower {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (2/3:ℝ)*t ≤ Real.log (1+t) := by
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 1-t by linarith) ht (show (1-t)+t=1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hh
  have he : (1-t)*1+t*2 = 1+t := by ring
  rw [he] at hh
  rw [mul_comm (2/3:ℝ) t]
  exact (mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) ht).trans hh

private theorem log_large {k : ℕ} (hk : 2048 ≤ k) :
    (22:ℝ)/3 ≤ Real.log k := by
  have hkR : (2048:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ 11 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log (2048:ℝ) := by rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) hkR

private theorem log_rising_lower (k s : ℕ) (hk : 0 < k) (hs : s ≤ k) :
    (s:ℝ)*Real.log k + (s:ℝ)*((s:ℝ)-1)/(3*(k:ℝ)) ≤
      Real.log (∏ i ∈ Finset.range s, ((k+i:ℕ):ℝ)) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  rw [Real.log_prod (fun i _ => by positivity)]
  have hterm (i : ℕ) (hi : i ∈ Finset.range s) :
      Real.log (k:ℝ) + (2/3:ℝ) * ((i:ℝ)/k) ≤ Real.log ((k+i:ℕ):ℝ) := by
    have hi' : (i:ℝ) ≤ (k:ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le.trans hs
    have ht := log_one_plus_lower (show (0:ℝ)≤(i:ℝ)/k by positivity)
      ((div_le_one hkR).2 hi')
    have he : ((k+i:ℕ):ℝ) = (k:ℝ)*(1+(i:ℝ)/k) := by push_cast; field_simp
    rw [he, Real.log_mul hkR.ne' (by positivity)]
    linarith
  have hsum (m : ℕ) : (∑ i ∈ Finset.range m, (i:ℝ)) = (m:ℝ)*((m:ℝ)-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
  calc
    _ = ∑ i ∈ Finset.range s, (Real.log (k:ℝ) + (2/3:ℝ)*((i:ℝ)/k)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      have hsum2 : (∑ i ∈ Finset.range s, (2/3:ℝ)*((i:ℝ)/k)) =
          (2/3:ℝ)*(∑ i ∈ Finset.range s, (i:ℝ))/k := by
        simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
      rw [hsum2, hsum]
      ring
    _ ≤ _ := Finset.sum_le_sum hterm

/-- For sufficiently large k the product of the smallest possible number
of consecutive distinct factors already exceeds (k-1)!. -/
theorem factorial_lt_rising (hRS : RosserSchoenfeld) {k : ℕ} (hk : 2048 ≤ k) :
    (k-1).factorial <
      ∏ i ∈ Finset.range (k - ((Finset.range k).filter Nat.Prime).card), (k+i) := by
  let p := ((Finset.range k).filter Nat.Prime).card
  let s := k-p
  have hp : p ≤ k := by simpa [p] using card_le_card (filter_subset Nat.Prime (range k))
  have hs : s ≤ k := Nat.sub_le _ _
  have hsR : (s:ℝ) = (k:ℝ)-(p:ℝ) := Nat.cast_sub hp
  have hkR : (2048:ℝ) ≤ k := by exact_mod_cast hk
  have hkP : (0:ℝ) < k := by linarith
  let L : ℝ := Real.log k
  have hL : 22/3 ≤ L := log_large hk
  have hLp : 0 < L := by linarith
  have hprime : (p:ℝ) ≤ (k:ℝ)/L*(1+3/(2*L)) := by
    have hh : p ≤ ((Finset.range (k+1)).filter Nat.Prime).card :=
      card_le_card (filter_subset_filter _ (range_mono (Nat.le_succ k)))
    exact (by exact_mod_cast hh : (p:ℝ) ≤ (((range (k+1)).filter Nat.Prime).card:ℝ)).trans
      (hRS k (by omega))
  have hfrac : 3/(2*L) ≤ (9:ℝ)/44 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpl : (p:ℝ)*L ≤ (k:ℝ)* (1 + 3/(2*L)) := by
    calc
      _ ≤ ((k:ℝ)/L*(1+3/(2*L)))*L := mul_le_mul_of_nonneg_right hprime hLp.le
      _ = _ := by field_simp
  have hpl2 : (p:ℝ)*L ≤ (53:ℝ)/44 * k := by
    calc
      _ ≤ (k:ℝ)*(1+3/(2*L)) := hpl
      _ ≤ (k:ℝ)*(1+9/44) := mul_le_mul_of_nonneg_left (by linarith) hkP.le
      _ = _ := by ring
  have hp6 : (p:ℝ) ≤ (k:ℝ)/6 := by
    have hpp : 0 ≤ (p:ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_left hL hpp
    nlinarith
  have hs5 : (5:ℝ)/6 * k ≤ (s:ℝ) := by linarith
  have hsq : (s:ℝ)*((s:ℝ)-1) ≥ ((5:ℝ)/6*k)*((5:ℝ)/6*k-1) := by
    exact mul_le_mul hs5 (by linarith) (by linarith) (by positivity)
  have hquad : (25:ℝ)/108*k-5/18 ≤ (s:ℝ)*((s:ℝ)-1)/(3*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 3*(k:ℝ))).2
    nlinarith
  have hslog : (k:ℝ)*L - (53:ℝ)/44*k ≤ (s:ℝ)*L := by
    rw [hsR]
    nlinarith
  have hstrict : (k:ℝ)*L-k+1 <
      (s:ℝ)*L+(s:ℝ)*((s:ℝ)-1)/(3*(k:ℝ)) := by
    linarith
  have hlow := log_rising_lower k s (by omega) hs
  have hup := log_factorial_upper k (by omega)
  have hlog : Real.log ((k-1).factorial:ℝ) < Real.log (∏ i ∈ range s, ((k+i:ℕ):ℝ)) :=
    hup.trans_lt (hstrict.trans_le hlow)
  have hreal : ((k-1).factorial:ℝ) < (∏ i ∈ range s, ((k+i:ℕ):ℝ)) :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  rw [← Nat.cast_prod] at hreal
  change (k-1).factorial < ∏ i ∈ range s, (k+i)
  exact_mod_cast hreal

private theorem k_add_le_orderEmb {S : Finset ℕ} {k s : ℕ} (hcard : S.card=s)
    (hmin : ∀ a ∈ S, k ≤ a) (i : Fin s) : k+i.val ≤ S.orderEmbOfFin hcard i := by
  let e := S.orderEmbOfFin hcard
  have hm (j : Fin s) : k ≤ e j := hmin _ (S.orderEmbOfFin_mem hcard j)
  have hh (i : ℕ) (hi : i < s) : k+i ≤ e ⟨i,hi⟩ := by
    induction i with
    | zero => simpa using hm ⟨0,hi⟩
    | succ i ih =>
      have h := ih (by omega)
      have hlt : e ⟨i, by omega⟩ < e ⟨i+1,hi⟩ := e.strictMono (by simp)
      omega
  exact hh i.val i.isLt

/-- Among finite sets of s distinct naturals ≥k the first s consecutive
integers have the least product. -/
theorem rising_le_distinct_prod {S : Finset ℕ} {k s : ℕ} (hk : 0 < k)
    (hcard : s ≤ S.card) (hmin : ∀ a ∈ S, k ≤ a) :
    (∏ i ∈ range s, (k+i)) ≤ ∏ a ∈ S,a := by
  obtain ⟨A,hAS,hA⟩ := exists_subset_card_eq hcard
  have hminA : ∀ a ∈ A, k ≤ a := fun a ha => hmin a (hAS ha)
  let e := A.orderEmbOfFin hA
  calc
    _ = ∏ i : Fin s, (k+i.val) := (Fin.prod_univ_eq_prod_range (fun i : ℕ => k+i) s).symm
    _ ≤ ∏ i : Fin s, e i := Finset.prod_le_prod (fun i _ => k_add_le_orderEmb hA hminA i)
    _ = ∏ a ∈ A,a := by
      rw [← A.map_orderEmbOfFin_univ hA, Finset.prod_map]
      rfl
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hAS (fun a ha _ => hk.trans_le (hmin a ha))

/-- The large-k branch of the distinct-factor inequality. -/
theorem factorial_lt_distinct_prod_large (hRS : RosserSchoenfeld) {k : ℕ}
    (hk : 2048 ≤ k) (S : Finset ℕ)
    (hcard : k-((Finset.range k).filter Nat.Prime).card ≤ S.card)
    (hmin : ∀ a∈S, k≤a) : (k-1).factorial < ∏ a∈S,a :=
  (factorial_lt_rising hRS hk).trans_le (rising_le_distinct_prod (k:=k) (by omega) hcard hmin)

end ErdosStrausProducts
