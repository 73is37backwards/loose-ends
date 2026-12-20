module

public import problems.oneill_spiro_matching.lean.short_core
public import problems.oneill_spiro_matching.lean.optimizer

/-! Translate the short-core bound into width variables. -/

@[expose] public section


open scoped BigOperators
open ConvexMatching GeometricMatchingOptimizer
namespace GeometricMatchingResidual
noncomputable section

private theorem lift_numeral {m n : Nat} (hm : 0 < m) (e : Fin m ↪o Fin n)
    {i : Nat} (hi : i < m) :
    liftOrderedCore hm e (i : ℤ) = cval hm e i := by
  have hc : (i : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp [liftOrderedCore,hc,cval,coreVertex]

private theorem coord_diff_width_sum {m n : Nat} (hm : 0 < m) (hn : 0 < n) (large : 1 < m)
    (e : Fin m ↪o Fin n) (i k : Nat) (hik : i+k < m) :
    cval hm e (i+k)-cval hm e i = ∑ t ∈ Finset.range k, widthAt hm e ((i+t : Nat) : ℤ) := by
  have hh := widthAt_sum hm hn large e (i : ℤ) k
  rw [← Nat.cast_add, lift_numeral hm e hik, lift_numeral hm e (by omega : i < m)] at hh
  push_cast
  omega

private theorem area_sum (ell : Nat) (δ : Nat → Nat) (i k : Nat) :
    totalArea (blocksFrom ell δ i k) =
      ∑ t ∈ Finset.range k, δ (i+t) * ∑ s ∈ Finset.range (i+t+1), δ (ell+s) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [blocksFrom,totalArea,ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [Nat.add_comm,Nat.add_left_comm]

theorem localPairs_card_staircase {m n ell : Nat}
    (hm : 0 < m) (hn : 0 < n) (hmell : m=2*ell+1) (hell : 0 < ell) (e : Fin m ↪o Fin n)
    {δ : Nat → Nat} (hδ : ∀ i < m, widthAt hm e i = δ i) :
    (localPairs hm e ell).card = staircasePairCount ell δ := by
  rw [localPairs_card hm e hmell,staircasePairCount,area_sum]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hip := Finset.mem_range.mp hi
  have h₁ := coord_diff_width_sum hm hn (by omega) e i 1 (by omega)
  simp only [Finset.sum_range_one,Nat.add_zero] at h₁
  rw [h₁,hδ _ (by omega)]
  have h₂ := coord_diff_width_sum hm hn (by omega) e ell (i+1) (by omega)
  rw [← Nat.add_assoc] at h₂
  rw [h₂]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  exact hδ _ (by have := Finset.mem_range.mp ht; omega)

theorem cluster_card_width {m n ell : Nat}
    (hm : 0 < m) (hn : 0 < n) (hmell : m=2*ell+1) (hell : 0 < ell) (e : Fin m ↪o Fin n)
    {δ : Nat → Nat} (hδ : ∀ i < m, widthAt hm e i = δ i) :
    (cluster hm e ell).card = 1+∑ i ∈ Finset.range (2*ell), δ i := by
  have h := coord_diff_width_sum hm hn (by omega) e 0 (2*ell) (by omega)
  simp only [Nat.zero_add] at h
  have hl := cval_le hm e (by omega : 0 ≤ 2*ell) (by omega : 2*ell < m)
  have he : (∑ i ∈ Finset.range (2*ell), widthAt hm e i) = ∑ i ∈ Finset.range (2*ell), δ i :=
    Finset.sum_congr rfl (fun i hi => hδ i (by have := Finset.mem_range.mp hi; omega))
  rw [he] at h
  rw [cluster_card]
  omega

theorem omitted_star_le {n b r : Nat} (hr : 3 ≤ r) (hb : b ≤ n) :
    (b-1).choose (r-1) ≤ (b-1).choose 2 * n.choose (r-3) := by
  have hp := Nat.choose_pos (n := r-1) (k := 2) (by omega)
  have h := Nat.choose_mul (n := b-1) (k := r-1) (s := 2) (by omega)
  rw [show r-1-2 = r-3 by omega] at h
  calc
    _ ≤ (b-1).choose (r-1) * (r-1).choose 2 := by
      exact Nat.le_mul_of_pos_right _ hp
    _ = _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem short_lower_for_widthData {m n ell r : Nat}
    (hr : 3 ≤ r) (hm : 0 < m) (hn : 0 < n) (hmell : m=2*ell+1) (hell : 0 < ell)
    (e : Fin m ↪o Fin n) {δ : Nat → Nat} (hδ : ∀ i < m, widthAt hm e i = δ i)
    (hpair : choose r 2 < staircasePairCount ell δ) :
    let b := 1+∑ i ∈ Finset.range (2*ell), δ i
    (choose (n-1) (r-1) : Int)+((choose r 2+1)*choose (n-b) (r-2):Nat) ≤
      ((windowFamily hm e (ell : ℤ) r).card : ℤ)+(choose (b-1) 2*choose n (r-3):Nat) := by
  let b := 1+∑ i ∈ Finset.range (2*ell), δ i
  have hb : (cluster hm e ell).card = b := cluster_card_width hm hn hmell hell e hδ
  have hpc := localPairs_card_staircase hm hn hmell hell e hδ
  have hlow := short_region_lower hm e hr hmell
  rw [hb,hpc] at hlow
  have hbn : b ≤ n := by
    have h := Finset.card_le_univ (cluster hm e ell)
    simpa [hb] using h
  have hstarZ : ((b-1).choose (r-1) : ℤ) ≤ (((b-1).choose 2 * n.choose (r-3) : Nat) : ℤ) := by
    exact_mod_cast omitted_star_le hr hbn
  simp only [choose_eq_mathlib] at hpair ⊢
  have hprodN : (r.choose 2+1)*(n-b).choose (r-2) ≤
      (staircasePairCount ell δ)*(n-b).choose (r-2) :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod : (((r.choose 2+1)*(n-b).choose (r-2) : Nat) : ℤ) ≤
      (staircasePairCount ell δ : ℤ) * ((n-b).choose (r-2) : ℤ) := by exact_mod_cast hprodN
  change ((n-1).choose (r-1) : ℤ)+((((r.choose 2+1)*(n-b).choose (r-2)):Nat):ℤ) ≤
    (windowFamily hm e (ell : ℤ) r).card + (((b-1).choose 2*n.choose (r-3):Nat):ℤ)
  omega

end
end GeometricMatchingResidual
