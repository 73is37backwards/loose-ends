module

public import problems.erdos_0610.lean.WeightProfiles
public import problems.erdos_0610.lean.WeightedCounting

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem candidateWeight_nonneg (G : SimpleGraph V) (D : ℝ) (hD : 0 < D)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (S : Finset V) (x : V) :
    0 ≤ candidateWeight G D f S x := by
  unfold candidateWeight
  exact mul_nonneg (hf x) (pow_nonneg (div_nonneg zero_le_one hD.le) _)

private theorem weight_extension_le (G : SimpleGraph V) (D : ℝ) (hD : 1 ≤ D)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (S A : Finset V) (hSA : S⊆A) :
    weight G D f A ≤ weight G D f S * ∏ x ∈ A \ S, candidateWeight G D f S x := by
  classical
  have hd0 : 0 < D := by linarith
  have hbase0 : 0 ≤ 1/D := by positivity
  have hbase1 : 1/D ≤ 1 := (div_le_one hd0).mpr hD
  let B := A \ S
  have hSdisj : Disjoint S B := Finset.disjoint_sdiff
  have hAeq : S ∪ B = A := union_sdiff_of_subset hSA
  have hwA : weight G D f A = weight G D f S * weight G D f B *
      (1 / D) ^ (2 * ∑ x ∈ B,(neighbors G S x).card) := by
    rw [← weight_union_disjoint G D f S B hSdisj, hAeq]
  rw [hwA]
  change _ ≤ weight G D f S * ∏ x∈B, candidateWeight G D f S x
  have hprod : (∏ x ∈ B, candidateWeight G D f S x) =
      (∏ x ∈ B, f x)* (1/D)^(2*∑ x∈B,(neighbors G S x).card) := by
    simp only [candidateWeight, prod_mul_distrib]
    rw [prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [hprod]
  have hWB : weight G D f B ≤ ∏ x∈B,f x := by
    unfold weight
    exact mul_le_of_le_one_right (prod_nonneg (fun x hx => (hf x).le)) (pow_le_one₀ hbase0 hbase1)
  have hp := mul_le_mul_of_nonneg_left hWB (weight_pos G D hd0 f hf S).le
  have hp2 := mul_le_mul_of_nonneg_right hp (pow_nonneg hbase0 (2*∑ x∈B,(neighbors G S x).card))
  exact hp2.trans_eq (by ring)

/-- The weighted mass of all small members is covered by weighted extensions of the safe members. -/
theorem small_cover_bound (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (t M : ℕ) (f : V → ℝ) (hf : ∀ x, 0 < f x ∧ f x ≤ 1)
    (hZ : (∑ A∈F, weight G ((2*t+1:ℕ):ℝ) f A) ≤ (2:ℝ)^M) :
    (∑ A ∈ F.filter (fun A => A.card ≤ 2*t), weight G ((2*t+1:ℕ):ℝ) f A) ≤
      (((2*t+1:ℕ):ℝ)^2*(1+6*(M:ℝ)))^(2*t) *
        (∑ S ∈ safeFamily G R F, weight G ((2*t+1:ℕ):ℝ) f S * (1/((2*t+1:ℕ):ℝ))^(2*S.card)) := by
  classical
  let D : ℝ := ((2*t+1:ℕ):ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hD1 : 1 ≤ D := by dsimp [D]; exact_mod_cast (show 1 ≤ 2*t+1 by omega)
  let w := weight G D f
  let big := safeFamily G R F
  let small := F.filter (fun A => A.card ≤ 2*t)
  let safeSmall := big.filter (fun S => S.card ≤ 2*t)
  let sel : Finset V → Finset V := fun A => if h : A∈F then
    Classical.choose (exists_candidate_cover G R F hF A h) else ∅
  have hsel (A : Finset V) (hA : A∈F) :
      sel A ∈ big ∧ sel A ⊆ A ∧ A \ sel A ⊆ candidates G R F (sel A) := by
    dsimp [sel, big]; rw [dite_eq_left hA]
    exact Classical.choose_spec (exists_candidate_cover G R F hF A hA)
  have hmaps : ∀ A ∈ small, sel A ∈ safeSmall := by
    intro A hA
    have hs := hsel A (mem_filter.mp hA).1
    exact mem_filter.mpr ⟨hs.1,(card_le_card hs.2.1).trans (mem_filter.mp hA).2⟩
  change (∑ A∈small,w A) ≤ _
  rw [← sum_fiberwise_of_maps_to hmaps w]
  let coef : ℝ := (D^2*(1+6*(M:ℝ)))^(2*t)
  have hcoef : 0 ≤ coef := by dsimp [coef]; positivity
  have hbound (S:Finset V) (hS : S ∈ safeSmall) :
      (∑ A∈small.filter (fun A => sel A = S), w A) ≤ coef * (w S * (1/D)^(2*S.card)) := by
    let T := candidates G R F S
    let a := candidateWeight G D f S
    let fiber := small.filter (fun A => sel A = S)
    let target := T.powerset.filter (fun B => B.card ≤ 2*t)
    have hsafety := (mem_safeFamily.mp (mem_filter.mp hS).1).2
    have hsmallS := (mem_filter.mp hS).2
    have hSprop (A:Finset V) (hA:A∈fiber) : S ⊆ A ∧ A\S ⊆ T := by
      have hs := hsel A (mem_filter.mp (mem_filter.mp hA).1).1
      rw [(mem_filter.mp hA).2] at hs
      exact hs.2
    have ha0 : ∀ x, 0 ≤ a x := fun x => candidateWeight_nonneg G D hD f (fun x => (hf x).1.le) S x
    have hw0 : 0 ≤ w S := (weight_pos G D hD f (fun x=> (hf x).1) S).le
    have hsum : (∑ A∈fiber, w A) ≤ ∑ B∈target, w S * ∏ x∈B,a x := by
      apply Finset.sum_le_sum_of_injOn (fun A:Finset V => A\S)
      · intro A hA B hB he
        have hsA := (hSprop A hA).1
        have hsB := (hSprop B hB).1
        change A\S = B\S at he
        calc
          A = S ∪ A\S := (union_sdiff_of_subset hsA).symm
          _ = S ∪ B\S := by rw [he]
          _ = B := union_sdiff_of_subset hsB
      · intro B hB
        obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
        refine mem_filter.mpr ⟨mem_powerset.mpr (hSprop A hA).2,?_⟩
        exact (card_le_card (sdiff_subset : A\S ⊆ A)).trans (mem_filter.mp (mem_filter.mp hA).1).2
      · intro A hA
        exact weight_extension_le G D hD1 f (fun x=> (hf x).1) S A (hSprop A hA).1
      · intro B hB _hnot
        exact mul_nonneg hw0 (prod_nonneg (fun x hx => ha0 x))
    have htarget : (∑ B∈target, ∏ x∈B,a x) ≤ (1+6*(M:ℝ))^(2*t) := by
      have h := sum_small_subsets_le_pow T a (fun x hx=>ha0 x) (2*t)
      have hcand := weighted_candidate_bound G R F hF t M f hf S hsafety hsmallS hZ
      change (∑ x∈T,a x) ≤ 6*(M:ℝ) at hcand
      have hnon : 0 ≤ ∑ x∈T,a x := sum_nonneg (fun x hx=>ha0 x)
      exact h.trans (pow_le_pow_left₀ (by positivity) (show 1+∑ x∈T,a x ≤ 1+6*(M:ℝ) by linarith) _)
    have hweight : w S ≤ D^(4*t)*(w S*(1/D)^(2*S.card)) := by
      have hpow : D^(2*S.card) ≤ D^(4*t) := pow_le_pow_right₀ hD1 (by omega)
      have hnn : 0 ≤ w S*(1/D)^(2*S.card) := by positivity
      have H := mul_le_mul_of_nonneg_right hpow hnn
      have hid : D^(2*S.card)*(w S*(1/D)^(2*S.card))=w S := by
        rw [← mul_assoc, mul_comm (D^(2*S.card)) (w S), mul_assoc, ← mul_pow]
        field_simp
        simp
      rwa [hid] at H
    change (∑ A∈fiber,w A) ≤ _
    calc
      _ ≤ ∑ B∈target, w S*∏ x∈B,a x := hsum
      _ = w S*(∑ B∈target,∏ x∈B,a x) := by rw [mul_sum]
      _ ≤ w S*(1+6*(M:ℝ))^(2*t) := mul_le_mul_of_nonneg_left htarget hw0
      _ ≤ (D^(4*t)*(w S*(1/D)^(2*S.card)))*(1+6*(M:ℝ))^(2*t) :=
        mul_le_mul_of_nonneg_right hweight (by positivity)
      _ = _ := by
        dsimp [coef]
        rw [mul_pow, ← pow_mul]
        rw [show 2*(2*t)=4*t by omega]
        ring
  calc
    _ ≤ ∑ S ∈ safeSmall, coef * (w S * (1/D)^(2*S.card)) := sum_le_sum hbound
    _ ≤ ∑ S ∈ big, coef * (w S * (1/D)^(2*S.card)) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro S hSb hnot
      exact mul_nonneg hcoef (mul_nonneg (weight_pos G D hD f (fun x => (hf x).1) S).le (by positivity))
    _ = _ := by rw [← mul_sum]

end Clique610
