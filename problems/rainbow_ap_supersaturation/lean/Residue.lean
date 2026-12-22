module

public import problems.rainbow_ap_supersaturation.lean.Energy
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace RainbowAmplification
open Finset
def cnt (A : Finset ℕ) (p r : ℕ) : ℕ := (A.filter fun x => x%p=r).card
noncomputable def g (A : Finset ℕ) (p x : ℕ) : ℝ :=
  (p:ℝ)*(cnt A p (x%p):ℝ)-A.card

noncomputable def v (A : Finset ℕ) (p : ℕ) : ℝ :=
  (∑ r ∈ range p, (g A p r)^2)/p

lemma cnt_le (A : Finset ℕ) (p r : ℕ) : cnt A p r ≤ A.card :=
  card_le_card (filter_subset _ _)

lemma sum_cnt (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ r ∈ range p, cnt A p r = A.card := by
  simp only [cnt,card_eq_sum_ones]
  exact sum_fiberwise_of_maps_to (g := fun i : ℕ => i%p)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hp)) (fun _ => (1:ℕ))

lemma g_mod (A : Finset ℕ) (p x : ℕ) : g A p (x%p) = g A p x := by
  simp [g]

lemma g_per (A : Finset ℕ) (p : ℕ) : per p (g A p) := by
  intro x
  simp [g]

lemma g_per_mul (A : Finset ℕ) (p q : ℕ) :
    per (p*q) (g A p) := fun x => per_add_mul p (g A p) (g_per A p) x q

lemma g_center (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ r ∈ range p, g A p r = 0 := by
  have he : (∑ r ∈ range p, g A p r) = ∑ r ∈ range p, ((p:ℝ)*cnt A p r-A.card) := by
    apply sum_congr rfl
    intro r hr
    rw [g, Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [he,sum_sub_distrib,←mul_sum,←Nat.cast_sum,sum_cnt A p hp]
  simp

lemma g_self_sum (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ x ∈ A, g A p x = v A p := by
  have hgroup := sum_fiberwise_of_maps_to (g := fun i : ℕ=>i%p)
    (fun i (hi : i ∈ A) => mem_range.mpr (Nat.mod_lt i hp)) (g A p)
  have he : (∑ r ∈ range p, ∑ i ∈ A with i%p=r, g A p i) =
      ∑ r ∈ range p, (cnt A p r:ℝ)*g A p r := by
    apply sum_congr rfl
    intro r hr
    calc
      _ = ∑ i ∈ A with i%p=r, g A p r := by
        apply sum_congr rfl
        intro i hi
        rw [←g_mod A p i, (mem_filter.mp hi).2]
      _ = _ := by simp [cnt,nsmul_eq_mul]
  rw [←hgroup,he,v]
  have hpR : (p:ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hpR).mpr
  rw [sum_mul]
  have he2 : (∑ r ∈ range p, ((cnt A p r:ℝ)*g A p r)*p) =
      ∑ r ∈ range p, (g A p r + (A.card:ℝ))*g A p r := by
    apply sum_congr rfl
    intro r hr
    unfold g
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
    ring
  rw [he2]
  simp_rw [add_mul, ←pow_two, sum_add_distrib, ←mul_sum]
  rw [g_center A p hp]
  ring

lemma g_sq_mean (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ r ∈ range p, ((g A p r)^2-v A p) = 0 := by
  simp only [v,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp [show (p:ℝ)≠0 by positivity];
  ring

lemma g_cross_mean (A : Finset ℕ) (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hc : p.Coprime q) :
    ∑ i ∈ range (p*q), g A p i * g A q i = 0 := by
  have he : (∑ i ∈ range (p*q), g A p i*g A q i) =
      ∑ t ∈ (range p)×ˢ(range q), g A p t.1*g A q t.2 := by
    apply sum_bij (fun i _ => (i%p,i%q))
    · intro i hi
      simp [Nat.mod_lt, hp, hq]
    · intro i hi j hj h
      have h' : i ≡ j [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      exact h'.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
    · intro t ht
      obtain ⟨ht1,ht2⟩ := mem_product.mp ht
      let z := Nat.chineseRemainder hc t.1 t.2
      refine ⟨z.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ (by omega) (by omega)),?_⟩
      apply Prod.ext
      · exact (show z.val%p=t.1%p from z.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp ht1))
      · exact (show z.val%q=t.2%q from z.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp ht2))
    · intro i hi
      simp only [g_mod]
  rw [he,sum_product]
  simp_rw [←mul_sum,g_center A q hq,mul_zero]
  simp

lemma v_nonneg (A : Finset ℕ) (p : ℕ) : 0≤ v A p := by
  unfold v
  positivity

lemma g_abs_le (A : Finset ℕ) (p x Q N : ℕ) (hp : 1≤p) (hpQ : p≤Q)
    (hA : A.card≤N) : |g A p x| ≤ (Q:ℝ)*N := by
  rw [abs_le]
  have ha : (A.card:ℝ)≤N := by exact_mod_cast hA
  have hp' : (p:ℝ)≤Q := by exact_mod_cast hpQ
  have hQ : (1:ℝ)≤Q := by exact_mod_cast hp.trans hpQ
  have hc : (cnt A p (x%p):ℝ)≤A.card := by exact_mod_cast cnt_le A p (x%p)
  unfold g
  constructor
  · have hh : (N:ℝ)≤Q*N := by nlinarith
    nlinarith only [hh,ha, show 0≤(p:ℝ)*cnt A p (x%p) by positivity]
  · have hh : (p:ℝ)*cnt A p (x%p)≤(Q:ℝ)*N := mul_le_mul hp' (hc.trans ha) (by positivity) (by positivity)
    linarith

lemma v_le (A : Finset ℕ) (p Q N : ℕ) (hp : 0<p) (hpQ : p≤Q)
    (hA : A.card≤N) : v A p ≤ ((Q:ℝ)*N)^2 := by
  unfold v
  apply (div_le_iff₀ (by positivity : 0<(p:ℝ))).mpr
  calc
    _ ≤ ∑ r ∈ range p, ((Q:ℝ)*N)^2 := by
      apply sum_le_sum
      intro r hr
      have h := g_abs_le A p r Q N (by omega) hpQ hA
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h _
    _ = _ := by simp [mul_comm]

end RainbowAmplification
