module

public import problems.rainbow_ap_supersaturation.lean.Smooth

@[expose] public section

namespace RainbowAmplification
open Finset
theorem abstract_discrepancy {α : Type*} [DecidableEq α] (s : Finset α)
    (A : Finset ℕ) (L M k Q : ℕ) (hL : 0<L) (_hQ : 0<Q)
    (hA : A ⊆ Ico (k*L) M)
    (g : α → ℕ → ℝ) (v : α → ℝ) (C : ℝ) (hC : 0≤C)
    (hv : ∀ a ∈ s, 0≤v a)
    (hsum : ∑ x ∈ A, (∑ a ∈ s, g a x) = ∑ a ∈ s, v a)
    (hpairs : ∀ a ∈ s, ∀ b ∈ s, ∃ m : ℕ, 0<m ∧ m≤Q^2 ∧
      per m (fun x => g a x*g b x - if a=b then v a else 0) ∧
      (∑ i ∈ range m, (g a i*g b i - if a=b then v a else 0))=0 ∧
      ∀ x, |g a x*g b x - if a=b then v a else 0| ≤ C)
    (herr : (s.card:ℝ)^2 * ((Q:ℝ)^2/L)^k*C ≤ 1) :
    (∑ a ∈ s, v a) ≤ 1+2*(A.card:ℝ)*M := by
  let V := ∑ a ∈ s, v a
  let H := fun x => ∑ a ∈ s, g a x
  let e := ((Q:ℝ)^2/L)^k*C
  have hV : 0≤V := sum_nonneg hv
  have hE : ∀ x, avgit L k (fun i => (H i)^2) x ≤ V+(s.card:ℝ)^2*e := by
    intro x
    have hexpand : (fun i => (H i)^2) = fun i => ∑ a ∈ s, ∑ b ∈ s, g a i*g b i := by
      funext i
      simp only [H,pow_two,sum_mul,mul_sum]
      exact sum_comm
    rw [hexpand, avgit_sum]
    simp only [avgit_sum]
    calc
      _ ≤ ∑ a ∈ s, ∑ b ∈ s, ((if a=b then v a else 0)+e) := by
        apply sum_le_sum
        intro a ha
        apply sum_le_sum
        intro b hb
        obtain ⟨m,hm,hmQ,hp,hc,hbound⟩ := hpairs a ha b hb
        obtain ⟨_,_,hh⟩ := avgit_contract hm hL hp hc C hC hbound k
        have h := le_trans (le_abs_self _) (hh x)
        rw [avgit_sub_const L k hL] at h
        have he : ((m:ℝ)/L)^k*C ≤ e := by
          apply mul_le_mul_of_nonneg_right _ hC
          apply pow_le_pow_left₀ (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hmQ
        linarith
      _ = V+(s.card:ℝ)^2*e := by
        simp [sum_add_distrib, V, pow_two, mul_assoc]
  have hdom := smoothing_dominates L M k hL (fun i => (H i)^2) (fun _ => sq_nonneg _)
  have hss : ∑ i ∈ A, (H i)^2 ≤ (M:ℝ)*(V+1) := by
    calc
      _ ≤ ∑ i ∈ Ico (k*L) M, (H i)^2 := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := hdom
      _ ≤ ∑ i ∈ range M, (V+1) := by
        apply sum_le_sum
        intro i hi
        have h := hE i
        have herr' : (s.card:ℝ)^2*e ≤ 1 := by simpa [e,mul_assoc] using herr
        linarith
      _ = (M:ℝ)*(V+1) := by simp [mul_add]
  have hcs := sum_mul_sq_le_sq_mul_sq (R := ℝ) A (fun _ => 1) H
  simp only [one_mul,one_pow,sum_const, nsmul_eq_mul, mul_one] at hcs
  change (∑ x ∈ A,H x)^2 ≤ (A.card:ℝ)*∑ i ∈ A,(H i)^2 at hcs
  rw [show (∑ x ∈ A,H x)=V from hsum] at hcs
  have hquad : V^2≤(A.card:ℝ)*((M:ℝ)*(V+1)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hss (by positivity))
  by_cases h : V ≤ 1
  · have hh : 0≤(A.card:ℝ)*M := by positivity
    change V ≤ _
    linarith
  · have hvpos : 0<V := by linarith
    have hmul : V+1 ≤ 2*V := by linarith
    have hquad' : V^2≤(2*(A.card:ℝ)*M)*V := by
      calc
        _ ≤ _ := hquad
        _ ≤ (A.card:ℝ)*((M:ℝ)*(2*V)) := by gcongr
        _ = _ := by ring
    have hb : V ≤ 2*(A.card:ℝ)*M := by
      apply (le_of_mul_le_mul_right _ hvpos)
      simpa [pow_two] using hquad'
    change V≤_
    linarith
end RainbowAmplification
