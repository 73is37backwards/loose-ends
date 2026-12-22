module

public import problems.rainbow_ap_supersaturation.lean.QuadraticSieve
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace RainbowAmplification
open Finset AddChar
open scoped ComplexConjugate
noncomputable def expSum (A : Finset ℕ) (b p : ℕ) : ℂ :=
  ∑ x ∈ A, Complex.exp (2*(Real.pi:ℂ)*Complex.I*(b:ℂ)*(x:ℂ)/(p:ℂ))
noncomputable def energy (A : Finset ℕ) (b p : ℕ) : ℝ := ‖expSum A b p‖^2

lemma expSum_char (A : Finset ℕ) (b p : ℕ) [NeZero p] :
    expSum A b p = ∑ x ∈ A, ZMod.stdAddChar ((b:ZMod p)*(x:ZMod p)) := by
  apply sum_congr rfl
  intro x hx
  have h := ZMod.stdAddChar_coe (N:=p) (b*x:ℕ)
  push_cast at h
  rw [h]
  ring_nf

lemma energy_char_pair (A : Finset ℕ) (b p : ℕ) [NeZero p] :
    (energy A b p:ℂ) = ∑ x ∈ A, ∑ y ∈ A, ZMod.stdAddChar ((b:ZMod p)*((x:ZMod p)-(y:ZMod p))) := by
  rw [energy,Complex.ofReal_pow,←Complex.mul_conj',expSum_char]
  rw [map_sum,mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
  congr 1
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj _).symm

lemma char_ortho (p : ℕ) [NeZero p] (x y : ℕ) :
    (∑ b ∈ range p, ZMod.stdAddChar ((b:ZMod p)*((x:ZMod p)-(y:ZMod p)))) =
      if x%p=y%p then (p:ℂ) else 0 := by
  have hp := NeZero.pos p
  have he : (∑ b ∈ range p, ZMod.stdAddChar ((b:ZMod p)*((x:ZMod p)-(y:ZMod p)))) =
      ∑ b : ZMod p,ZMod.stdAddChar (b*((x:ZMod p)-(y:ZMod p))) := by
    apply sum_bij (fun (b : ℕ) _ => (b:ZMod p))
    · simp
    · intro a ha b hb he
      have hh := congrArg ZMod.val he
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] using hh
    · intro b hb
      exact ⟨b.val,mem_range.mpr (ZMod.val_lt b),ZMod.natCast_zmod_val b⟩
    · simp
  rw [he]
  have hiff : (x:ZMod p)-(y:ZMod p)=0 ↔ x%p=y%p := by
    rw [sub_eq_zero]
    exact ⟨fun h => by simpa [ZMod.val_natCast] using congrArg ZMod.val h,
      fun h => by rw [←ZMod.natCast_zmod_val (x:ZMod p),←ZMod.natCast_zmod_val (y:ZMod p), ZMod.val_natCast,ZMod.val_natCast,h]⟩
  split_ifs with h
  · rw [hiff.mpr h]
    simp
  · have hh : (x:ZMod p)-(y:ZMod p)≠0 := fun hz => h (hiff.mp hz)
    simp_rw [mul_comm _ ((x:ZMod p)-(y:ZMod p))]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hh)

lemma energy_sum (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ b ∈ range p,energy A b p = p*(∑ r ∈ range p,(cnt A p r:ℝ)^2) := by
  let : NeZero p := ⟨hp.ne'⟩
  have he : (∑ b ∈ range p, (energy A b p:ℂ)) =
      ∑ x ∈ A,∑ y ∈ A,if x%p=y%p then (p:ℂ) else 0 := by
    simp_rw [energy_char_pair]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    exact char_ortho p x y
  have he2 : (∑ x ∈ A,∑ y ∈ A,if x%p=y%p then (p:ℂ) else 0) =
      (p:ℂ)*(∑ r ∈ range p,(cnt A p r:ℂ)^2) := by
    have hh : (∑ x ∈ A,∑ y ∈ A,if x%p=y%p then (p:ℂ) else 0) =
        ∑ x ∈ A,(p:ℂ)*(cnt A p (x%p):ℂ) := by
      apply sum_congr rfl
      intro x hx
      simp only [←sum_filter]
      simp [cnt,eq_comm,mul_comm]
    rw [hh,←mul_sum]
    congr 1
    have hf := sum_fiberwise_of_maps_to (g:=fun x : ℕ => x%p)
      (fun x (hx:x∈A) => mem_range.mpr (Nat.mod_lt x hp))
      (fun x => (cnt A p (x%p):ℂ))
    rw [←hf]
    apply sum_congr rfl
    intro r hr
    calc
      _ = ∑ x ∈ A with x%p=r,(cnt A p r:ℂ) := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by simp [cnt,nsmul_eq_mul,pow_two]
  rw [he2] at he
  exact_mod_cast he

lemma energy_zero (A : Finset ℕ) (p : ℕ) :
    energy A 0 p = (A.card:ℝ)^2 := by
  simp [energy,expSum]

lemma v_eq_energy (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    v A p = ∑ b ∈ (range p).erase 0,energy A b p := by
  have h := energy_sum A p hp
  have hz := sum_erase_add (s:=range p) (a:=0) (f:=fun b => energy A b p)
    (mem_range.mpr hp)
  rw [energy_zero,h] at hz
  have hg : (∑ r ∈ range p, (g A p r)^2) =
      (∑ r ∈ range p, ((p:ℝ)*cnt A p r-A.card)^2) := by
    apply sum_congr rfl
    intro r hr
    rw [g, Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [v,hg]
  have hh : ∑ r ∈ range p,((p:ℝ)*cnt A p r-A.card)^2 =
      (p:ℝ)^2*(∑ r ∈ range p,(cnt A p r:ℝ)^2) - (p:ℝ)*(A.card:ℝ)^2 := by
    calc
      _ = ∑ r ∈ range p,((p:ℝ)^2*(cnt A p r:ℝ)^2-
          (2*(p:ℝ)*A.card)*(cnt A p r:ℝ)+(A.card:ℝ)^2) := by
        apply sum_congr rfl
        intro r hr
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,sum_cnt A p hp]
        simp [nsmul_eq_mul]
        ring
  rw [hh]
  apply (div_eq_iff (show (p:ℝ)≠0 by positivity)).mpr
  linear_combination (p:ℝ)*hz.symm
end RainbowAmplification
