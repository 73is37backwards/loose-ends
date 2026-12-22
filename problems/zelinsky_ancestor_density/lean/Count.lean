module

public import problems.zelinsky_ancestor_density.lean.Kernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace ZelinskyAncestor
open ZelinskyPrimitive

/-- At most floor(X/m) positive multiples of m. -/
theorem card_of_dvd_le (X m : ℕ) (_hm : 0 < m) (F : Finset ℕ)
    (hF : ∀ n∈F, 0 < n ∧ n ≤ X ∧ m∣n) : F.card ≤ X/m := by
  let f (n : ℕ) := n/m-1
  have hf : Set.InjOn f F := by
    intro x hx y hy he
    have hx' := hF x hx
    have hy' := hF y hy
    have hxq := Nat.div_mul_cancel hx'.2.2
    have hyq := Nat.div_mul_cancel hy'.2.2
    have hxpos : 0 < x/m := by
      by_contra h
      have hh : x/m=0 := Nat.eq_zero_of_not_pos h
      rw [hh,zero_mul] at hxq
      omega
    have hypos : 0 < y/m := by
      by_contra h
      have hh : y/m=0 := Nat.eq_zero_of_not_pos h
      rw [hh,zero_mul] at hyq
      omega
    change x/m-1=y/m-1 at he
    have hxy : x/m=y/m := by omega
    rw [←hxq,←hyq,hxy]
  rw [←Finset.card_image_of_injOn hf,←card_range (X/m)]
  apply card_le_card
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  have hh := hF n hn
  have hdiv := Nat.div_le_div_right (c:=m) hh.2.1
  have hnq := Nat.div_mul_cancel hh.2.2
  have hpos : 0 < n/m := by
    by_contra h
    have hz : n/m=0 := Nat.eq_zero_of_not_pos h
    rw [hz,zero_mul] at hnq
    omega
  apply mem_range.mpr
  dsimp [f]
  omega

theorem reciprocal_telescoping (B X : ℕ) (hB : 0 < B) (hBX : B ≤ X) :
    ∑ v∈Ioc B X, (1:ℝ)/((v:ℝ)*(v-1)) = 1/(B:ℝ)-1/(X:ℝ) := by
  induction X, hBX using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Ioc B (n+1)=insert (n+1) (Ioc B n) by
      ext x; simp; omega, sum_insert (by simp),ih]
    push_cast
    have hnR : (0:ℝ)<n := by exact_mod_cast (hB.trans_le hn)
    field_simp [ne_of_gt hnR, show (0:ℝ) < B by exact_mod_cast hB]

    ring

theorem card_square_multiples (X B : ℕ) (hB : 0 < B) (F : Finset ℕ)
    (hF : ∀ n∈F, 0 < n ∧ n ≤ X ∧ ∃ v, B < v ∧ v^2∣n) :
    (F.card:ℝ)≤(X:ℝ)/B := by
  let G (v : ℕ) := F.filter (fun n => v^2∣n)
  have hsub : F⊆(Ioc B X).biUnion G := by
    intro n hn
    obtain ⟨hnp,hnX,v,hv,hd⟩ := hF n hn
    have hvn := Nat.le_of_dvd hnp hd
    have hv2 : v≤v^2 := by nlinarith
    exact mem_biUnion.mpr ⟨v,mem_Ioc.mpr ⟨hv,hv2.trans (hvn.trans hnX)⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  have hcard : F.card≤∑ v∈Ioc B X, (G v).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcast : (F.card:ℝ)≤∑ v∈Ioc B X, ((G v).card:ℝ) := by exact_mod_cast hcard
  apply hcast.trans
  calc
    _ ≤ ∑ v∈Ioc B X, (X:ℝ)/((v:ℝ)*(v-1)) := by
      apply sum_le_sum
      intro v hv
      have hvB := (mem_Ioc.mp hv).1
      have hv2 : 2≤v := by omega
      have hc := card_of_dvd_le X (v^2) (by positivity) (G v) (by
        intro n hn
        have hh := hF n (mem_filter.mp hn).1
        exact ⟨hh.1,hh.2.1,(mem_filter.mp hn).2⟩)
      have hh : ((G v).card:ℝ)≤((X/(v^2):ℕ):ℝ) := by exact_mod_cast hc
      apply hh.trans
      apply (le_div_iff₀ (by
        have : (2:ℝ)≤v := by exact_mod_cast hv2
        exact mul_pos (by linarith) (by linarith))).2
      have hN := Nat.div_mul_le_self X (v^2)
      have hR : ((X/(v^2):ℕ):ℝ)*(v:ℝ)^2≤(X:ℝ) := by exact_mod_cast hN
      nlinarith
    _ ≤ _ := by
      -- telescoping bound
      by_cases hBX : B ≤ X
      · calc
          _ = (X:ℝ)*(∑ v∈Ioc B X, 1/((v:ℝ)*(v-1))) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro v _
            ring
          _ = (X:ℝ)*(1/(B:ℝ)-1/(X:ℝ)) := by rw [reciprocal_telescoping B X hB hBX]
          _ ≤ _ := by
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            simp only [one_div,one_mul]
            exact sub_le_self _ (by positivity)
      · have hEmpty : Ioc B X=∅ := by apply eq_empty_iff_forall_notMem.mpr; intro v hv; have := mem_Ioc.mp hv; omega
        simp [hEmpty]
        positivity
#print axioms card_square_multiples
end ZelinskyAncestor
