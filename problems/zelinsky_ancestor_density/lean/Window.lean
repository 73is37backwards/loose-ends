module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

open Finset
namespace ZelinskyAncestor
/-- Each square in the integer interval [a,b] above A is separated by at least M.
The proof is a direct injection into equally spaced slots. -/
theorem square_window_count (d a b M : ℕ) (_hd : 0<d) (hM : 0<M)
    (hgap : ∀ s:ℕ, a≤d*s^2 → M≤d*(2*s+1)) :
    ((Icc 0 b).filter (fun s => a≤d*s^2 ∧ d*s^2≤b)).card ≤ (b-a)/M+1 := by
  let S := (Icc 0 b).filter (fun s => a≤d*s^2 ∧ d*s^2≤b)
  let f := fun s:ℕ => (d*s^2-a)/M
  have hmono : ∀ x∈S, ∀ y∈S, x<y → f x < f y := by
    intro x hx y hy hxy
    have hx' : a≤d*x^2 ∧ d*x^2≤b := (mem_filter.mp hx).2
    have hy' : a≤d*y^2 ∧ d*y^2≤b := (mem_filter.mp hy).2
    have hg := hgap x hx'.1
    have hstep : d*x^2+M ≤ d*y^2 := by
      have hh : d*(x+1)^2≤d*y^2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega) _)
      calc
        _ ≤ d*(x+1)^2 := by nlinarith
        _ ≤ _ := hh
    have hdiv : f x+1≤f y := by
      dsimp [f]
      apply (Nat.le_div_iff_mul_le hM).2
      have h := Nat.div_mul_le_self (d*x^2-a) M
      rw [Nat.add_mul]
      omega
    omega
  have hf : Set.InjOn f S := by
    intro x hx y hy he
    apply le_antisymm
    · by_contra hh; have := hmono y hy x hx (by omega); omega
    · by_contra hh; have := hmono x hx y hy (by omega); omega
  calc
    S.card = (S.image f).card := (card_image_of_injOn hf).symm
    _ ≤ (range ((b-a)/M+1)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
      have hs' := (mem_filter.mp hs).2
      apply mem_range.mpr
      dsimp [f]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hs'.2 a))
    _ = _ := card_range _

theorem small_kernel_count (t a b : ℕ) (ht : 1≤t)
    (ha : t^16≤a) (hab : b-a≤t^12)
    (F : Finset ℕ) (hF : ∀ n ∈ F, n ∈ Icc a b ∧ ∃ d ∈ Icc 1 (t^2), ∃ s ∈ Icc 0 b, n=d*s^2) :
    F.card ≤ t^2*(t^4+1) := by
  let S := (Icc 1 (t^2)).biUnion fun d =>
    (((Icc 0 b).filter (fun s => a≤d*s^2 ∧ d*s^2≤b)).image fun s => d*s^2)
  have hsub : F ⊆ S := by
    intro n hn
    obtain ⟨hI,d,hd,s,hsI,rfl⟩ := hF n hn
    have hdpos := (mem_Icc.mp hd).1
    have hs : s≤b := by
      have hh := (mem_Icc.mp hI).2
      have hh2 : s ≤ s^2 := by nlinarith
      have hh'' : s^2≤d*s^2 := by nlinarith
      omega
    exact mem_biUnion.mpr ⟨d,hd,mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hs⟩,mem_Icc.mp hI⟩,rfl⟩⟩
  have ht8 : 0<t^8 := by positivity
  calc
    _ ≤ S.card := card_le_card hsub
    _ ≤ ∑ d ∈ Icc 1 (t^2), (((Icc 0 b).filter (fun s => a≤d*s^2 ∧ d*s^2≤b)).image fun s => d*s^2).card := card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 (t^2), (t^4+1) := by
      apply sum_le_sum
      intro d hd
      have hdpos := (mem_Icc.mp hd).1
      have hgap (s : ℕ) (hs : a≤d*s^2) : t^8≤d*(2*s+1) := by
        have hsq : (t^8)^2≤(d*s)^2 := by
          calc
            _ = t^16 := by ring
            _ ≤ a := ha
            _ ≤ d*s^2 := hs
            _ ≤ _ := by
              have hh : d ≤ d*d := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s^2) hh]
        have h := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hsq
        nlinarith
      apply card_image_le.trans
      apply (square_window_count d a b (t^8) (by omega) ht8 hgap).trans
      apply Nat.add_le_add_right
      apply (Nat.div_le_div_right hab).trans
      rw [show t^12=t^4*t^8 by ring,Nat.mul_div_cancel _ ht8]
    _ = _ := by simp
end ZelinskyAncestor
