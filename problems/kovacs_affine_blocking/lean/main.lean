module
public import problems.kovacs_affine_blocking.lean.Selector
public import problems.kovacs_affine_blocking.lean.Cardinality
@[expose] public section
open Finset
namespace AffineBlocking.General
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Every odd divisor of the nonzero-field order yields the indicated exact blocker size. -/
theorem exists_blocker (h : ℕ) (hh : Odd h) (hd : h ∣ Fintype.card F - 1)
    (hq : Fintype.card F % 2 = 1) :
    ∃ B : Finset (Point F),
      B.card = (Fintype.card F - 1) * (2 * Fintype.card F - 1) +
        (Fintype.card F^2 - (Fintype.card F/2)*h) ∧
      ∀ a b : Point F, b ≠ (0,0,0) →
        ∃ t : F, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∈ B := by
  classical
  have hc : ringChar F ≠ 2 := by
    intro he
    have := FiniteField.even_card_of_char_two he
    omega
  have hn := Ring.neg_one_ne_one_of_char_ne_two hc
  let r : F → ℕ := fun x => (Fintype.equivFin F x).val
  have hr : Function.Injective r := fun x y he => (Fintype.equivFin F).injective (Fin.ext he)
  let C := selectorConditions hh hn r hr
  have hA := selector_count hh hn r hr
  have hAs : 2 * (aset (selectorPred h r)).card + 1 = Fintype.card F := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    change 2 * (univ.filter (selectorPred h r)).card + 1 = Fintype.card F
    omega
  have hAcard : (aset (selectorPred h r)).card = Fintype.card F/2 := by omega
  have hp : 0 < h := by obtain ⟨k,hk⟩ := hh; omega
  have hHcard : (hset (subgroupPred (F:=F) h)).card = h := subgroup_count hp hd
  refine ⟨blocker (subgroupPred h) (selectorPred h r), ?_, hits_line C⟩
  rw [blocker_card C hAs, hAcard, hHcard]

/-- The same cardinality, with all subtractions and division cleared. -/
theorem exists_blocker_exact (h : ℕ) (hh : Odd h) (hd : h ∣ Fintype.card F - 1)
    (hq : Fintype.card F % 2 = 1) :
    ∃ B : Finset (Point F),
      2 * B.card + h * (Fintype.card F - 1) + 6 * Fintype.card F =
        6 * Fintype.card F ^ 2 + 2 ∧
      ∀ a b : Point F, b ≠ (0,0,0) →
        ∃ t : F, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∈ B := by
  obtain ⟨B,hB,hline⟩ := exists_blocker (F:=F) h hh hd hq
  refine ⟨B, ?_, hline⟩
  let q := Fintype.card F
  let a := q/2
  have ha : q = 2*a+1 := by dsimp [a,q]; omega
  have hpos : 0 < q-1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hhq : h ≤ q-1 := Nat.le_of_dvd hpos hd
  have ham : a*h ≤ q^2 := by
    have haq : a ≤ q := Nat.div_le_self _ _
    have hq' : h ≤ q := by omega
    simpa [pow_two] using Nat.mul_le_mul haq hq'
  have hm : (q^2-a*h)+a*h=q^2 := Nat.sub_add_cancel ham
  change B.card = (q-1)*(2*q-1)+(q^2-a*h) at hB
  change 2*B.card+h*(q-1)+6*q=6*q^2+2
  rw [hB]
  have h1 : q-1=2*a := by omega
  have h2 : 2*q-1=4*a+1 := by omega
  rw [h1,h2]
  have h3 : 2*(2*a*(4*a+1)) + 6*q = 4*q^2 + 2 := by rw [ha]; ring
  calc
    _ = (2*(2*a*(4*a+1))+6*q) + 2*((q^2-a*h)+a*h) := by ring
    _ = _ := by rw [h3,hm]; ring

/-- At cardinality q congruent to 3 modulo 4 the saving is quadratic. -/
theorem exists_blocker_mod4 (hc : Fintype.card F % 4 = 3) :
    ∃ B : Finset (Point F),
      4 * B.card + 10 * Fintype.card F = 11 * Fintype.card F ^ 2 + 3 ∧
      ∀ a b : Point F, b ≠ (0,0,0) →
        ∃ t : F, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∈ B := by
  let q := Fintype.card F
  let h := q/2
  have hh : Odd h := by rw [Nat.odd_iff]; dsimp [h,q]; omega
  have hd : h ∣ q-1 := ⟨2, by dsimp [h,q]; omega⟩
  obtain ⟨B,hB,hline⟩ := exists_blocker (F:=F) h hh hd (by omega)
  refine ⟨B, ?_, hline⟩
  rw [hB]
  change 4 * ((q - 1) * (2*q - 1) + (q^2 - h*h)) + 10*q = 11*q^2+3
  have hq : q = 2*h+1 := by dsimp [h,q]; omega
  rw [hq]
  have h1 : 2*h+1-1=2*h := by omega
  have h2 : 2*(2*h+1)-1=4*h+1 := by omega
  have h3 : (2*h+1)^2 - h*h = 3*h^2+4*h+1 := by
    have H : (2*h+1)^2 = h*h + (3*h^2+4*h+1) := by ring
    rw [H]
    omega
  rw [h1,h2,h3]
  ring

theorem exists_line_free (h : ℕ) (hh : Odd h) (hd : h ∣ Fintype.card F - 1)
    (hq : Fintype.card F % 2 = 1) :
    ∃ S : Finset (Point F),
      S.card + ((Fintype.card F - 1) * (2 * Fintype.card F - 1) +
        (Fintype.card F^2 - (Fintype.card F/2)*h)) = Fintype.card F^3 ∧
      ∀ a b : Point F, b ≠ (0,0,0) →
        ∃ t : F, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∉ S := by
  obtain ⟨B,hB,hline⟩ := exists_blocker (F:=F) h hh hd hq
  refine ⟨univ \ B, ?_, ?_⟩
  · have hs := card_sdiff_add_card_eq_card (subset_univ B)
    have hcard : (univ : Finset (Point F)).card = Fintype.card F ^ 3 := by
      simp [Fintype.card_prod, pow_succ, mul_assoc]
    rw [hcard,hB] at hs
    exact hs
  · intro a b hb
    obtain ⟨t,ht⟩ := hline a b hb
    exact ⟨t, by simp [ht]⟩

theorem exists_line_free_mod4 (hc : Fintype.card F % 4 = 3) :
    ∃ S : Finset (Point F),
    4*S.card + 11*Fintype.card F^2+3 = 4*Fintype.card F^3+10*Fintype.card F ∧
    ∀ a b : Point F, b ≠ (0,0,0) →
      ∃ t : F, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∉ S := by
  obtain ⟨B,hB,hline⟩ := exists_blocker_mod4 (F := F) hc
  refine ⟨univ \ B, ?_, ?_⟩
  · have hs := card_sdiff_add_card_eq_card (subset_univ B)
    have hq : (univ : Finset (Point F)).card = Fintype.card F ^ 3 := by
      simp [Fintype.card_prod, pow_succ, mul_assoc]
    rw [hq] at hs
    omega
  · intro a b hb
    obtain ⟨t,ht⟩ := hline a b hb
    exact ⟨t, by simp [ht]⟩

theorem prime_blocker (p : ℕ) (hp : p.Prime) (hc : p % 4 = 3) :
    ∃ B : Finset (Point (ZMod p)),
      4 * B.card + 10*p = 11*p^2 + 3 ∧
      ∀ a b : Point (ZMod p), b ≠ (0,0,0) →
        ∃ t : ZMod p, (a.1+t*b.1,a.2.1+t*b.2.1,a.2.2+t*b.2.2) ∈ B := by
  let : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa only [ZMod.card] using exists_blocker_mod4 (F:=ZMod p) (by rwa [ZMod.card])


end AffineBlocking.General
