module

public import problems.lev_ap_covering.lean.Stability
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination

@[expose] public section


namespace LevCover

open scoped BigOperators

noncomputable section

variable {d p : ℕ} [Fact p.Prime]

def modMatVec (M : Fin d → Fin d → ℤ) (z : Fin d → ZMod p) : Fin d → ZMod p :=
  fun i => ∑ j, (M i j : ZMod p) * z j

def modImage (M : Fin d → Fin d → ℤ) : Finset (Fin d → ZMod p) :=
  Finset.univ.image (modMatVec M)

def column (M : Fin d → Fin d → ℤ) (j : Fin d) : Fin d → ZMod p :=
  fun i => (M i j : ZMod p)

def mulVec (t : ZMod p) (a : Fin d → ZMod p) : Fin d → ZMod p :=
  fun i => t * a i

theorem column_mem (M : Fin d → Fin d → ℤ) (j : Fin d) :
    column (p := p) M j ∈ modImage M := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun k => if k = j then 1 else 0, Finset.mem_univ _, ?_⟩
  ext i
  simp [modMatVec, column, mul_ite]

theorem mulVec_mem {M : Fin d → Fin d → ℤ} {a : Fin d → ZMod p}
    (ha : a ∈ modImage M) (t : ZMod p) : mulVec t a ∈ modImage M := by
  classical
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨fun j => t * z j, Finset.mem_univ _, ?_⟩
  ext i
  simp only [modMatVec, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mulVec_injective {a : Fin d → ZMod p} {j : Fin d}
    (hj : a j ≠ 0) : Function.Injective (fun t : ZMod p => mulVec t a) := by
  intro s t h
  have h' : s * a j = t * a j := congrFun h j
  exact mul_right_cancel₀ hj h'

theorem line_eq_image (M : Fin d → Fin d → ℤ) (a : Fin d → ZMod p)
    (ha : a ∈ modImage M) (j : Fin d) (hj : a j ≠ 0)
    (hc : (modImage (p := p) M).card = p) :
    Finset.univ.image (fun t : ZMod p => mulVec t a) = modImage M := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    exact mulVec_mem ha t
  · rw [hc, Finset.card_image_of_injective _ (mulVec_injective hj),
      Finset.card_univ, ZMod.card]

theorem cast_nonzero_between {n : ℤ} (h0 : 0 < n) (hp : n < (p : ℤ)) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
  obtain ⟨k, hk⟩ := hd
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hk0 : 0 < k := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hp0.le (le_of_not_gt hn)
    omega
  have hk1 : 1 ≤ k := by omega
  have := mul_le_mul_of_nonneg_left hk1 hp0.le
  simp only [mul_one] at this
  omega

theorem image_generator (M : Fin d → Fin d → ℤ) (hd : 0 < d)
    (hc : (modImage (p := p) M).card = p)
    (hdiag : ∀ i, 0 < M i i ∧ M i i < (p : ℤ))
    (hdiff : ∀ i j, i ≠ j → 0 < M i i - M j i ∧ M i i - M j i < (p : ℤ)) :
    ∃ a : Fin d → ZMod p, (∀ i, a i ≠ 0) ∧ Function.Injective a ∧
      (∀ b, b ∈ modImage M ↔ ∃ t : ZMod p, mulVec t a = b) := by
  classical
  let j : Fin d := ⟨0, hd⟩
  let a := column (p := p) M j
  have haj : a j ≠ 0 := cast_nonzero_between (hdiag j).1 (hdiag j).2
  have heq := line_eq_image M a (column_mem M j) j haj hc
  have hline : ∀ b, b ∈ modImage M ↔ ∃ t : ZMod p, mulVec t a = b := by
    intro b
    rw [← heq, Finset.mem_image]
    simp
  refine ⟨a, ?_, ?_, hline⟩
  · intro i hi
    obtain ⟨t, ht⟩ := (hline (column M i)).mp (column_mem M i)
    have hti := congrFun ht i
    change t * a i = (M i i : ZMod p) at hti
    rw [hi, mul_zero] at hti
    exact cast_nonzero_between (hdiag i).1 (hdiag i).2 hti.symm
  · intro i k he
    by_contra hik
    obtain ⟨t, ht⟩ := (hline (column M i)).mp (column_mem M i)
    have hti := congrFun ht i
    have htk := congrFun ht k
    change t * a i = (M i i : ZMod p) at hti
    change t * a k = (M k i : ZMod p) at htk
    have hz : ((M i i - M k i : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [← hti, ← htk, he, sub_self]
    exact cast_nonzero_between (hdiff i k hik).1 (hdiff i k hik).2 hz

def residue (x : Fin d → ℤ) : Fin d → ZMod p := fun i => (x i : ZMod p)

theorem residue_matVec (M : Fin d → Fin d → ℤ) (z : Fin d → ℤ) :
    residue (p := p) (matVec M z) = modMatVec M (residue z) := by
  ext i
  simp [residue, matVec, modMatVec]

theorem residue_lift (z : Fin d → ZMod p) :
    ∃ x : Fin d → ℤ, residue x = z := by
  refine ⟨fun i => (z i).val, ?_⟩
  ext i
  simp [residue]

theorem matVec_add (M : Fin d → Fin d → ℤ) (x y : Fin d → ℤ) :
    matVec M (x + y) = matVec M x + matVec M y := by
  ext i
  simp only [matVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem lift_of_modImage (M : Fin d → Fin d → ℤ)
    (hpZ : ∀ z : Fin d → ℤ, ∃ w, matVec M w = fun i => (p : ℤ) * z i)
    (x : Fin d → ℤ) (hx : residue (p := p) x ∈ modImage M) :
    ∃ z, matVec M z = x := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv⟩ := residue_lift u
  have hres : residue (p := p) (matVec M v) = residue x := by
    rw [residue_matVec, hv, hu]
  have hi : ∀ i, ∃ k : ℤ, x i - matVec M v i = (p : ℤ) * k := by
    intro i
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp (congrFun hres i)
  choose k hk using hi
  obtain ⟨w, hw⟩ := hpZ k
  refine ⟨v+w, ?_⟩
  rw [matVec_add, hw]
  ext i
  change matVec M v i + (p : ℤ) * k i = x i
  rw [← hk]
  ring

def cover (a : Fin d → ZMod p) (b δ : ZMod p) (l : ℕ) : Prop :=
  ∃ j : Option (Fin d) → ℕ, (∀ i, j i < l) ∧
    ∀ i, extendZero a i = b + δ * (j i : ZMod p)

theorem ap_lift (M : Fin d → Fin d → ℤ) (a : Fin d → ZMod p)
    (hd : 0 < d) (ha : ∀ i, a i ≠ 0) (ham : a ∈ modImage M)
    (hpZ : ∀ z : Fin d → ℤ, ∃ w, matVec M w = fun i => (p : ℤ) * z i)
    {b δ : ZMod p} {l : ℕ} (hδ : δ ≠ 0) (hcov : cover a b δ l) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧
      ∀ i j : Option (Fin d),
        |extendZero (realvec (matVec M z)) i - extendZero (realvec (matVec M z)) j| ≤
          (l : ℝ)-1 := by
  obtain ⟨k, hk, hcov⟩ := hcov
  let x : Fin d → ℤ := fun i => (k (some i) : ℤ) - (k none : ℤ)
  have hres : residue (p := p) x = mulVec δ⁻¹ a := by
    ext i
    have hs := hcov (some i)
    have hn := hcov none
    change a i = b + δ * (k (some i) : ZMod p) at hs
    change 0 = b + δ * (k none : ZMod p) at hn
    have h' : a i = δ * ((k (some i) : ZMod p) - (k none : ZMod p)) := by
      rw [hs, mul_sub]
      linear_combination -hn
    simp only [residue, x, mulVec, Int.cast_sub, Int.cast_natCast]
    rw [h', ← mul_assoc, inv_mul_cancel₀ hδ, one_mul]
  have hx : residue (p := p) x ∈ modImage M := by
    rw [hres]
    exact mulVec_mem ham δ⁻¹
  obtain ⟨z, hz⟩ := lift_of_modImage M hpZ x hx
  refine ⟨z, ?_, ?_⟩
  · intro hzero
    have hxzero : x = 0 := by
      rw [← hz, hzero]
      ext i
      simp [matVec]
    let i : Fin d := ⟨0, hd⟩
    have hh := congrFun hres i
    change (x i : ZMod p) = δ⁻¹ * a i at hh
    rw [hxzero] at hh
    simp only [Pi.zero_apply, Int.cast_zero] at hh
    exact (mul_ne_zero (inv_ne_zero hδ) (ha i)) hh.symm
  · intro i j
    rw [hz]
    have he : ∀ t : Option (Fin d), extendZero (realvec x) t =
        (k t : ℝ) - (k none : ℝ) := by
      intro t
      cases t with
      | none => simp [extendZero]
      | some t => simp [extendZero, realvec, x]
    rw [he, he]
    have hik : (k i : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt (hk i)
    have hjk : (k j : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt (hk j)
    have hi0 : 0 ≤ (k i : ℝ) := Nat.cast_nonneg _
    have hj0 : 0 ≤ (k j : ℝ) := Nat.cast_nonneg _
    apply abs_le.mpr
    constructor <;> linarith

end

end LevCover
