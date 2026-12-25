module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section


namespace FreimanRestricted

open Finset BigOperators

variable {r : ℕ}

def dot (g c : Fin r → ℤ) : ℤ := ∑ i, c i * g i

def reduce₂ (c : Fin r → ℤ) : Fin r → ZMod 2 := fun i => c i

def centerZ (o : Option (Fin r)) : Fin r → ℤ := fun i => if o = some i then 1 else 0

def center (o : Option (Fin r)) : Fin r → ZMod 2 := reduce₂ (centerZ o)

def relSet (g : Fin r → ℤ) (L : ℕ) : Set (Fin r → ZMod 2) :=
  {u | ∃ c : Fin r → ℤ, (∀ i, |c i| ≤ (L : ℤ)) ∧ dot g c = 0 ∧ reduce₂ c = u}

def relSpan (g : Fin r → ℤ) (L : ℕ) : Submodule (ZMod 2) (Fin r → ZMod 2) :=
  Submodule.span _ (relSet g L)

abbrev Q (g : Fin r → ℤ) (L : ℕ) := (Fin r → ZMod 2) ⧸ relSpan g L

def centerValue (g : Fin r → ℤ) (o : Option (Fin r)) : ℤ := o.elim 0 g

lemma dot_center (g : Fin r → ℤ) (o : Option (Fin r)) :
    dot g (centerZ o) = centerValue g o := by
  cases o <;> simp [dot, centerZ, centerValue]

lemma dot_sub (g c b : Fin r → ℤ) : dot g (c-b) = dot g c - dot g b := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sum (g : Fin r → ℤ) {ι : Type*} [Fintype ι] (c : ι → Fin r → ℤ) :
    dot g (∑ j, c j) = ∑ j, dot g (c j) := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma reduce_sum {ι : Type*} [Fintype ι] (c : ι → Fin r → ℤ) :
    reduce₂ (∑ j, c j) = ∑ j, reduce₂ (c j) := by
  ext i
  simp [reduce₂, Finset.sum_apply]

lemma reduce_sub (c b : Fin r → ℤ) : reduce₂ (c-b) = reduce₂ c - reduce₂ b := by
  ext i; simp [reduce₂]

lemma center_injective : Function.Injective (center (r := r)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · rename_i j
    have := congrFun h j
    simp [center, reduce₂, centerZ] at this
  · rename_i j
    have := congrFun h j
    simp [center, reduce₂, centerZ] at this
  · rename_i i j
    by_contra hn
    have hij : i ≠ j := by simpa using hn
    have := congrFun h i
    simp [center, reduce₂, centerZ, hij.symm] at this

lemma span_lift (g : Fin r → ℤ) (L : ℕ) {u : Fin r → ZMod 2}
    (hu : u ∈ relSpan g L) :
    ∃ c : Fin r → ℤ, (∀ i, |c i| ≤ (r : ℤ) * L) ∧ dot g c = 0 ∧ reduce₂ c = u := by
  classical
  let H := relSpan g L
  have hrank : Module.finrank (ZMod 2) H ≤ r := by
    have h := Submodule.finrank_le H
    simpa [Module.finrank_pi] using h
  obtain ⟨b, hbmem, hbspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (relSet g L)
  change Submodule.span _ (Set.range b) = H at hbspan
  have huu : u ∈ Submodule.span (ZMod 2) (Set.range b) := hbspan.symm ▸ hu
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp huu
  choose c hcabs hc0 hcred using hbmem
  let c' : Fin (Module.finrank (ZMod 2) H) → Fin r → ℤ := fun j => if a j = 0 then 0 else c j
  refine ⟨∑ j, c' j, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_apply]
    calc
      |∑ j, c' j i| ≤ ∑ j, |c' j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (Module.finrank (ZMod 2) H), (L : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : a j = 0
        · simp [c', hj]
        · simpa [c', hj] using hcabs j i
      _ = (Module.finrank (ZMod 2) H : ℤ) * L := by simp
      _ ≤ (r : ℤ)*L := by
        gcongr
  · rw [dot_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : a j = 0
    · simp [c', hj, dot]
    · simpa [c', hj] using hc0 j
  · rw [reduce_sum, ← ha]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = 0
    · simp only [c', hj, ite_eq_left, zero_smul]
      ext i
      simp [reduce₂]
    · have h1 : a j = 1 := by
        have hh : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
        have h01 := hh (a j)
        exact h01.resolve_left hj
      simpa [c', hj, h1] using hcred j

lemma center_abs_sum (o : Option (Fin r)) : ∑ l, |centerZ o l| ≤ (1 : ℤ) := by
  cases o with
  | none => simp [centerZ]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [centerZ]
    · intro l _ hl; simp [centerZ, hl.symm]
    · simp

lemma parity_collision (g : Fin r → ℤ) (L : ℕ) {i j : Option (Fin r)}
    (h : (relSpan g L).mkQ (center i) = (relSpan g L).mkQ (center j)) :
    ∃ c : Fin r → ℤ, 2 * dot g c = centerValue g j-centerValue g i ∧
      (∑ l,(c l).natAbs) ≤ 2+r*r*L := by
  have hu : center j-center i ∈ relSpan g L := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (relSpan g L).mkQ (center j-center i) = 0
    simp [map_sub, h]
  obtain ⟨b, hbabs, hb0, hbr⟩ := span_lift g L hu
  let z : Fin r → ℤ := centerZ j-centerZ i-b
  have hzred : reduce₂ z = 0 := by
    simp [z, reduce_sub, hbr, center]
  have heven : ∀ l, (2:ℤ) ∣ z l := by
    intro l
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (z l) 2).mp
    exact congrFun hzred l
  choose c hc using heven
  refine ⟨c, ?_, ?_⟩
  · have hdz : dot g z = centerValue g j-centerValue g i := by
      simp [z, dot_sub, dot_center, hb0]
    calc
      2 * dot g c = dot g z := by
        simp only [dot, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [hc l]
        ring
      _ = centerValue g j-centerValue g i := hdz
  · have hcabs : ∀ l, |c l| ≤ |centerZ j l|+|centerZ i l|+(r:ℤ)*L := by
      intro l
      calc
        |c l| ≤ |z l| := by
          rw [hc l, abs_mul]
          norm_num
          linarith [abs_nonneg (c l)]
        _ ≤ |centerZ j l|+|centerZ i l|+|b l| := by
          change |centerZ j l-centerZ i l-b l| ≤ _
          exact (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
        _ ≤ _ := by gcongr; exact hbabs l
    have H := Finset.sum_le_sum (fun l (_:l∈(univ : Finset (Fin r))) => hcabs l)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at H
    have hfin : (∑ l, |c l|) ≤ 2+(r:ℤ)*r*L := by
      calc
        _ ≤ (∑ l, |centerZ j l|)+(∑ l, |centerZ i l|)+(r:ℤ)*((r:ℤ)*L) := H
        _ ≤ _ := by linarith [center_abs_sum i, center_abs_sum j]
    exact_mod_cast (show ((∑ l, (c l).natAbs : ℕ):ℤ) ≤ ((2+r*r*L:ℕ):ℤ) by
      simpa [Int.natCast_natAbs, mul_assoc] using hfin)

lemma centers_injective_zero (g : Fin r → ℤ) :
    Function.Injective (fun o : Option (Fin r) => (relSpan g 0).mkQ (center o)) := by
  intro i j h
  have hu : center j-center i ∈ relSpan g 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (relSpan g 0).mkQ (center j-center i) = 0
    simp [map_sub,h]
  obtain ⟨b,hb,_,hbr⟩ := span_lift g 0 hu
  have hb0 : b = 0 := by
    ext l
    have hh := hb l
    simp at hh
    exact hh
  rw [hb0] at hbr
  have heq : center j-center i = 0 := by
    rw [← hbr]
    ext l
    simp [reduce₂]
  exact center_injective (sub_eq_zero.mp heq).symm

end FreimanRestricted
