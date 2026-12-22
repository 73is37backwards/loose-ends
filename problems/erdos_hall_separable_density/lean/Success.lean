module

public import problems.erdos_hall_separable_density.lean.CRT
public import problems.erdos_hall_separable_density.lean.Mertens
public import problems.erdos_hall_separable_density.lean.RestrictedBlocks

@[expose] public section
open scoped BigOperators
namespace ErdosHall
noncomputable section
def blockIndices (P : Finset ℕ) (Y Z : ℕ) : Finset P :=
  Finset.univ.filter (fun i => Y < i.val ∧ i.val ≤ Z)
def success (P : Finset ℕ) (cap Y C : ℕ) : Finset (∀ i : P, Fin (i.val^(cap+1))) :=
  (blockIndices P (Y^(4*C)) (Y^(5*C))).biUnion
    (selectedBox (fun i : P => Fin (i.val^(cap+1)))
      (fun i => if i ∈ blockIndices P Y (Y^(20*C)) then exactEvent i.val cap 0 else Finset.univ)
      (fun i => exactEvent i.val cap 1))
theorem blockIndices_subset {P : Finset ℕ} {Y C : ℕ} (hY : 2≤Y) (hC : 0<C) :
    blockIndices P (Y^(4*C)) (Y^(5*C)) ⊆ blockIndices P Y (Y^(20*C)) := by
  intro i hi
  simp [blockIndices] at hi ⊢
  have h1 : Y ≤ Y^(4*C) := by simpa using pow_le_pow_right₀ (show 1≤Y by omega) (show 1≤4*C by omega)
  have h2 : Y^(5*C) ≤ Y^(20*C) := pow_le_pow_right₀ (by omega) (by omega)
  omega
theorem success_mem {P : Finset ℕ} {cap Y C : ℕ} (_hY : 2≤Y) (_hC : 0<C)
    (x : ∀ i:P, Fin (i.val^(cap+1))) :
    x ∈ success P cap Y C ↔
      ∃ j ∈ blockIndices P (Y^(4*C)) (Y^(5*C)), x j ∈ exactEvent j.val cap 1 ∧
        ∀ i ∈ blockIndices P Y (Y^(20*C)), i ≠ j → x i ∈ exactEvent i.val cap 0 := by
  classical
  unfold success
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hx⟩
    have H := (Finset.mem_filter.mp hx).2
    refine ⟨j,hj,?_,?_⟩
    · simpa using H j
    · intro i hi hij
      simpa [hi,hij] using H i
  · rintro ⟨j,hj,hx,H⟩
    refine ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro i
    by_cases hij : i=j
    · subst i; simpa using hx
    · by_cases hi : i ∈ blockIndices P Y (Y^(20*C))
      · simpa [hij,hi] using H i hi hij
      · simp [hij,hi]
theorem success_depends {P : Finset ℕ} {cap Y C : ℕ} (hY : 2≤Y) (hC : 0<C)
    (x y : ∀ i:P, Fin (i.val^(cap+1)))
    (hxy : ∀ i ∈ blockIndices P Y (Y^(20*C)), x i = y i) :
    x ∈ success P cap Y C ↔ y ∈ success P cap Y C := by
  rw [success_mem hY hC, success_mem hY hC]
  apply exists_congr
  intro j
  constructor <;> rintro ⟨hj,hj1,hh⟩ <;> refine ⟨hj,?_,?_⟩
  · rwa [← hxy j (blockIndices_subset hY hC hj)]
  · intro i hi hij; rw [← hxy i hi]; exact hh i hi hij
  · rwa [hxy j (blockIndices_subset hY hC hj)]
  · intro i hi hij; rw [hxy i hi]; exact hh i hi hij
theorem blockIndices_map (Y Z T : ℕ) (hZT : Z ≤ T) :
    (blockIndices (primesUpTo T) Y Z).map ⟨Subtype.val,Subtype.val_injective⟩ = blockPrimes Y Z := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hip⟩ := Finset.mem_map.mp hp
    change i.val = p at hip
    subst p
    have H := (Finset.mem_filter.mp i.property).2
    have hh : Y < i.val ∧ i.val ≤ Z := (Finset.mem_filter.mp hi).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), H⟩, ?_⟩
    intro hn
    have hlt : i.val < Y+1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    omega
  · intro hp
    obtain ⟨hpZ,hpY⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hZ,hprime⟩ := Finset.mem_filter.mp hpZ
    have hz : p < Z+1 := Finset.mem_range.mp hZ
    have H : p ∈ primesUpTo T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩
    have hy : Y < p := by
      by_contra! hh
      exact hpY (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩)
    exact Finset.mem_map.mpr ⟨⟨p,H⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,show p ≤ Z by omega⟩,rfl⟩
theorem success_probability (T cap Y C : ℕ) (hY:2≤Y) (hC:0<C) (hcap:1≤cap)
    (hT : Y^(20*C) ≤ T) :
    eventProb (success (primesUpTo T) cap Y C) =
      blockProd Y (Y^(20*C)) * blockRecip (Y^(4*C)) (Y^(5*C)) := by
  classical
  let P := primesUpTo T
  have hp (i : P) : Nat.Prime i.val := (Finset.mem_filter.mp i.property).2
  let : ∀ i : P, Nonempty (Fin (i.val^(cap+1))) := fun i =>
    ⟨⟨0,pow_pos (hp i).pos _⟩⟩
  unfold success
  rw [single_one_block_probability (fun i:P => Fin (i.val^(cap+1)))
    _ _ (fun i:P => (i.val:ℝ)) _ _ (blockIndices_subset hY hC)]
  · have hsmall : Y^(5*C) ≤ T := (pow_le_pow_right₀ (by omega) (by omega : 5*C≤20*C)).trans hT
    unfold blockProd blockRecip
    rw [← blockIndices_map Y (Y^(20*C)) T hT, ← blockIndices_map (Y^(4*C)) (Y^(5*C)) T hsmall,
      Finset.prod_map, Finset.sum_map]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold eventProb
    rw [exactEvent_mass i.val cap 0 (hp i).pos (by omega)]
    simp [div_eq_mul_inv]
  · intro i _
    unfold eventProb
    rw [exactEvent_mass i.val cap 1 (hp i).pos hcap,
      exactEvent_mass i.val cap 0 (hp i).pos (by omega)]
    simp
  · intro i _
    rw [Finset.disjoint_left]
    intro r hr0 hr1
    have H0 := (truncVal_exactEvent i.val cap 0 (hp i) (by omega) r).mpr hr0
    have H1 := (truncVal_exactEvent i.val cap 1 (hp i) hcap r).mpr hr1
    omega
end
end ErdosHall

namespace ErdosHall
noncomputable section
theorem success_pair_independent {P : Finset ℕ} (hp : ∀ i:P, Nat.Prime i.val)
    {cap Y Z C:ℕ} (hY : 2≤Y) (hZ : 2≤Z) (hC:0<C) (hYZ : Y^(20*C)≤Z) :
    eventProb (success P cap Y C ∩ success P cap Z C) =
      eventProb (success P cap Y C) * eventProb (success P cap Z C) := by
  classical
  let : ∀ i : P, Nonempty (Fin (i.val^(cap+1))) := fun i =>
    ⟨⟨0,pow_pos (hp i).pos _⟩⟩
  apply cylinder_independent (fun i:P => Fin (i.val^(cap+1))) (blockIndices P Y (Y^(20*C)))
  · exact success_depends hY hC
  · intro x y he
    apply success_depends hZ hC x y
    intro i hi
    apply he
    simp [blockIndices] at hi ⊢
    omega
theorem success_past_independent {P : Finset ℕ} (hp : ∀ i:P, Nat.Prime i.val)
    {cap Y C : ℕ} (hY : 2≤Y) (hC : 0<C) (B : Finset (∀ i:P,Fin (i.val^(cap+1))))
    (hB : ∀ x y, (∀ i:P, i.val≤Y → x i=y i) → (x∈B ↔ y∈B)) :
    eventProb (success P cap Y C ∩ B) = eventProb (success P cap Y C) * eventProb B := by
  classical
  let : ∀ i : P, Nonempty (Fin (i.val^(cap+1))) := fun i =>
    ⟨⟨0,pow_pos (hp i).pos _⟩⟩
  apply cylinder_independent (fun i:P => Fin (i.val^(cap+1))) (blockIndices P Y (Y^(20*C)))
  · exact success_depends hY hC
  · intro x y he
    apply hB x y
    intro i hi
    exact he i (by simp [blockIndices]; omega)
end
end ErdosHall

