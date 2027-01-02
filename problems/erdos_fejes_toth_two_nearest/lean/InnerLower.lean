module
public import problems.erdos_fejes_toth_two_nearest.lean.TriangularGrid
public import problems.erdos_fejes_toth_two_nearest.lean.Extrema
@[expose] public section

namespace EFTNearest
open scoped BigOperators
open Finset

noncomputable def familyGrid {m : ℕ} (d : ℝ) (q : Fin m → Square) : Finset GridIndex :=
  univ.biUnion (squareGrid d ∘ q)

lemma family_grid_count {m : ℕ} {d : ℝ} (hd : 0<d) (q : Fin m → Square)
    (hdis : ∀ i j, i ≠ j → Disjoint (q i).interior (q j).interior) :
    (∑ j, (q j).side^2) - 2*d*(∑ j, (q j).side) ≤ d*gridHeight d*((familyGrid d q).card:ℝ) := by
  classical
  have Hdis : ∀ i ∈ (univ : Finset (Fin m)), ∀ j ∈ univ, i ≠ j →
      Disjoint (squareGrid d (q i)) (squareGrid d (q j)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (hdis i j hij) (grid_mem_interior hd _ hp) (grid_mem_interior hd _ hq)
  have hc : (familyGrid d q).card = ∑ j, (squareGrid d (q j)).card := by
    unfold familyGrid
    apply Finset.card_biUnion
    exact Hdis
  rw [hc, Nat.cast_sum]
  have H : (∑ j, ((q j).side^2-(q j).side*(d+gridHeight d))) ≤
      ∑ j, d*gridHeight d*((squareGrid d (q j)).card:ℝ) :=
    Finset.sum_le_sum (fun j _ => square_grid_count hd (q j))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at H
  have Hs : 0 ≤ ∑ j, (q j).side := Finset.sum_nonneg (fun j _ => (q j).side_pos.le)
  calc
    _ ≤ (∑ j, (q j).side^2) - (∑ j, (q j).side)*(d+gridHeight d) := by
      have Hs' := mul_nonneg Hs (sub_nonneg.mpr (gridHeight_le hd))
      linarith [show 2*d*(∑ j, (q j).side) - (∑ j, (q j).side)*(d+gridHeight d) = (∑ j, (q j).side)*(d-gridHeight d) by ring]
    _ ≤ _ := H

set_option maxHeartbeats 800000 in
theorem separationLower_of_inner {D : Set Point} {T : ℝ}
    (J : JordanArea D T) : SeparationLower D T := by
  classical
  intro ε he
  let C := sharpConstant T
  have hC : 0<C := by dsimp [C,sharpConstant]; have := J.area_pos; positivity
  let η := min (ε/2) (C/2)
  have hη : 0<η := lt_min (by positivity) (by positivity)
  have hηC : η≤C/2 := min_le_right _ _
  have hηε : η≤ε/2 := min_le_left _ _
  let L := C-η
  have hL : 0<L := by dsimp [L]; linarith
  have hLC : L<C := by dsimp [L]; linarith
  let R := L^2*Real.sqrt 3/2
  have h3 : 0<Real.sqrt 3 := by positivity
  have hCsq : C^2=2*T/Real.sqrt 3 := Real.sq_sqrt (by have := J.area_pos; positivity)
  have hRT : R<T := by
    have H := (sq_lt_sq₀ hL.le hC.le).mpr hLC
    have H2 := mul_lt_mul_of_pos_right H h3
    dsimp [R]
    rw [hCsq, div_mul_cancel₀ _ h3.ne'] at H2
    linarith
  obtain ⟨m,q,hq,hdis,ha⟩ := J.inner ((T-R)/2) (by linarith)
  let A := ∑ j, (q j).side^2
  let S := ∑ j, (q j).side
  have hA : R<A := by dsimp [A]; linarith
  have hS : 0≤S := Finset.sum_nonneg (fun j _ => (q j).side_pos.le)
  let μ := (A-R)/(2*S+1)
  have hμ : 0<μ := div_pos (sub_pos.mpr hA) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((L/μ)^2+1)
  refine ⟨N,?_⟩
  intro n hn
  have hnR : (L/μ)^2+1 < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnp : (0:ℝ)<n := by nlinarith
  let d := L/Real.sqrt n
  have hsq := Real.sq_sqrt hnp.le
  have hsqrt := Real.sqrt_pos.mpr hnp
  have hd : 0<d := div_pos hL hsqrt
  have hsmall : d≤μ := by
    have H : L/μ ≤ Real.sqrt n := by
      apply (sq_le_sq₀ (by positivity) hsqrt.le).mp
      rw [hsq]; linarith
    have H' := (div_le_iff₀ hμ).mp H
    exact (div_le_iff₀ hsqrt).mpr (by linarith)
  have hb : 2*d*S≤A-R := by
    have H := mul_le_mul_of_nonneg_right hsmall (show 0≤2*S by positivity)
    have H' : μ*(2*S+1)=A-R := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hcell : d*gridHeight d*(n:ℝ)=R := by
    unfold gridHeight
    dsimp [d,R]
    field_simp
    nlinarith
  have hcount := family_grid_count hd q hdis
  change A-2*d*S ≤ _ at hcount
  have hcn : (n:ℝ) ≤ ((familyGrid d q).card:ℝ) := by
    apply (mul_le_mul_iff_left₀ (mul_pos hd (gridHeight_pos hd))).mp
    nlinarith [hcell,hcount,hb]
  have hcn' : n ≤ (familyGrid d q).card := by exact_mod_cast hcn
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin n) (s := familyGrid d q) (by simpa using hcn')
  let p : Fin n → Point := fun i => gridPoint d (e i)
  have hsep : ∀ i j : Fin n, j≠i → d≤dist (p i) (p j) := by
    intro i j hij
    apply grid_separated hd
    intro H
    exact hij.symm (e.injective H)
  refine ⟨p,?_,?_,d,hsep,?_⟩
  · intro i j H
    by_contra h
    have K := hsep i j (fun e => h e.symm)
    rw [H,dist_self] at K
    linarith
  · intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (he ⟨i,rfl⟩)
    apply hq j
    intro k
    exact (grid_mem_interior hd _ hj k).le
  · have H : Real.sqrt (n:ℝ)*d=L := by dsimp [d]; field_simp
    rw [H]
    change C-ε≤L
    dsimp [L]; linarith

end EFTNearest
