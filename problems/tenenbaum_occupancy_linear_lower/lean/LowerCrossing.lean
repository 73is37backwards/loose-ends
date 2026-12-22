module

public import problems.tenenbaum_occupancy_linear_lower.lean.LowerBad

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

theorem lower_bad_constant (C D:ℝ) (hC:0≤C) :
    ∃ L:ℝ,0≤L ∧ 2*(D+1)≤L ∧
      C*(1/(1-2/Real.exp 1))*Real.exp (D-L)*(1/(1-1/Real.exp 1))≤1/2 := by
  let K := C*(1/(1-2/Real.exp 1))*(1/(1-1/Real.exp 1))
  have h1 : 0<1-2/Real.exp 1 := sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two)
  have h2 : 0<1-1/Real.exp 1 := sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr (by linarith [Real.exp_one_gt_two]))
  have hK : 0≤K := by unfold K; positivity
  let L := max (max 0 (2*(D+1))) (D+Real.log (2*K+1))
  refine ⟨L,le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),?_⟩
  have hL : D+Real.log (2*K+1)≤L := le_max_right _ _
  have hx : 0<2*K+1 := by linarith
  have he : Real.exp (D-L)≤1/(2*K+1) := by
    calc
      _ ≤ Real.exp (-Real.log (2*K+1)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log hx,one_div]
  calc
    _ = K*Real.exp (D-L) := by unfold K; ring
    _ ≤ K*(1/(2*K+1)) := mul_le_mul_of_nonneg_left he hK
    _ ≤ 1/2 := by rw [mul_one_div]; apply (div_le_iff₀ hx).mpr; linarith

noncomputable def goodCross (X:Ω→ℕ→ℕ) (Y:Ω→ℕ→ℝ) (B L:ℝ) (N:ℕ) : Finset Ω := by
  classical
  exact univ.filter (fun ω=> ∃ j≤N,crossAt Y B ω j ∧
    ∀ i∈Icc 1 j,(X ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ))

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem crossAt_exists (Y:Ω→ℕ→ℝ) (B:ℝ) (ω:Ω) (N:ℕ) (h:B≤Y ω N) :
    ∃ j≤N,crossAt Y B ω j := by
  classical
  let P := fun j=> B≤Y ω j
  have hE : ∃ j, P j := ⟨N,h⟩
  refine ⟨Nat.find hE,Nat.find_min' hE h, Nat.find_spec hE,?_⟩
  intro l hl
  exact lt_of_not_ge (Nat.find_min hE hl)

theorem good_cross_mass (X:Ω→ℕ→ℕ) (Y:Ω→ℕ→ℝ) (B L:ℝ) (N:ℕ)
    (hbad:eventProb (badCross X Y B L N)≤1/2)
    (hterminal:eventProb (univ.filter (fun ω=>Y ω N<B))≤1/4) :
    eventProb (goodCross X Y B L N)≥1/4 := by
  classical
  let E := univ.filter (fun ω=>Y ω N<B)
  have hsub : univ \goodCross X Y B L N ⊆ badCross X Y B L N∪E := by
    intro ω hw
    by_cases h : Y ω N < B
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · obtain ⟨j,hj,hc⟩:=crossAt_exists Y B ω N (le_of_not_gt h)
      have hn := (mem_sdiff.mp hw).2
      have hh : ¬∀ i∈Icc 1 j,(X ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ) := by
        intro hall
        apply hn
        simp only [goodCross,mem_filter,mem_univ,true_and]
        exact ⟨j,hj,hc,hall⟩
      push Not at hh
      apply mem_union_left
      simp only [badCross,mem_filter,mem_univ,true_and]
      exact ⟨j,hj,hc,hh⟩
  have H := (eventProb_mono hsub).trans (eventProb_union_le _ _)
  rw [eventProb_compl] at H
  change _ ≤ _ + eventProb E at H
  linarith

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem good_cross_discounted (X:Ω→ℕ→ℕ) (ω:Ω) (L:ℝ) (hL:0≤L)
    (j:ℕ) (hgood:∀ i∈Icc 1 j,(X ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ)) :
    (∑ i∈Icc 1 j,Real.exp (i:ℝ)*X ω i)/Real.exp (j:ℝ) ≤
      L/(1-Real.exp (-(1:ℝ)/2)) := by
  let I := Icc 1 j
  let K := I.image (fun i=>j-i)
  have hinj : Set.InjOn (fun i:ℕ=>j-i) (↑I:Set ℕ) := by
    intro i hi l hl he
    have H := (mem_Icc.mp hi).2
    have H' := (mem_Icc.mp hl).2
    dsimp at he
    omega
  have hρ : Real.exp (-(1:ℝ)/2)<1 := by
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  rw [sum_div]
  calc
    _ ≤ ∑ i∈I,L*(Real.exp (-(1:ℝ)/2))^(j-i) := by
      apply sum_le_sum
      intro i hi
      have hji := (mem_Icc.mp hi).2
      have hh := hgood i hi
      have hcast : ((j-i:ℕ):ℝ)=(j:ℝ)-(i:ℝ) := Nat.cast_sub hji
      calc
        _ ≤ Real.exp (i:ℝ)*(L*Real.exp ((j-i:ℕ)/2:ℝ))/Real.exp (j:ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = L*(Real.exp (-(1:ℝ)/2))^(j-i) := by
          rw [←Real.exp_nat_mul]
          calc
            _ = L*(Real.exp ((j-i:ℕ)/2:ℝ)*Real.exp (i:ℝ)/Real.exp (j:ℝ)) := by ring
            _ = _ := by
              rw [←Real.exp_add,←Real.exp_sub]
              congr 2
              rw [hcast]
              ring
    _ = L*(∑ k∈K,(Real.exp (-(1:ℝ)/2))^k) := by
      rw [mul_sum]
      symm
      exact sum_image hinj
    _ ≤ _ := by
      calc
        L*(∑ k∈K,(Real.exp (-(1:ℝ)/2))^k) ≤ L*(1/(1-Real.exp (-(1:ℝ)/2))) := by
          apply mul_le_mul_of_nonneg_left _ hL
          simpa using finite_geometric_tail K 0 _
            (Real.exp_nonneg _) hρ (fun k _=>Nat.zero_le k)
        _ = _ := by ring

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem good_cross_controls (X:Ω→ℕ→ℕ) (Y S:Ω→ℕ→ℝ)
    (B a L C0:ℝ) (hL:0≤L) (ha:0≤a) (hC0:0≤C0)
    (ω:Ω) (j:ℕ) (hj:0<j)
    (hc:crossAt Y B ω j)
    (hgood:∀ i∈Icc 1 j,(X ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ))
    (hY:Y ω j=Y ω (j-1)+a*X ω j-1)
    (hS:S ω j≤ C0+(∑ i∈Icc 1 j, Real.exp (i:ℝ)*X ω i)) :
    Y ω j≤B+a*L ∧
    S ω j/Real.exp (j:ℝ)≤C0+L/(1-Real.exp (-(1:ℝ)/2)) := by
  have h0 := hc.2 (j-1) (by omega)
  have H := hgood j (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  simp at H
  constructor
  · have hmul := mul_le_mul_of_nonneg_left H ha
    linarith
  · have he : (1:ℝ)≤Real.exp (j:ℝ) := by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (Nat.cast_nonneg _)
    have H' := good_cross_discounted X ω L hL j hgood
    calc
      _ ≤ (C0+∑ i∈Icc 1 j,Real.exp (i:ℝ)*X ω i)/Real.exp (j:ℝ) :=
        div_le_div_of_nonneg_right hS (Real.exp_nonneg _)
      _ = C0/Real.exp (j:ℝ)+(∑ i∈Icc 1 j,Real.exp (i:ℝ)*X ω i)/Real.exp (j:ℝ) := add_div ..
      _ ≤ _ := add_le_add ((div_le_iff₀ (Real.exp_pos _)).mpr (by nlinarith)) H'

#print axioms lower_bad_constant
#print axioms good_cross_mass
#print axioms good_cross_controls
end
end Occupancy

