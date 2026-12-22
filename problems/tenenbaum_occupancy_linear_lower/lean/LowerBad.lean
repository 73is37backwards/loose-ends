module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.Chernoff
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

def band (Y : Ω→ℕ→ℝ) (B a : ℝ) (r j : ℕ) : Finset Ω :=
  univ.filter (fun ω => B-a*r ≤ Y ω j ∧ Y ω j ≤ B)

def crossAt (Y : Ω→ℕ→ℝ) (B:ℝ) (ω:Ω) (j:ℕ) : Prop :=
  B ≤ Y ω j ∧ ∀ l<j, Y ω l < B

noncomputable def badCross (X : Ω→ℕ→ℕ) (Y : Ω→ℕ→ℝ) (B L:ℝ) (N:ℕ) : Finset Ω := by
  classical
  exact univ.filter (fun ω => ∃ j≤N, crossAt Y B ω j ∧
    ∃ i ∈ Icc 1 j, L*Real.exp ((j-i:ℕ)/2:ℝ) < X ω i)

def historyCount (X:Ω→ℕ→ℕ) (ω:Ω) (j k:ℕ) : ℕ :=
  ∑ l ∈ Icc (j+1) (j+1+k), X ω l

def crossPiece (X:Ω→ℕ→ℕ) (Y:Ω→ℕ→ℝ) (B a L:ℝ) (N j k r:ℕ) : Finset Ω :=
  if j+1+k≤N then
    (band Y B a r j).filter (fun ω =>
      L*Real.exp ((k:ℝ)/2)< X ω (j+1) ∧ historyCount X ω j k=r)
  else ∅

theorem geometric_weight_bound (a:ℝ) (_ha0:0≤a) (ha1:a≤1) (M:ℕ) :
    (∑ r∈range (M+1), (1+a*r)*Real.exp (-(r:ℝ))) ≤ 1/(1-2/Real.exp 1) := by
  have hp : ∀ r:ℕ, r+1≤2^r := by
    intro r
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [pow_succ]
      omega
  calc
    _ ≤ ∑ r∈range (M+1),(2/Real.exp 1:ℝ)^r := by
      apply sum_le_sum
      intro r _
      have hN : (r:ℝ)+1≤(2:ℝ)^r := by exact_mod_cast hp r
      have h : 1+a*r≤(2:ℝ)^r := by nlinarith
      calc
        _ ≤ (2:ℝ)^r*Real.exp (-(r:ℝ)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
        _ = _ := by
          rw [div_pow,←Real.exp_nat_mul,mul_one,div_eq_mul_inv,Real.exp_neg]
    _ ≤ _ := by
      simpa using (finite_geometric_tail (range (M+1)) 0
        (2/Real.exp 1) (by positivity) ((div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two)
        (fun r _=>Nat.zero_le r))

omit [Nonempty Ω] in
theorem crossing_piece_cover (X : Ω→ℕ→ℕ) (Y : Ω→ℕ→ℝ)
    (B a L:ℝ)(N M:ℕ) (_ha:0≤a)
    (hpath:∀ ω j k,j+1+k≤N →
      Y ω (j+1+k)=Y ω j+a*historyCount X ω j k-(k+1:ℕ))
    (hM:∀ ω j k,j+1+k≤N → historyCount X ω j k≤M) :
    badCross X Y B L N ⊆
      (range (N+1)).biUnion (fun k=>(range (M+1)).biUnion (fun r=>
        (range (N+1)).biUnion (fun j=>crossPiece X Y B a L N j k r))) := by
  classical
  intro ω hω
  have hw : ∃ j≤N, crossAt Y B ω j ∧ ∃ i∈Icc 1 j, L*Real.exp ((j-i:ℕ)/2:ℝ)<X ω i := by
    simpa [badCross] using hω
  obtain ⟨j,hj,hcross,i,hi,hbad⟩:=hw
  obtain ⟨hi1,hij⟩ := mem_Icc.mp hi
  let k := j-i
  let u := i-1
  have he : u+1+k=j := by dsimp [u,k]; omega
  have hu : u<j := by dsimp [u]; omega
  have hx : u+1=i := by dsimp [u]; omega
  let r := historyCount X ω u k
  have hp := hpath ω u k (he ▸ hj)
  rw [he] at hp
  have hYlt := hcross.2 u hu
  have hYge : B-a*r ≤ Y ω u := by
    have H := hcross.1
    have hk : (0:ℝ)≤(k+1:ℕ) := by positivity
    change Y ω j=Y ω u+a*r-(k+1:ℕ) at hp
    linarith
  apply mem_biUnion.mpr
  refine ⟨k,mem_range.mpr (by dsimp [k]; omega),?_⟩
  apply mem_biUnion.mpr
  refine ⟨r,mem_range.mpr (Nat.lt_succ_of_le (hM ω u k (he ▸ hj))),?_⟩
  apply mem_biUnion.mpr
  refine ⟨u,mem_range.mpr (by omega),?_⟩
  simp only [crossPiece,he,hj,ite_true,mem_filter,band,mem_univ,true_and]
  exact ⟨⟨hYge,hYlt.le⟩,by simpa [k,hx] using hbad,rfl⟩

theorem crossing_bad_bound (X : Ω→ℕ→ℕ) (Y : Ω→ℕ→ℝ)
    (B a L C D:ℝ)(N M:ℕ) (ha:0≤a) (ha1:a≤1) (hC:0≤C)
    (hL0:0≤L) (hL:2*(D+1)≤L) (hpath:∀ ω j k,j+1+k≤N →
      Y ω (j+1+k)=Y ω j+a*historyCount X ω j k-(k+1:ℕ))
    (hM:∀ ω j k,j+1+k≤N → historyCount X ω j k≤M)
    (hpotential:∀ r:ℕ, (∑ j∈range (N+1),eventProb (band Y B a r j))≤C*(1+a*r))
    (hjoint:∀ j k r:ℕ,j+1+k≤N →
      eventProb (crossPiece X Y B a L N j k r) ≤
        Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)-(r:ℝ))*eventProb (band Y B a r j)) :
    eventProb (badCross X Y B L N) ≤
      C*(1/(1-2/Real.exp 1))*Real.exp (D-L)*(1/(1-1/Real.exp 1)) := by
  have hcover := crossing_piece_cover X Y B a L N M ha hpath hM
  apply (eventProb_mono hcover).trans
  apply (prob_biUnion_le _ _).trans
  have hb (j k r:ℕ) : eventProb (crossPiece X Y B a L N j k r) ≤
      Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)-(r:ℝ))*eventProb (band Y B a r j) := by
    by_cases h : j+1+k≤N
    · exact hjoint j k r h
    · simp [crossPiece,h,eventProb]
      positivity
  have hmain : (∑ k∈range (N+1), eventProb ((range (M+1)).biUnion fun r=>
      (range (N+1)).biUnion fun j=>crossPiece X Y B a L N j k r)) ≤
      ∑ k∈range (N+1),∑ r∈range (M+1),
        Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)-(r:ℝ))*(C*(1+a*r)) := by
    apply sum_le_sum
    intro k _
    apply (prob_biUnion_le _ _).trans
    apply sum_le_sum
    intro r _
    apply (prob_biUnion_le _ _).trans
    apply (sum_le_sum (fun j _=>hb j k r)).trans
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hpotential r) (Real.exp_nonneg _)
  apply hmain.trans
  have h1 : (0:ℝ)<1-2/Real.exp 1 := sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two)
  have h2 : (0:ℝ)<1-1/Real.exp 1 := sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr (by linarith [Real.exp_one_gt_two]))
  have hK (k:ℕ) : Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)) ≤
      Real.exp (D-L)*Real.exp (-(k:ℝ)) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have HH := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((k:ℝ)/2)) hL0
    nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg k)]
  calc
    _ ≤ ∑ k∈range (N+1), Real.exp (D-L)*Real.exp (-(k:ℝ))*(C*(1/(1-2/Real.exp 1))) := by
      apply sum_le_sum
      intro k _
      calc
        _ = Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2))*C*
          (∑ r∈range (M+1),(1+a*r)*Real.exp (-(r:ℝ))) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro r _
            rw [sub_eq_add_neg,Real.exp_add]
            ring
        _ ≤ Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2))*C*(1/(1-2/Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (geometric_weight_bound a ha ha1 M) (by positivity)
        _ = Real.exp (D*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2))*(C*(1/(1-2/Real.exp 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hK k) (by positivity)
    _ = (C*(1/(1-2/Real.exp 1))*Real.exp (D-L))*(∑ k∈range (N+1),(1/Real.exp 1:ℝ)^k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      have he : (1/Real.exp 1:ℝ)^k = Real.exp (-(k:ℝ)) := by
        rw [div_pow,one_pow,←Real.exp_nat_mul,mul_one,Real.exp_neg,one_div]
      rw [he]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using finite_geometric_tail (range (N+1)) 0
        (1/Real.exp 1) (by positivity) ((div_lt_one (Real.exp_pos _)).mpr (by linarith [Real.exp_one_gt_two]))
        (fun k _=>Nat.zero_le k)

#print axioms crossing_bad_bound
end
end Occupancy

