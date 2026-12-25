module

public import problems.erdos_0610.lean.GlobalBase

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The conditioned local estimate supplied by the encoding lemma. -/
def LocalEstimate (G : SimpleGraph V) (t L : ℕ) : Prop :=
    ∀ v W, W∈outsideFamily G v →
      (∑ A∈fiberFamily G v W, (A.card:ℝ)*weight G (2*t+1) (localFactor G (2*t+1) W) A) <
      (t:ℝ)*(∑ A∈fiberFamily G v W, weight G (2*t+1) (localFactor G (2*t+1) W) A) →
      (∑ A∈fiberFamily G v W, weight G (2*t+1) (localFactor G (2*t+1) W) A) ≤
      (paramC t L:ℝ)*(∑ A∈safeFamily G (hood G v) (fiberFamily G v W), weight G (2*t+1) (localFactor G (2*t+1) W) A*(1/(2*t+1))^(2*A.card))

/-- The local occupancy inequality multiplied by the exact unnormalized mass
    of the exterior fiber. Both cases use only finite real sums. -/
theorem weighted_local_occupancy (G : SimpleGraph V) (t L d : ℕ)
    (_ht : 0<t) (hd : t*paramC t L≤d) (hlocal : LocalEstimate G t L) (v : V) {W : Finset V}
    (hW : W∈outsideFamily G v) :
    (t:ℝ)/2*(∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),globalWeight G (2*t+1) X) ≤
    ∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),
      globalWeight G (2*t+1) X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ)) := by
  classical
  let D : ℝ := 2*t+1
  let F := fiberFamily G v W
  let S := safeFamily G (hood G v) F
  let w := weight G D (localFactor G D W)
  let q := fun A : Finset V => (1/D)^(2*A.card)
  let Z0 := ∑ A∈F, w A
  let Z1 := ∑ A∈S, w A*q A
  let M0 := ∑ A∈F, (A.card:ℝ)*w A
  let M1 := ∑ A∈S, (A.card:ℝ)*w A*q A
  have hD : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hp (A : Finset V) : 0≤w A := (weight_pos G D (by linarith) _ (fun x=>(localFactor_pos_le_one G D hD W x).1) A).le
  have hq (A : Finset V) : 0≤q A ∧ q A≤1 := ⟨by dsimp [q]; positivity,pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr hD)⟩
  have hZ1 : 0≤Z1 := sum_nonneg (fun A _=>mul_nonneg (hp A) (hq A).1)
  have hM1 : 0≤M1 := sum_nonneg (fun A _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp A)) (hq A).1)
  have hs : S⊆F := fun _ h=>(mem_safeFamily.mp h).1
  have hZ : Z1≤Z0 := by
    calc
      Z1 ≤ ∑ A∈S, w A := sum_le_sum (fun A _=>mul_le_of_le_one_right (hp A) (hq A).2)
      _ ≤ Z0 := sum_le_sum_of_subset_of_nonneg hs (fun A _ _=>hp A)
  have hM0 : 0≤M0 := sum_nonneg (fun A _=>mul_nonneg (Nat.cast_nonneg _) (hp A))
  have hloc : (t:ℝ)/2*(Z0+Z1)≤(d:ℝ)*Z1+M0+M1 := by
    by_cases h : M0<(t:ℝ)*Z0
    · have hsmall : Z0≤(paramC t L:ℝ)*Z1 := hlocal v W hW h
      have hd' : (t:ℝ)*(paramC t L:ℝ)≤d := by exact_mod_cast hd
      have H := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg t)
      have H' := mul_le_mul_of_nonneg_right hd' hZ1
      have K : (t:ℝ)*Z0≤(d:ℝ)*Z1 := by calc
        _ ≤ (t:ℝ)*((paramC t L:ℝ)*Z1) := H
        _ = ((t:ℝ)*(paramC t L:ℝ))*Z1 := by ring
        _ ≤ _ := H'
      nlinarith [mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg t)]
    · have H : (t:ℝ)*Z0≤M0 := le_of_not_gt h
      nlinarith [mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg t),mul_nonneg (Nat.cast_nonneg d) hZ1]
  have hw : 0≤globalWeight G D W := (weight_pos G D (by linarith) _ (fun _=>zero_lt_one) W).le
  have H0 := weighted_fiber G v D (mem_outsideFamily.mp hW).1 (fun _=>1) (fun _=>1)
  have H1 := weighted_fiber G v D (mem_outsideFamily.mp hW).1 (fun A=>(A.card:ℝ)) (fun A=>(d:ℝ)+A.card)
  change (t:ℝ)/2*(∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),globalWeight G D X) ≤ _
  have h0 : (∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),globalWeight G D X)=globalWeight G D W*(Z0+Z1) := by
    simpa [Z0,Z1,F,S,w,q] using H0
  have hsum : (∑ A∈S, w A*q A*((d:ℝ)+A.card))=(d:ℝ)*Z1+M1 := by
    unfold Z1 M1
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro A _; ring
  have hM0eq : (∑ A∈F, w A*(A.card:ℝ))=M0 := by
    unfold M0; exact sum_congr rfl (fun A _=>mul_comm _ _)
  have h1 : (∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),
    globalWeight G D X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ))) =
    globalWeight G D W*((d:ℝ)*Z1+M0+M1) := by
    have Eq : (∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),
      globalWeight G D X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ))) =
      ∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),
        globalWeight G D X*(if v∈X then (d:ℝ)+(neighbors G X v).card else (neighbors G X v).card) := by
      apply sum_congr rfl
      intro X _; split_ifs <;> simp
    rw [Eq,H1]
    change globalWeight G D W*((∑ A∈F,w A*(A.card:ℝ))+(∑ A∈S,w A*q A*((d:ℝ)+A.card)))=_
    rw [hsum,hM0eq]; ring
  change (t:ℝ)/2*(∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),globalWeight G D X) ≤
    ∑ X∈(globalFamily G).filter (fun X=>extOf G v X=W),globalWeight G D X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ))
  rw [h0,h1]
  calc
    _ = globalWeight G D W*((t:ℝ)/2*(Z0+Z1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hloc hw

/-- Summation over all exterior fibers is a genuine partition of the safe family. -/
theorem weighted_vertex_occupancy (G : SimpleGraph V) (t L d : ℕ)
    (ht : 0<t) (hd : t*paramC t L≤d) (hlocal : LocalEstimate G t L) (v : V) :
    (t:ℝ)/2*(∑ X∈globalFamily G,globalWeight G (2*t+1) X) ≤
    ∑ X∈globalFamily G,globalWeight G (2*t+1) X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ)) := by
  classical
  have H := sum_le_sum (s:=outsideFamily G v) (fun W hW=>weighted_local_occupancy G t L d ht hd hlocal v hW)
  rw [←mul_sum] at H
  rw [sum_fiberwise_of_maps_to (fun X hX=>extOf_mem G v hX),sum_fiberwise_of_maps_to (fun X hX=>extOf_mem G v hX)] at H
  exact H

omit [DecidableEq V] in
/-- Double counting selected neighbors: the total equals the degrees of the
    selected vertices. -/
theorem neighbor_sum_card (G : SimpleGraph V) (X : Finset V) :
    (∑ v:V,(neighbors G X v).card)=∑ x∈X,(hood G x).card := by
  classical
  simp only [neighbors,hood,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro v _
  rw [G.adj_comm]

omit [DecidableEq V] in
theorem neighbor_sum_le (G : SimpleGraph V) (X : Finset V) (d : ℕ) (hdeg : ∀ v,(hood G v).card≤d) :
    (∑ v:V,((neighbors G X v).card:ℝ))≤(d:ℝ)*X.card := by
  exact_mod_cast (show (∑ v:V,(neighbors G X v).card)≤d*X.card from by
    rw [neighbor_sum_card G X]
    calc
      _ ≤ ∑ _x∈X,d := sum_le_sum (fun x _=>hdeg x)
      _ = _ := by simp [Nat.mul_comm])

theorem selected_sum_card (X : Finset V) (d : ℝ) :
    (∑ v:V,if v∈X then d else 0) = d*X.card := by
  classical
  rw [sum_ite_mem (univ:Finset V) X]
  simp [mul_comm]

/-- The exact parameter theorem, derived from the verified local estimate. -/
theorem global_param_of_local (G : SimpleGraph V) (t L d : ℕ)
    (ht : 0<t) (hd : t*paramC t L≤d) (hdpos : 0<d)
    (hdeg : ∀ v,(hood G v).card≤d) (hlocal : LocalEstimate G t L) :
    ∃ X : Finset V, SafeGlobal G X ∧ (Fintype.card V:ℝ)*(t:ℝ)/(4*d)≤X.card := by
  classical
  let D : ℝ := 2*t+1
  let w := globalWeight G D
  let F := globalFamily G
  let Z := ∑ X∈F,w X
  let Q := ∑ X∈F,w X*(X.card:ℝ)
  have hp (X : Finset V) : 0 < w X := weight_pos G D (by dsimp [D]; positivity) _ (fun _=>zero_lt_one) _
  have hne : F.Nonempty := ⟨∅,mem_globalFamily.mpr (safeGlobal_empty G)⟩
  have hZ : 0<Z := sum_pos (fun X _=>hp X) hne
  have H := sum_le_sum (s:=(univ:Finset V)) (fun v _=>weighted_vertex_occupancy G t L d ht hd hlocal v)
  change (∑ _v:V, (t:ℝ)/2*Z) ≤ ∑ v:V,∑ X∈F,w X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ)) at H
  rw [sum_const,sum_comm] at H
  simp only [card_univ,nsmul_eq_mul] at H
  have I : (Fintype.card V:ℝ)*((t:ℝ)/2)*Z≤(2*(d:ℝ))*Q := by
    calc
      _ = (Fintype.card V:ℝ)*((t:ℝ)/2*Z) := by ring
      _ ≤ ∑ X∈F,∑ v:V,w X*((if v∈X then (d:ℝ) else 0)+((neighbors G X v).card:ℝ)) := H
      _ ≤ ∑ X∈F,w X*(2*(d:ℝ)*(X.card:ℝ)) := by
        apply sum_le_sum
        intro X _
        rw [←mul_sum,sum_add_distrib,selected_sum_card]
        exact mul_le_mul_of_nonneg_left (by linarith [neighbor_sum_le G X d hdeg]) (hp X).le
      _ = _ := by
        unfold Q
        rw [mul_sum]
        exact sum_congr rfl (fun X _=>by ring)
  obtain ⟨X,hX,hmax⟩ := exists_max_image F Finset.card hne
  have hQ : Q≤Z*(X.card:ℝ) := by
    unfold Q Z
    rw [sum_mul]
    exact sum_le_sum (fun Y hY=>mul_le_mul_of_nonneg_left (by exact_mod_cast hmax Y hY) (hp Y).le)
  have J : ((Fintype.card V:ℝ)*((t:ℝ)/2))*Z ≤ (2*(d:ℝ)*(X.card:ℝ))*Z := by
    calc
      _ ≤ (2*(d:ℝ))*Q := I
      _ ≤ (2*(d:ℝ))*(Z*(X.card:ℝ)) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have K := (mul_le_mul_iff_left₀ hZ).mp J
  refine ⟨X,mem_globalFamily.mp hX,?_⟩
  apply (div_le_iff₀ (show 0<(4:ℝ)*d by positivity)).2
  nlinarith only [K]

end Clique610
