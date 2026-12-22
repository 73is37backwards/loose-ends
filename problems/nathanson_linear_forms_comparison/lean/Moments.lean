module

public import problems.nathanson_linear_forms_comparison.lean.Overlap
public import problems.nathanson_linear_forms_comparison.lean.Coverage
public import problems.nathanson_linear_forms_comparison.lean.FieldCount

@[expose] public section

open Finset Function
namespace NathansonComparison
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem avoidingEdges_eq {h : ℕ} (u : Fin h → K) (y : K) (U : Finset K) :
    avoidingEdges u y U =
      (((affineSolutions (fun _ : Unit => u) (fun _ => y)).filter
        (fun x => Function.Injective x ∧ ∀ i, x i ∉ U)).image
        (fun x => (univ : Finset (Fin h)).image x)) := by
  classical
  ext S
  simp only [avoidingEdges,mem_filter,mem_edges,mem_image,mem_affineSolutions,
    forall_const]
  constructor
  · rintro ⟨⟨x,hx,_,hy,rfl⟩,hd⟩
    refine ⟨x,⟨hy,hx,?_⟩,rfl⟩
    intro i hi
    exact (disjoint_left.mp hd) (mem_image_of_mem x (mem_univ i)) hi
  · rintro ⟨x,⟨hy,hx,ha⟩,rfl⟩
    refine ⟨⟨x,hx,fun _ => mem_univ _,hy,rfl⟩,disjoint_left.mpr ?_⟩
    intro z hz hU
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ha i hU

theorem avoiding_card {h : ℕ} (u : Fin h → K) (y : K) (U : Finset K)
    {S : Finset K} (hS : S ∈ avoidingEdges u y U) : S.card = h :=
  edge_card (mem_filter.mp hS).1

theorem avoiding_card_upper {h : ℕ} (hh : 1 ≤ h) (u : Fin h → K)
    (hu : ∀ i,u i ≠ 0) (y : K) (U : Finset K) :
    (avoidingEdges u y U).card ≤ Fintype.card K ^ (h-1) := by
  classical
  rw [avoidingEdges_eq]
  refine (card_image_le.trans (card_filter_le _ _)).trans ?_
  simpa using (single_count u ⟨0,by omega⟩ y (hu ⟨0,by omega⟩)).le

theorem avoiding_mean_bounds {h : ℕ} (hh : 3 ≤ h) (u : Fin h → K)
    (hu : ∀ i,u i ≠ 0) (y : K) (U : Finset K) (q : ℝ) (hq : 0 ≤ q)
    (hl : (Fintype.card K : ℝ)^(h-1)/2 ≥
      ((h*h+h*U.card)*Fintype.card K^(h-2) : ℕ))
    (hql : 1/(2:ℝ)^h ≤ (Fintype.card K : ℝ)^(h-1)*q^h)
    (hqu : (Fintype.card K : ℝ)^(h-1)*q^h ≤ 1) :
    1/((2:ℝ)^(h+1)*(h.factorial:ℝ)) ≤ ∑ S ∈ avoidingEdges u y U,q^S.card ∧
      ∑ S ∈ avoidingEdges u y U,q^S.card ≤ 1 := by
  classical
  let H := avoidingEdges u y U
  have he : (∑ S ∈ H,q^S.card) = (H.card:ℝ)*q^h := by
    calc
      _ = ∑ _S ∈ H,q^h := sum_congr rfl fun S hS => by rw [avoiding_card u y U hS]
      _ = _ := by simp
  change _ ≤ (∑ S ∈ H,q^S.card) ∧ (∑ S ∈ H,q^S.card) ≤ _
  rw [he]
  have hcard := avoiding_card_upper (by omega) u hu y U
  have hb : Fintype.card K^(h-1) - (h*h+h*U.card)*Fintype.card K^(h-2) ≤
      h.factorial * H.card := by
    dsimp [H]
    rw [avoidingEdges_eq]
    convert edge_lower_bound hh u hu y U using 1
    congr 1
    congr 1
    ext S
    simp only [mem_image,mem_filter,mem_affineSolutions,Finset.ext_iff]
  have hn : (h*h+h*U.card)*Fintype.card K^(h-2) ≤ Fintype.card K^(h-1) := by
    have ht : (Fintype.card K : ℝ)^(h-1)/2 ≤ (Fintype.card K : ℝ)^(h-1) := by
      have := pow_nonneg (Nat.cast_nonneg (Fintype.card K) : (0:ℝ) ≤ _) (h-1)
      linarith
    have hh := hl.trans ht
    exact_mod_cast hh
  have hc : (Fintype.card K : ℝ)^(h-1)/2 ≤ (h.factorial:ℝ)*(H.card:ℝ) := by
    have hh' : ((Fintype.card K^(h-1) - (h*h+h*U.card)*Fintype.card K^(h-2) : ℕ):ℝ)
        ≤ ((h.factorial * H.card : ℕ):ℝ) := by exact_mod_cast hb
    push_cast [Nat.cast_sub hn] at hh' hl ⊢
    linarith
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hq h)
    have hpos : (0:ℝ)<h.factorial := by exact_mod_cast Nat.factorial_pos h
    have h2 : (0:ℝ)<2^h := by positivity
    rw [pow_succ]
    apply (div_le_iff₀ (by positivity)).2
    have h' := (div_le_iff₀ h2).mp hql
    nlinarith
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hq h)).trans hqu

variable {V : Type*} [DecidableEq V]

/-- Every pair of edges of cardinality h contributes by its intersection size. -/
theorem moment_partition (H : Finset (Finset V)) {h : ℕ}
    (hc : ∀ S∈H,S.card=h) (q : ℝ) :
    (∑ S∈H,∑ T∈H,q^(S∪T).card) =
      ∑ s∈range (h+1), ((((H ×ˢ H).filter fun ST => (ST.1∩ST.2).card=s).card : ℝ) *
        q^(2*h-s)) := by
  classical
  let P := H ×ˢ H
  let f : Finset V × Finset V → ℕ := fun ST => (ST.1∩ST.2).card
  have hm : ∀ ST∈P,f ST ∈ range (h+1) := by
    intro ST hST
    have hle := card_le_card (inter_subset_left : ST.1∩ST.2 ⊆ ST.1)
    rw [hc _ (mem_product.mp hST).1] at hle
    change (ST.1∩ST.2).card ∈ range (h+1)
    exact mem_range.mpr (by omega)
  calc
    (∑ S∈H,∑ T∈H,q^(S∪T).card) =
        ∑ ST∈P,q^(ST.1∪ST.2).card := by
      exact (sum_product H H (fun ST : Finset V × Finset V => q^(ST.1∪ST.2).card)).symm
    _ = _ := ?_
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro s hs
  calc
    _ = ∑ _ST∈P.filter (fun ST => f ST=s),q^(2*h-s) := by
      apply sum_congr rfl
      intro ST hST
      obtain ⟨hP,hf⟩ := mem_filter.mp hST
      have hh := card_union_add_card_inter ST.1 ST.2
      rw [hc _ (mem_product.mp hP).1,hc _ (mem_product.mp hP).2] at hh
      change (ST.1∩ST.2).card=s at hf
      rw [hf] at hh
      congr 1
      omega
    _ = _ := by simp [P,f]

theorem moment_second_bound (H : Finset (Finset V)) {h : ℕ}
    (hh : 1≤h) (hc : ∀ S∈H,S.card=h) (q : ℝ) (hq : 0≤q)
    (hmean : (H.card:ℝ)*q^h ≤ 1)
    (F : ℕ→ℝ) (hF : ∀ s,0<s → s<h →
      (((H ×ˢ H).filter fun ST => (ST.1∩ST.2).card=s).card : ℝ) *
        q^(2*h-s) ≤ F s)
    (hsum : ∑ s∈Ioo 0 h,F s ≤ 1) :
    (∑ S∈H,∑ T∈H,q^(S∪T).card) ≤ 3 := by
  classical
  let P := H ×ˢ H
  let G := fun s : ℕ => (((P.filter fun ST => (ST.1∩ST.2).card=s).card : ℝ) *
        q^(2*h-s))
  have h0 : G 0 ≤ 1 := by
    have he : (P.filter fun ST => (ST.1∩ST.2).card=0).card ≤ H.card^2 := by
      simpa [P,pow_two] using (card_filter_le P (fun ST => (ST.1∩ST.2).card=0))
    have h' := mul_le_mul_of_nonneg_right (by exact_mod_cast he :
      (((P.filter fun ST => (ST.1∩ST.2).card=0).card : ℝ)) ≤ (H.card:ℝ)^2) (pow_nonneg hq (2*h))
    have hm : 0 ≤ (H.card:ℝ)*q^h := by positivity
    simpa [G,pow_mul,mul_pow, mul_comm 2 h] using h'.trans (show (H.card:ℝ)^2*q^(2*h) ≤ 1 by
      rw [mul_comm 2 h,pow_mul,← mul_pow]
      nlinarith)
  have he : ((P.filter fun ST => (ST.1∩ST.2).card=h).card) ≤ H.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro ST hST
      exact (mem_product.mp (mem_filter.mp hST).1).1
    · intro S hS T hT hEq
      have hd : ∀ ST∈P.filter (fun ST => (ST.1∩ST.2).card=h),ST.1=ST.2 := by
        intro ST hST
        obtain ⟨hP,hs⟩ := mem_filter.mp hST
        have h1 := hc _ (mem_product.mp hP).1
        have h2 := hc _ (mem_product.mp hP).2
        have e1 : ST.1∩ST.2 = ST.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
        have e2 : ST.1∩ST.2 = ST.2 := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact e1.symm.trans e2
      exact Prod.ext hEq ((hd _ hS).symm.trans (hEq.trans (hd _ hT)))
  have hh' : G h ≤ 1 := by
    have ee : 2*h-h=h := by omega
    unfold G
    rw [ee]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (pow_nonneg hq h)).trans hmean
  rw [moment_partition H hc q]
  change ∑ s∈range (h+1),G s ≤ _
  have hr : range (h+1) = insert 0 (insert h (Ioo 0 h)) := by
    ext s
    simp
    omega
  rw [hr,sum_insert (by simp; omega),sum_insert (by simp)]
  have hm : ∑ s∈Ioo 0 h,G s ≤ ∑ s∈Ioo 0 h,F s := by
    apply sum_le_sum
    intro s hs
    exact hF s (mem_Ioo.mp hs).1 (mem_Ioo.mp hs).2
  linarith


/-- The two moments for the avoiding edge family under the explicit numeric overlap bound. -/
theorem avoiding_second_bound {h : ℕ} (hh : 3≤h) (u : Fin h→K)
    (hu : ∀ i,u i≠0) (y : K) (U : Finset K) (q : ℝ) (hq : 0≤q)
    (hqu : (Fintype.card K:ℝ)^(h-1)*q^h≤1)
    (hsum : ∑ s∈Ioo 0 h, (((2*h:ℕ)^(2*h)*(Fintype.card K)^(2*h-s-2):ℕ):ℝ)*
        q^(2*h-s) ≤ 1) :
    (∑ S∈avoidingEdges u y U,∑ T∈avoidingEdges u y U,q^(S∪T).card)≤3 := by
  classical
  let H := avoidingEdges u y U
  have hc : ∀ S∈H,S.card=h := fun S hs => avoiding_card u y U hs
  have hm := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast avoiding_card_upper (by omega) u hu y U :
      (H.card:ℝ) ≤ (Fintype.card K:ℝ)^(h-1)) (pow_nonneg hq h)).trans hqu
  refine moment_second_bound H (by omega) hc q hq hm _ ?_ hsum
  intro s hs hsh
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
  have hc : ((H ×ˢ H).filter fun ST => (ST.1∩ST.2).card=s).card ≤
        (((edges u y univ) ×ˢ (edges u y univ)).filter fun ST => (ST.1∩ST.2).card=s).card := by
    apply card_le_card
    intro ST hST
    obtain ⟨hp,he⟩ := mem_filter.mp hST
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1⟩,he⟩
  exact_mod_cast hc.trans (overlap_support_bound u hu y univ hsh)

#print axioms avoiding_second_bound

#print axioms avoiding_mean_bounds
#print axioms moment_second_bound
end
end NathansonComparison

