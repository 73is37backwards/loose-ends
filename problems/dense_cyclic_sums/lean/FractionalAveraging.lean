module
public import problems.dense_cyclic_sums.lean.FractionalCover

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset
open scoped BigOperators

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [Fintype G] [AddCommGroup G]

omit [Fintype G] [AddCommGroup G] in
theorem FractionalMatching_edge_le_one {H : Finset (Edge G C)} {w : Edge G C → ℝ}
    (hw : IsFractionalMatching H w) (e : Edge G C) : w e ≤ 1 := by
  by_cases he : e ∈ H
  · have hm : e ∈ H.filter (fun e' => e'.1=e.1) := Finset.mem_filter.mpr ⟨he,rfl⟩
    exact (Finset.single_le_sum (fun e' _ => hw.nonneg e') hm).trans (hw.capX e.1)
  · rw [hw.zero_off e he]
    norm_num

omit [Fintype G] [AddCommGroup G] [DecidableEq G] [DecidableEq C] in
private theorem sum_filter_extend {A B : Finset (Edge G C)} (hAB : A ⊆ B)
    {w : Edge G C → ℝ} (hz : ∀ e ∉ A, w e=0)
    (p : Edge G C → Prop) [DecidablePred p] :
    (∑ e ∈ B.filter p, w e) = ∑ e ∈ A.filter p, w e := by
  symm
  apply Finset.sum_subset
  · intro e he
    exact Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
  · intro e he hn
    exact hz e (fun ha => hn (Finset.mem_filter.mpr ⟨ha,(Finset.mem_filter.mp he).2⟩))

omit [Fintype G] [AddCommGroup G] in
theorem FractionalMatching_extend {H L : Finset (Edge G C)} {w : Edge G C → ℝ}
    (hw : IsFractionalMatching H w) (hHL : H ⊆ L) :
    IsFractionalMatching L w ∧ totalWeight L w = totalWeight H w := by
  refine ⟨⟨hw.nonneg, fun e he => hw.zero_off e (fun hh => he (hHL hh)), ?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold degreeX
    rw [sum_filter_extend hHL hw.zero_off]
    exact hw.capX x
  · intro y
    unfold degreeY
    rw [sum_filter_extend hHL hw.zero_off]
    exact hw.capY y
  · intro z
    unfold degreeZ
    rw [sum_filter_extend hHL hw.zero_off]
    exact hw.capZ z
  · unfold totalWeight
    exact (Finset.sum_subset hHL (fun e _ hn => hw.zero_off e hn)).symm

omit [Fintype G] in
theorem fractional_sum_degreeX (I : DenseInstance G C) (H : Finset (Edge G C))
    (hH : H ⊆ I.edges) (w : Edge G C → ℝ) :
    (∑ x ∈ I.X, degreeX H w x) = totalWeight H w := by
  unfold degreeX totalWeight
  exact Finset.sum_fiberwise_of_maps_to
    (fun e he => (I.mem_edges e |>.mp (hH he)).1) w

omit [Fintype G] [DecidableEq C] in
theorem fractional_sum_degreeY (I : DenseInstance G C) (H : Finset (Edge G C))
    (hH : H ⊆ I.edges) (w : Edge G C → ℝ) :
    (∑ y ∈ I.Y, degreeY H w y) = totalWeight H w := by
  unfold degreeY totalWeight
  exact Finset.sum_fiberwise_of_maps_to
    (fun e he => (I.mem_edges e |>.mp (hH he)).2.1) w

omit [Fintype G] [DecidableEq C] in
theorem fractional_sum_degreeZ (I : DenseInstance G C) (H : Finset (Edge G C))
    (hH : H ⊆ I.edges) (w : Edge G C → ℝ) :
    (∑ z ∈ I.Z, degreeZ H w z) = totalWeight H w := by
  unfold degreeZ totalWeight
  exact Finset.sum_fiberwise_of_maps_to
    (fun e he => (I.mem_edges e |>.mp (hH he)).2.2.1) w

omit [Fintype G] in
theorem fractional_saturated_X (I : DenseInstance G C) {H : Finset (Edge G C)}
    (hH : H ⊆ I.edges) {w : Edge G C → ℝ}
    (hw : IsFractionalMatching H w) (htotal : totalWeight H w = I.X.card) :
    ∀ x ∈ I.X, degreeX H w x = 1 := by
  intro x hx
  apply le_antisymm (hw.capX x)
  by_contra hn
  have hlt := Finset.sum_lt_sum (s:=I.X) (f:=degreeX H w) (g:=fun _ => (1:ℝ))
    (fun x' _ => hw.capX x') ⟨x,hx,lt_of_not_ge hn⟩
  rw [fractional_sum_degreeX I H hH w, htotal] at hlt
  simp at hlt

omit [Fintype G] in
theorem fractional_saturated_Y (I : DenseInstance G C) {H : Finset (Edge G C)}
    (hH : H ⊆ I.edges) {w : Edge G C → ℝ}
    (hw : IsFractionalMatching H w) (htotal : totalWeight H w = I.Y.card) :
    ∀ y ∈ I.Y, degreeY H w y = 1 := by
  intro y hy
  apply le_antisymm (hw.capY y)
  by_contra hn
  have hlt := Finset.sum_lt_sum (s:=I.Y) (f:=degreeY H w) (g:=fun _ => (1:ℝ))
    (fun y' _ => hw.capY y') ⟨y,hy,lt_of_not_ge hn⟩
  rw [fractional_sum_degreeY I H hH w, htotal] at hlt
  simp at hlt

/-- Accumulated fractional matchings, with a capacity bound scaled by t. -/
structure ScaledMatching (H : Finset (Edge G C)) (t : ℝ) (w : Edge G C → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ w e
  zero_off : ∀ e ∉ H, w e=0
  capX : ∀ x, degreeX H w x ≤ t
  capY : ∀ y, degreeY H w y ≤ t
  capZ : ∀ z, degreeZ H w z ≤ t

omit [Fintype G] [AddCommGroup G] [DecidableEq G] [DecidableEq C] in
private theorem scaled_high_degree (H : Finset (Edge G C)) (w : Edge G C → ℝ)
    (hw : ∀ e, 0 ≤ w e) (B K N : ℝ) (hB : 0<B) (hBK : N≤B*K)
    (p : Edge G C → Prop) [DecidablePred p]
    (hcap : (∑ e ∈ H.filter p, w e) ≤ N) :
    (((H.filter (fun e => B≤w e)).filter p).card : ℝ) ≤ K := by
  let L := (H.filter (fun e => B≤w e)).filter p
  have hl : L ⊆ H.filter p := by
    intro e he
    have H := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,H.2⟩
  have hhigh : (L.card:ℝ)*B ≤ ∑ e ∈ L, w e := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hl (fun e _ _ => hw e)
  have he : (L.card:ℝ)*B≤K*B := by
    calc
      _ ≤ ∑ e ∈ L, w e := hhigh
      _ ≤ ∑ e ∈ H.filter p, w e := hsum
      _ ≤ N := hcap
      _ ≤ K*B := by simpa [mul_comm] using hBK
  exact le_of_mul_le_mul_right he hB

omit [Fintype G] [AddCommGroup G] in
private theorem scaled_high_deletedDegree (H : Finset (Edge G C)) (w : Edge G C → ℝ)
    (B K N : ℝ) (hw : ScaledMatching H N w) (hB : 0<B) (hBK : N≤B*K) :
    DeletedDegreeLE (H.filter (fun e=>B≤w e)) K :=
  ⟨fun x => scaled_high_degree H w hw.nonneg B K N hB hBK _ (hw.capX x),
   fun y => scaled_high_degree H w hw.nonneg B K N hB hBK _ (hw.capY y),
   fun z => scaled_high_degree H w hw.nonneg B K N hB hBK _ (hw.capZ z)⟩

omit [Fintype G] [AddCommGroup G] in
private theorem scaled_add_fractional {H : Finset (Edge G C)} {t : ℝ}
    {v w : Edge G C → ℝ} (hv : ScaledMatching H t v) (hw : IsFractionalMatching H w) :
    ScaledMatching H (t+1) (fun e => v e+w e) := by
  refine ⟨fun e => add_nonneg (hv.nonneg e) (hw.nonneg e), ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hv.zero_off e he, hw.zero_off e he, add_zero]
  · intro x
    simp only [degreeX, Finset.sum_add_distrib]
    exact add_le_add (hv.capX x) (hw.capX x)
  · intro y
    simp only [degreeY, Finset.sum_add_distrib]
    exact add_le_add (hv.capY y) (hw.capY y)
  · intro z
    simp only [degreeZ, Finset.sum_add_distrib]
    exact add_le_add (hv.capZ z) (hw.capZ z)

/-- Averaging n robust fractional matchings, prohibiting edges whose
accumulated weight reaches B. The resulting individual weights are
at most (B+1)/n; repeated labels do not change this argument. -/
theorem average_fractionalMatching (I : DenseInstance G C)
    (hLP : FractionalDuality (G:=G) (C:=C))
    (hX : I.X.Nonempty) (hXY : I.X.card=I.Y.card) (hYZ : I.Y.card≤I.Z.card)
    (B K : ℝ) (hB : 0<B) (hBK : (Fintype.card G:ℝ)≤B*K)
    (hbudget : 0≤2*(I.support.card:ℝ)+2*I.Z.card-3*Fintype.card G-3*K) :
    ∃ w, IsFractionalMatching I.edges w ∧
      totalWeight I.edges w = (I.X.card:ℝ) ∧
      ∀ e, w e ≤ (B+1)/(Fintype.card G:ℝ) := by
  classical
  let n := Fintype.card G
  have hn : (0:ℝ)<n := by exact_mod_cast Fintype.card_pos (α:=G)
  have hacc : ∀ t : ℕ, t≤n → ∃ w, ScaledMatching I.edges t w ∧
      totalWeight I.edges w = (t:ℝ)*I.X.card ∧ ∀ e, w e≤B+1 := by
    intro t
    induction t with
    | zero =>
      intro ht
      refine ⟨fun _ => 0, ⟨by simp, by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x; simp [degreeX]
      · intro y; simp [degreeY]
      · intro z; simp [degreeZ]
      · simp [totalWeight]
      · intro e; linarith
    | succ t ih =>
      intro ht
      obtain ⟨v,hv,hvsum,hvbound⟩ := ih (by omega)
      let F := I.edges.filter (fun e=>B≤v e)
      have htB : (t:ℝ)≤B*K := by
        exact (by exact_mod_cast (show t≤n by omega) : (t:ℝ)≤n).trans hBK
      have hF : DeletedDegreeLE F K := scaled_high_deletedDegree I.edges v B K t hv hB htB
      obtain ⟨w,hw,hwsum⟩ := robust_fractionalMatching I hLP hX hXY hYZ F K hF hbudget
      have hext := FractionalMatching_extend hw (Finset.sdiff_subset : I.edges \ F ⊆ I.edges)
      refine ⟨fun e=>v e+w e, ?_, ?_, ?_⟩
      · simpa only [Nat.cast_succ] using scaled_add_fractional hv hext.1
      · simp only [totalWeight, Finset.sum_add_distrib]
        change totalWeight I.edges v + totalWeight I.edges w = _
        rw [hvsum, hext.2,hwsum,Nat.cast_succ]
        ring
      · intro e
        change v e+w e≤B+1
        by_cases he : e∈F
        · rw [hw.zero_off e (by simp [he]),add_zero]
          exact hvbound e
        · by_cases heI : e∈I.edges
          · have hvlt : v e<B := by
              by_contra hn
              exact he (Finset.mem_filter.mpr ⟨heI,le_of_not_gt hn⟩)
            linarith [FractionalMatching_edge_le_one hext.1 e]
          · rw [hv.zero_off e heI, hext.1.zero_off e heI,add_zero]
            linarith
  obtain ⟨v,hv,hvsum,hvbound⟩ := hacc n le_rfl
  refine ⟨fun e=>v e/(n:ℝ), ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro e
    exact div_nonneg (hv.nonneg e) hn.le
  · intro e he
    simp [hv.zero_off e he]
  · intro x
    unfold degreeX
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hn).2 (by simpa [degreeX] using hv.capX x)
  · intro y
    unfold degreeY
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hn).2 (by simpa [degreeY] using hv.capY y)
  · intro z
    unfold degreeZ
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hn).2 (by simpa [degreeZ] using hv.capZ z)
  · unfold totalWeight
    rw [← Finset.sum_div]
    change totalWeight I.edges v/(n:ℝ) = _
    rw [hvsum]
    field_simp
  · intro e
    exact div_le_div_of_nonneg_right (hvbound e) hn.le

end DenseCyclicSums
