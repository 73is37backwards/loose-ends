module
public import problems.dense_cyclic_sums.lean.HeavyCounts

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C] [AddCommGroup G]

/-- Trim the selected pairs of one label to the number of available occurrence
vertices, and assign those copies by an actual finite bijection. -/
lemma heavy_trim_one (I : DenseInstance G C) {w : Edge G C → ℝ} (H : Finset G)
    (hoff : ∀ e∉I.edges, w e=0) (hlabel : ∀ e, I.label e.1∉H → w e=0)
    (cls : G → G) (ω : ClusterOutcome G) (a : G) :
    ∃ M : Finset (Edge G C), M ⊆ I.edges ∧ IsMatching M ∧
      (∀ e∈M, I.label e.1=a ∧ chosenPair (pairMass w) cls ω e.2.1 e.2.2) ∧
      M.card = min ((heavySites (pairMass w) cls ω a).card) (I.multiplicity a) := by
  classical
  let S := heavySites (pairMass w) cls ω a
  let T := I.X.filter (fun x => I.label x=a)
  let k := min S.card T.card
  obtain ⟨A,hA,hAc⟩ : ∃ A⊆S, A.card=k := exists_subset_card_eq (min_le_left _ _)
  obtain ⟨B,hB,hBc⟩ : ∃ B⊆T, B.card=k := exists_subset_card_eq (min_le_right _ _)
  let f : A ≃ B := Finset.equivOfCardEq (hAc.trans hBc.symm)
  let t : A → Edge G C := fun y => ((f y).val,y.val,a+y.val)
  let M := A.attach.image t
  have ht : Function.Injective t := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun e : Edge G C => e.2.1) he
  have hlabel' (y : A) : I.label (f y).val=a := (mem_filter.mp (hB (f y).property)).2
  have hsite (y : A) : chosenPair (pairMass w) cls ω y.val (a+y.val) :=
    (mem_filter.mp (hA y.property)).2
  refine ⟨M,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    have hp := heavy_pair_supported I hoff hlabel (chosenPair_pos (hsite y))
    exact (I.mem_edges _).mpr ⟨(mem_filter.mp (hB (f y).property)).1,hp.1,hp.2.1,
      by simp [t,hlabel' y]⟩
  · constructor
    · intro e he e' he' hh
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he'
      have h : f y=f z := Subtype.ext hh
      rw [f.injective h]
    · intro e he e' he' hh
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he'
      have h : y=z := Subtype.ext hh
      rw [h]
    · intro e he e' he' hh
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      obtain ⟨z,_,rfl⟩ := mem_image.mp he'
      have h : y=z := Subtype.ext (add_left_cancel hh)
      rw [h]
  · intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact ⟨hlabel' y,hsite y⟩
  · rw [show M.card = A.attach.card from card_image_of_injective _ ht,card_attach,hAc]
    rfl

/-- Union all trimmed heavy labels. Distinct clones have distinct identities,
and all sampled endpoints were already a bipartite matching. -/
lemma heavy_trim_all (I : DenseInstance G C) {w : Edge G C → ℝ} (H : Finset G)
    (hoff : ∀ e∉I.edges, w e=0) (hlabel : ∀ e, I.label e.1∉H → w e=0)
    (cls : G → G) (hcluster : ∀ y z, cls y≠cls z → ∀ x,w (x,y,z)=0)
    (ω : ClusterOutcome G) :
    ∃ M : Finset (Edge G C), M ⊆ I.edges ∧ IsMatching M ∧
      (∀ e∈M, I.label e.1∈H ∧ freeY (pairMass w) cls ω e.2.1=0 ∧
        freeZ (pairMass w) cls ω e.2.2=0) ∧
      M.card = ∑ a∈H, min ((heavySites (pairMass w) cls ω a).card) (I.multiplicity a) := by
  classical
  choose Q hQ hm hq hc using fun a => heavy_trim_one I H hoff hlabel cls ω a
  let M := H.biUnion Q
  have hsupport : ∀ y z, 0<pairMass w y z → cls y=cls z := fun y z hp => heavy_pair_cluster hcluster hp
  have hD : ∀ a∈H, ∀ b∈H, a≠b → Disjoint (Q a) (Q b) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro e ha hb
    exact hab (((hq a e ha).1).symm.trans (hq b e hb).1)
  refine ⟨M,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,he⟩ := mem_biUnion.mp he
    exact hQ a he
  · constructor
    · intro e he e' he' hh
      obtain ⟨a,_,he⟩ := mem_biUnion.mp he
      obtain ⟨b,_,he'⟩ := mem_biUnion.mp he'
      have hab : a=b := ((hq a e he).1).symm.trans ((congrArg I.label hh).trans (hq b e' he').1)
      subst b
      exact (hm a).injX _ he _ he' hh
    · intro e he e' he' hh
      obtain ⟨a,_,he⟩ := mem_biUnion.mp he
      obtain ⟨b,_,he'⟩ := mem_biUnion.mp he'
      have hz := chosenPair_left_unique ((hq a e he).2) (hh ▸ (hq b e' he').2)
      have hl := (I.mem_edges _).mp (hQ a he)
      have hl' := (I.mem_edges _).mp (hQ b he')
      have hab : a=b := by
        apply add_right_cancel (b:=e.2.1)
        rw [← (hq a e he).1,hl.2.2.2,hh,hz,←hl'.2.2.2,(hq b e' he').1]
      subst b
      exact (hm a).injY _ he _ he' hh
    · intro e he e' he' hh
      obtain ⟨a,_,he⟩ := mem_biUnion.mp he
      obtain ⟨b,_,he'⟩ := mem_biUnion.mp he'
      have hy := chosenPair_right_unique hsupport ((hq a e he).2) (hh ▸ (hq b e' he').2)
      have hl := (I.mem_edges _).mp (hQ a he)
      have hl' := (I.mem_edges _).mp (hQ b he')
      have hab : a=b := by
        apply add_right_cancel (b:=e.2.1)
        rw [← (hq a e he).1,hl.2.2.2,hh,hy,←hl'.2.2.2,(hq b e' he').1]
      subst b
      exact (hm a).injZ _ he _ he' hh
  · intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact ⟨(hq a e he).1.symm ▸ ha,chosenPair_freeY_zero (hq a e he).2,
      chosenPair_freeZ_zero hsupport (hq a e he).2⟩
  · rw [show M.card = ∑ a∈H, (Q a).card from card_biUnion hD]
    exact sum_congr rfl fun a _ => hc a

/-- The expected size lost by trimming the independent sampled heavy
matchings is at most one standard-deviation bound per heavy label. -/
theorem heavy_repair (I : DenseInstance G C) {w : Edge G C → ℝ} (H : Finset G)
    (cls : G → G) (B : ℕ) (L : ClusterLaw (pairMass w) cls)
    (hn : ∀ e, 0≤w e) (hoff : ∀ e∉I.edges, w e=0) (hcap : ∀ v, load w v≤1)
    (hlabel : ∀ e, I.label e.1∉H → w e=0)
    (hcluster : ∀ y z, cls y≠cls z → ∀ x,w (x,y,z)=0)
    (hB : ∀ c, (univ.filter (fun y => cls y=c)).card≤B) :
    ∃ R : ClusterOutcome G → Finset (Edge G C),
      (∀ ω, R ω⊆I.edges ∧ IsMatching (R ω) ∧ ∀ e∈R ω,
        I.label e.1∈H ∧ freeY (pairMass w) cls ω e.2.1=0 ∧
          freeZ (pairMass w) cls ω e.2.2=0) ∧
      mass w - (H.card:ℝ)*Real.sqrt ((B:ℝ)*Fintype.card G) ≤
        (productLaw L.localLaw).expect (fun ω => ((R ω).card:ℝ)) := by
  classical
  choose R hR hm hr hcard using fun ω => heavy_trim_all I H hoff hlabel cls hcluster ω
  refine ⟨R,fun ω => ⟨hR ω,hm ω,hr ω⟩,?_⟩
  let P := productLaw L.localLaw
  have hsum : (fun ω => ((R ω).card:ℝ)) = fun ω => ∑ a∈H,
      (heavyCount (pairMass w) cls a ω - max (heavyCount (pairMass w) cls a ω-I.multiplicity a) 0) := by
    funext ω
    rw [hcard ω,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    rw [Nat.cast_min]
    unfold heavyCount
    by_cases h : (((heavySites (pairMass w) cls ω a).card:ℝ)≤I.multiplicity a)
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
      ring
  rw [hsum,expect_sum]
  simp only [expect_sub,Finset.sum_sub_distrib]
  rw [heavyCount_expect_sum I L H hoff hlabel]
  have he : ∑ a∈H, P.expect (fun ω => max (heavyCount (pairMass w) cls a ω-I.multiplicity a) 0) ≤
      (H.card:ℝ)*Real.sqrt ((B:ℝ)*Fintype.card G) := by
    calc
      _ ≤ ∑ _a∈H, Real.sqrt ((B:ℝ)*Fintype.card G) := sum_le_sum fun a _ =>
        heavyCount_expected_overrun I L hn hoff (fun x => hcap (.inl x)) B hB a
      _ = _ := by simp
  linarith

end DenseCyclicSums
