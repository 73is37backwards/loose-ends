module

public import problems.dense_cyclic_sums.lean.RoundingSetup
public import problems.dense_cyclic_sums.lean.HeavyRepair
public import problems.dense_cyclic_sums.lean.NearPerfectInterface

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G C : Type*} [DecidableEq G] [DecidableEq C]

lemma rounding_matching_union {M N : Finset (Edge G C)} (hM : IsMatching M) (hN : IsMatching N)
    (h : ∀ a∈M, ∀ b∈N, a.1≠b.1 ∧ a.2.1≠b.2.1 ∧ a.2.2≠b.2.2) :
    IsMatching (M∪N) := by
  constructor
  · intro a ha b hb heq
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hM.injX a ha b hb heq
    · exact ((h a ha b hb).1 heq).elim
    · exact ((h b hb a ha).1 heq.symm).elim
    · exact hN.injX a ha b hb heq
  · intro a ha b hb heq
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hM.injY a ha b hb heq
    · exact ((h a ha b hb).2.1 heq).elim
    · exact ((h b hb a ha).2.1 heq.symm).elim
    · exact hN.injY a ha b hb heq
  · intro a ha b hb heq
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hM.injZ a ha b hb heq
    · exact ((h a ha b hb).2.2 heq).elim
    · exact ((h b hb a ha).2.2 heq.symm).elim
    · exact hN.injZ a ha b hb heq

omit [DecidableEq G] [DecidableEq C] in
lemma rounding_disjoint {M N : Finset (Edge G C)}
    (h : ∀ a∈M, ∀ b∈N, a.1≠b.1 ∧ a.2.1≠b.2.1 ∧ a.2.2≠b.2.2) : Disjoint M N := by
  rw [disjoint_left]
  intro e he hf
  exact (h e he e hf).1 rfl

omit [DecidableEq G] [DecidableEq C] in
lemma copy_error_bound (n B Cbound η : ℝ) (hn : 0<n) (hB : 0≤B) (hC : 0≤Cbound) (hη : 0<η) :
    Real.sqrt (n*(4*B)*(Cbound/n/η^2)^2) ≤ Cbound*Real.sqrt ((4*B+1)/n)/η^2 := by
  have hη2 : 0<η^2 := sq_pos_of_pos hη
  have h4 : 0≤4*B := by positivity
  have h1 : 0≤(4*B+1)/n := by positivity
  have hsq : 0≤n*(4*B)*(Cbound/n/η^2)^2 := by positivity
  have hr : 0≤Cbound*Real.sqrt ((4*B+1)/n)/η^2 := by positivity
  have hs : n*(4*B)*(Cbound/n/η^2)^2 ≤ (Cbound*Real.sqrt ((4*B+1)/n)/η^2)^2 := by
    have hright : (Cbound*Real.sqrt ((4*B+1)/n)/η^2)^2 = (Cbound^2*((4*B+1)/n))/(η^2)^2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1]
    rw [hright]
    have heq : n*(4*B)*(Cbound/n/η^2)^2 = (Cbound^2*(4*B)/n)/(η^2)^2 := by
      field_simp
    rw [heq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have ht : Cbound^2*(4*B)/n = Cbound^2*((4*B)/n) := by ring
    rw [ht]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hn.le) (sq_nonneg _)
  nlinarith [Real.sq_sqrt hsq, Real.sqrt_nonneg (n*(4*B)*(Cbound/n/η^2)^2)]

omit [DecidableEq G] [DecidableEq C] in
lemma expect_le_maximum {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : FinLaw Ω) (f : Ω→ℝ) :
    ∃ ω, P.expect f ≤ f ω := by
  classical
  obtain ⟨ω,_,hω⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) f univ_nonempty
  exact ⟨ω,(P.expect_mono (g:=fun _ => f ω) (fun a => hω a (mem_univ a))).trans (by simp)⟩

set_option maxHeartbeats 1000000 in
/-- Uniform almost-integral rounding for arbitrary finite abelian translations,
including arbitrary heavy multiplicities. Only generic Kahn is external;
all threshold, heavy, probability, light and clipping steps are proved above. -/
theorem round_fractional (Kahn : GenericKahn) (Cbound ξ : ℝ) (hC : 0<Cbound) (hξ : 0<ξ) :
    UniformRounding Cbound ξ := by
  classical
  let η := min (ξ/13) (1/2)
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hη' : η<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηξ : 12*η≤ξ := by have hh : η≤ξ/13 := min_le_left _ _; linarith
  obtain ⟨κ,hκ,hK⟩ := Kahn η hη
  obtain ⟨N,hN,hthresh⟩ := rounding_thresholds Cbound η κ hC.le hη hκ
  refine ⟨N,?_⟩
  intro G C _ _ _ _ _ I w hn hc hw hb
  let n : ℝ := Fintype.card G
  have hn0 : 0<n := by dsimp [n]; exact_mod_cast hN.trans_le hn
  have hc' : (Fintype.card C:ℝ)≤n := by dsimp [n]; exact_mod_cast hc
  have hmult : ∑ a : G, I.multiplicity a≤Fintype.card G := by
    rw [multiplicity_sum]
    exact (card_le_univ I.X).trans hc
  obtain ⟨T⟩ := hthresh I.multiplicity hn hmult
  obtain ⟨S⟩ := prepare_rounding I w Cbound η κ hC.le hη hη' T hw hc hb
  let p := pairMass S.heavy
  let B := clusterBound T.K η
  have hp0 (y z : G) : 0≤p y z := sum_nonneg (fun x _ => S.heavyNonneg (x,y,z))
  have hpr (y : G) : ∑ z,p y z≤1 := (pairMass_row S.heavy y).le.trans (S.heavyCap (.inr (.inl y)))
  have hpc (z : G) : ∑ y,p y z≤1 := (pairMass_col S.heavy z).le.trans (S.heavyCap (.inr (.inr z)))
  obtain ⟨L⟩ := exists_clusterLaw p S.cls hp0 hpr hpc
  let P := productLaw L.localLaw
  obtain ⟨R,hR,hRmass⟩ := heavy_repair I (heavyLabels I.multiplicity T.high) S.cls B L
    S.heavyNonneg S.heavyOff S.heavyCap S.heavyLabel (fun y z h x => S.heavyInternal x y z h) S.data.clusterCard
  have hrcost : ((heavyLabels I.multiplicity T.high).card:ℝ)*Real.sqrt ((B:ℝ)*n)≤η*n := by
    apply le_trans _ T.heavy_repair
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.heavy_card) (Real.sqrt_nonneg _)
  have hRmass' : mass S.heavy-η*n≤ P.expect (fun ω => ((R ω).card:ℝ)) := by
    exact (sub_le_sub_left hrcost _).trans hRmass
  have hlightCodeg : (Cbound/n)/η^2<κ := by simpa only [div_div] using T.copy_codegree
  have hsample (ω : ClusterOutcome G) := round_one_light I S.data ω η κ
    (fun H v hv hxy hxz hyz => hK H v hv hxy hxz hyz) hlightCodeg T.light_codegree
  choose Q hQsub hQmatching hQfree hQsize using hsample
  have hh (ω : ClusterOutcome G) (a : Edge G C) (ha : a∈R ω) (b : Edge G C) (hb : b∈Q ω) :
      a.1≠b.1 ∧ a.2.1≠b.2.1 ∧ a.2.2≠b.2.2 := by
    obtain ⟨hal,hay,haz⟩ := (hR ω).2.2 a ha
    obtain ⟨hbl,hby,hbz⟩ := hQfree ω b hb
    refine ⟨?_,?_,?_⟩
    · intro he
      have hf : S.light b=0 := S.lightLabel b (he ▸ hal)
      linarith
    · intro he
      rw [he,hby] at hay
      norm_num at hay
    · intro he
      rw [he,hbz] at haz
      norm_num at haz
  let U := fun ω => R ω∪Q ω
  have hUcard (ω : ClusterOutcome G) : ((U ω).card:ℝ)=((R ω).card:ℝ)+((Q ω).card:ℝ) := by
    dsimp [U]
    rw [card_union_of_disjoint (rounding_disjoint (hh ω)), Nat.cast_add]
  have hU (ω : ClusterOutcome G) : U ω⊆I.edges ∧ IsMatching (U ω) :=
    ⟨union_subset (hR ω).1 (hQsub ω),rounding_matching_union (hR ω).2.1 (hQmatching ω) (hh ω)⟩
  have hcopy : Real.sqrt (n*(4*(B:ℝ))*(Cbound/n/η^2)^2)≤η :=
    (copy_error_bound n B Cbound η hn0 (Nat.cast_nonneg _) hC.le hη).trans T.copy_repair
  have hloc : Real.sqrt ((B:ℝ)*(Cbound*T.low)/η^2)≤η := by
    apply (Real.sqrt_le_sqrt _).trans (Real.sqrt_sq hη.le).le
    simpa only [mul_assoc] using T.location_variance
  have hover := S.data.total_overrun L
  change P.expect (fun ω => ∑ v : RoundingVertex G C, max (load (reweight S.light p S.cls ω) v-1) 0)≤
    (Fintype.card C:ℝ)*Real.sqrt (n*(4*(B:ℝ))*(Cbound/n/η^2)^2)+2*n*Real.sqrt ((B:ℝ)*(Cbound*T.low)/η^2) at hover
  have hover' : P.expect (fun ω => ∑ v : RoundingVertex G C, max (load (reweight S.light p S.cls ω) v-1) 0)≤3*η*n := by
    apply hover.trans
    have hb1 := mul_le_mul_of_nonneg_left hcopy (Nat.cast_nonneg (Fintype.card C))
    have hb2 := mul_le_mul_of_nonneg_left hloc (by positivity : 0≤2*n)
    nlinarith [mul_le_mul_of_nonneg_right hc' hη.le]
  have hQexpect := P.expect_mono (fun ω => hQsize ω)
  rw [expect_sub, expect_sub, FinLaw.expect_const, S.data.reweight_mass_expect L] at hQexpect
  have hQmass : mass S.light-6*η*n≤P.expect (fun ω => ((Q ω).card:ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hc' hη.le]
  have hUexpect : mass w-12*η*n≤P.expect (fun ω => ((U ω).card:ℝ)) := by
    simp_rw [hUcard]
    rw [expect_add]
    linarith [S.mass_bound]
  obtain ⟨ω,hω⟩ := expect_le_maximum P (fun ω => ((U ω).card:ℝ))
  refine ⟨U ω,(hU ω).1,(hU ω).2,?_⟩
  rw [← mass_eq_totalWeight hw.zero_off]
  apply le_trans _ (hUexpect.trans hω)
  nlinarith [mul_le_mul_of_nonneg_right hηξ hn0.le]

end DenseCyclicSums
