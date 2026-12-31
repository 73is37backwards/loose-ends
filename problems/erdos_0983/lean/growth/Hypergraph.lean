module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

/-- Hypergeometric inclusion probability is bounded by the corresponding
independent-draw probability, proved by finite binomial arithmetic. -/
theorem choose_cross_bound {A N : ℕ} (hAN : A ≤ N) (h : ℕ) :
    A.choose h * N^h ≤ N.choose h * A^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases hA : h+1≤A
    · have hN : h+1≤N := hA.trans hAN
      have hm : N*(A-h)≤A*(N-h) := by
        have ha : A-h+h=A := Nat.sub_add_cancel (by omega)
        have hn : N-h+h=N := Nat.sub_add_cancel (by omega)
        nlinarith [Nat.mul_le_mul_right h hAN]
      refine Nat.le_of_mul_le_mul_right (c:=h+1) ?_ (by omega)
      calc
        (A.choose (h+1)*N^(h+1))*(h+1) = (A.choose h*N^h)*(N*(A-h)) := by
          rw [pow_succ]
          calc
            _ = (A.choose (h+1)*(h+1))*(N^h*N) := by ring
            _ = _ := by rw [Nat.choose_succ_right_eq]; ring
        _ ≤ (N.choose h*A^h)*(A*(N-h)) := Nat.mul_le_mul ih hm
        _ = (N.choose (h+1)*A^(h+1))*(h+1) := by
          rw [pow_succ]
          calc
            _ = (N.choose h*(N-h))*(A^h*A) := by ring
            _ = _ := by rw [← Nat.choose_succ_right_eq]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : A<h+1),zero_mul]
      exact Nat.zero_le _

theorem choose_ratio_bound {A N h : ℕ} (hAN : A≤N) (hN : 0<N) (hh : h≤N) :
    (A.choose h : ℝ)/(N.choose h:ℝ) ≤ ((A:ℝ)/N)^h := by
  rw [div_pow]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hh) (by positivity)).mpr
  have H := choose_cross_bound hAN h
  rw [Nat.mul_comm (N.choose h)] at H
  exact_mod_cast H

variable {α : Type*} [DecidableEq α]

/-- Samples of size T containing h or more elements of a distinguished
subfamily H are covered by sets obtained by first choosing h from H. -/
theorem blocked_sample_card {E H : Finset α} (hHE : H⊆E) (T h : ℕ) :
    ((E.powersetCard T).filter (fun F => h≤(F∩H).card)).card ≤
      H.card.choose h * (E.card-h).choose (T-h) := by
  classical
  let K := H.powersetCard h
  let C := fun R : Finset α => ((E\R).powersetCard (T-h)).image (fun S => R∪S)
  have hsub : (E.powersetCard T).filter (fun F => h≤(F∩H).card) ⊆ K.biUnion C := by
    intro F hF
    obtain ⟨hFT,hsize⟩ := Finset.mem_filter.mp hF
    obtain ⟨R,hR,hr⟩ := Finset.exists_subset_card_eq hsize
    have hRE : R⊆E := hR.trans (Finset.inter_subset_left.trans (Finset.mem_powersetCard.mp hFT).1)
    have hRF : R⊆F := hR.trans Finset.inter_subset_left
    have hRH : R⊆H := hR.trans Finset.inter_subset_right
    apply Finset.mem_biUnion.mpr
    refine ⟨R,Finset.mem_powersetCard.mpr ⟨hRH,hr⟩,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨F\R, ?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.sdiff_subset_sdiff (Finset.mem_powersetCard.mp hFT).1 (fun _ hx => hx),?_⟩
      rw [Finset.card_sdiff_of_subset hRF, (Finset.mem_powersetCard.mp hFT).2,hr]
    · exact Finset.union_sdiff_of_subset hRF
  calc
    _ ≤ (K.biUnion C).card := Finset.card_le_card hsub
    _ ≤ ∑ R∈K,(C R).card := Finset.card_biUnion_le
    _ ≤ ∑ _R∈K,(E.card-h).choose (T-h) := by
      apply Finset.sum_le_sum
      intro R hR
      have hR' := Finset.mem_powersetCard.mp hR
      have hRE : R⊆E := hR'.1.trans hHE
      exact Finset.card_image_le.trans (by simp [Finset.card_powersetCard,Finset.card_sdiff_of_subset hRE,hR'.2])
    _ = _ := by simp [K,Finset.card_powersetCard]

/-- Normalized one-support union bound. -/
theorem blocked_sample_ratio {E H : Finset α} (hHE : H⊆E) (hE : 0<E.card)
    {T h : ℕ} (hT : T≤E.card) :
    (((E.powersetCard T).filter (fun F => h≤(F∩H).card)).card : ℝ) ≤
      (E.card.choose T:ℝ)*(T.choose h:ℝ)*((H.card:ℝ)/E.card)^h := by
  by_cases hh : h≤T
  · have Hpos : 0 < (E.card.choose h : ℝ) := by exact_mod_cast Nat.choose_pos (hh.trans hT)
    have Hcross : ((E.card.choose T * T.choose h : ℕ):ℝ) =
        ((E.card.choose h * (E.card-h).choose (T-h):ℕ):ℝ) := by exact_mod_cast Nat.choose_mul hh
    push_cast at Hcross
    have hratio := choose_ratio_bound (Finset.card_le_card hHE) hE (hh.trans hT)
    calc
      _ ≤ (H.card.choose h:ℝ)*((E.card-h).choose (T-h):ℝ) := by exact_mod_cast blocked_sample_card hHE T h
      _ = ((H.card.choose h:ℝ)/(E.card.choose h:ℝ))*((E.card.choose T:ℝ)*(T.choose h:ℝ)) := by rw [Hcross]; field_simp
      _ ≤ _ := by
        rw [mul_comm ((E.card.choose T:ℝ)*(T.choose h:ℝ))]
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
  · have hzero : (E.powersetCard T).filter (fun F => h≤(F∩H).card)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro F hF
      have hF' := Finset.mem_filter.mp hF
      have hle := Finset.card_le_card (Finset.inter_subset_left : F∩H⊆F)
      rw [(Finset.mem_powersetCard.mp hF'.1).2] at hle
      omega
    simp [hzero,Nat.choose_eq_zero_of_lt (by omega : T<h)]

variable {V : Type*} [DecidableEq V]

/-- Uniform T-subset sample of the eligible d-edges. The hypothesis is an
explicit numerical finite union bound, with no probabilistic premises. -/
theorem hypergraph_sparse_subset (P : Finset V) (E : Finset (Finset V)) (d T r : ℕ)
    (hE : ∀ e∈E,e⊆P ∧ e.card=d) (hN : 0<E.card) (hT : T≤E.card)
    (hbound : (∑ u∈Finset.range (r+1), (P.card.choose u:ℝ)*(T.choose (u+1):ℝ)*
      ((u.choose d:ℝ)/E.card)^(u+1)) < 1) :
    ∃ F⊆E, F.card=T ∧ ∀ U⊆P,U.card≤r→(F.filter (fun e => e⊆U)).card≤U.card := by
  classical
  let H := fun U : Finset V => E.filter (fun e => e⊆U)
  let bad := fun U : Finset V => (E.powersetCard T).filter (fun F => U.card+1≤(F∩H U).card)
  let allBad := (Finset.range (r+1)).biUnion (fun u => (P.powersetCard u).biUnion bad)
  have hH : ∀ U : Finset V, (H U).card ≤ U.card.choose d := by
    intro U
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,(hE e (Finset.mem_filter.mp he).1).2⟩
  have hb : ∀ U : Finset V, ((bad U).card:ℝ) ≤ (E.card.choose T:ℝ)*(T.choose (U.card+1):ℝ)*
      ((U.card.choose d:ℝ)/E.card)^(U.card+1) := by
    intro U
    apply (blocked_sample_ratio (Finset.filter_subset _ _) hN hT).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hH U) (by positivity)
  have hcount : (allBad.card:ℝ) ≤ (E.card.choose T:ℝ)*
      ∑ u∈Finset.range (r+1), (P.card.choose u:ℝ)*(T.choose (u+1):ℝ)*((u.choose d:ℝ)/E.card)^(u+1) := by
    calc
      _ ≤ ∑ u∈Finset.range (r+1), (((P.powersetCard u).biUnion bad).card:ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ u∈Finset.range (r+1), ∑ U∈P.powersetCard u, ((bad U).card:ℝ) := by
        apply Finset.sum_le_sum
        intro u hu
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ u∈Finset.range (r+1), ∑ _U∈P.powersetCard u,
          (E.card.choose T:ℝ)*(T.choose (u+1):ℝ)*((u.choose d:ℝ)/E.card)^(u+1) := by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro U hU
        simpa [(Finset.mem_powersetCard.mp hU).2] using hb U
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        simp [Finset.card_powersetCard]; ring
  have hlt : allBad.card < (E.powersetCard T).card := by
    rw [Finset.card_powersetCard]
    have hpos : 0<(E.card.choose T:ℝ) := by exact_mod_cast Nat.choose_pos hT
    have Hlt := mul_lt_mul_of_pos_left hbound hpos
    rw [mul_one] at Hlt
    exact_mod_cast hcount.trans_lt Hlt
  obtain ⟨F,hF,hFnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hFE,hFc⟩ := Finset.mem_powersetCard.mp hF
  refine ⟨F,hFE,hFc,?_⟩
  intro U hUP hUr
  by_contra! hbad
  apply hFnot
  apply Finset.mem_biUnion.mpr
  refine ⟨U.card,Finset.mem_range.mpr (by omega),?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨U,Finset.mem_powersetCard.mpr ⟨hUP,rfl⟩,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨hF,?_⟩
  have heq : F∩H U=F.filter (fun e => e⊆U) := by
    ext e
    simp only [H,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1,h.2.2⟩, fun h=>⟨h.1,hFE h.1,h.2⟩⟩
  rw [heq]
  omega

end Erdos983Intermediate.Growth
