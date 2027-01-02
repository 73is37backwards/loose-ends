module
public import problems.erdos_renyi_sos_diameter_four.lean.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace ERSDiameterFour

open Finset SimpleGraph

variable {W : Type*} [Fintype W]

/-- Neighboring high-degree vertices, with threshold a positive real number. -/
noncomputable def hubs (H : SimpleGraph W) [DecidableRel H.Adj] (D : ℝ) : Finset W := by
  classical
  exact univ.filter (fun v => D ≤ (H.degree v:ℝ))

/-- A row of ordered exceptional pairs: distinct vertices of S with no common hub. -/
noncomputable def badPartners (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) (s : W) : Finset W := by
  classical
  exact S.filter (fun t => t ≠ s ∧ ¬ ∃ b ∈ B, H.Adj s b ∧ H.Adj t b)

theorem mem_hubs_iff (H : SimpleGraph W) [DecidableRel H.Adj] (D : ℝ) (v : W) :
    v ∈ hubs H D ↔ D ≤ (H.degree v:ℝ) := by
  classical
  simp [hubs]

theorem mem_badPartners_iff (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) (s t : W) :
    t ∈ badPartners H S B s ↔ t ∈ S ∧ t ≠ s ∧
      ¬ ∃ b ∈ B, H.Adj s b ∧ H.Adj t b := by
  classical
  simp [badPartners]

theorem sum_degree_real (H : SimpleGraph W) [DecidableRel H.Adj] :
    ∑ v : W, (H.degree v:ℝ) = 2*(ecard H:ℝ) := by
  exact_mod_cast (show ∑ v, H.degree v = 2*ecard H by
    rw [ecard_eq_card_edgeFinset, H.sum_degrees_eq_twice_card_edges])

/-- Every bad partner is a direct neighbor or is reachable through a nonhub.
Count endpoints row by row to avoid counting the same pair more than necessary. -/
theorem bad_row_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : Finset W) (D : ℝ) (hD : 0 ≤ D) (s : W) (hs : s ∈ S)
    (hclose : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      H.Adj s t ∨ ∃ w, H.Adj s w ∧ H.Adj t w) :
    ((badPartners H S (hubs H D) s).card:ℝ) ≤ (1+D)*(H.degree s:ℝ) := by
  classical
  let B := hubs H D
  let NB := (H.neighborFinset s).filter (fun w => w ∉ B)
  have hsub : badPartners H S B s ⊆ H.neighborFinset s ∪ NB.biUnion (fun v => H.neighborFinset v) := by
    intro t ht
    obtain ⟨htS, htne, hbad⟩ := (mem_badPartners_iff H S B s t).1 ht
    rcases hclose s hs t htS htne.symm with hadj | ⟨w,hsw,htw⟩
    · exact mem_union_left _ ((H.mem_neighborFinset _ t).2 hadj)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨w, mem_filter.mpr ⟨(H.mem_neighborFinset _ w).2 hsw, ?_⟩, ?_⟩
      · intro hw
        exact hbad ⟨w,hw,hsw,htw⟩
      · exact (H.mem_neighborFinset _ t).2 htw.symm
  have hc : (badPartners H S B s).card ≤ H.degree s + ∑ w ∈ NB, H.degree w := by
    calc
      _ ≤ (H.neighborFinset s ∪ NB.biUnion (fun v => H.neighborFinset v)).card := card_le_card hsub
      _ ≤ (H.neighborFinset s).card + (NB.biUnion (fun v => H.neighborFinset v)).card := card_union_le _ _
      _ ≤ H.degree s + ∑ w ∈ NB, H.degree w := by
        rw [H.card_neighborFinset_eq_degree]
        gcongr
        simpa only [H.card_neighborFinset_eq_degree] using
          (card_biUnion_le : (NB.biUnion (fun v => H.neighborFinset v)).card ≤ ∑ w ∈ NB, (H.neighborFinset w).card)
  have hNB : (NB.card : ℝ) ≤ H.degree s := by
    exact_mod_cast (show NB.card ≤ H.degree s by
      rw [← H.card_neighborFinset_eq_degree]
      exact card_le_card (filter_subset _ _))
  have hsNB : ∑ w ∈ NB, (H.degree w:ℝ) ≤ D*(NB.card:ℝ) := by
    calc
      _ ≤ ∑ _w ∈ NB, D := sum_le_sum (fun w hw => by
        have hno : w ∉ B := (mem_filter.mp hw).2
        exact le_of_lt (lt_of_not_ge (fun hh => hno ((mem_hubs_iff H D w).2 hh))))
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hcR : ((badPartners H S B s).card:ℝ) ≤ (H.degree s:ℝ) + ∑ w ∈ NB, (H.degree w:ℝ) := by
    exact_mod_cast hc
  change ((badPartners H S B s).card:ℝ) ≤ _
  calc
    _ ≤ (H.degree s:ℝ) + D*(NB.card:ℝ) := by linarith [hcR, hsNB]
    _ ≤ (H.degree s:ℝ) + D*(H.degree s:ℝ) := by gcongr
    _ = _ := by ring

/-- Total number of ordered bad pairs is bounded by the degree mass times D+1. -/
theorem bad_total_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : Finset W) (D : ℝ) (hD : 0 ≤ D)
    (hclose : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      H.Adj s t ∨ ∃ w, H.Adj s w ∧ H.Adj t w) :
    ∑ s ∈ S, ((badPartners H S (hubs H D) s).card:ℝ) ≤
      (1+D)*2*(ecard H:ℝ) := by
  classical
  calc
    _ ≤ ∑ s ∈ S, (1+D)*(H.degree s:ℝ) :=
      sum_le_sum (fun s hs => bad_row_bound H S D hD s hs hclose)
    _ = (1+D)*∑ s ∈ S, (H.degree s:ℝ) := by rw [mul_sum]
    _ ≤ (1+D)*∑ s : W, (H.degree s:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_degree_real]; ring

/-- Counting ordered cross-incidences by their opposite endpoint. -/
theorem incidence_upper [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) :
    ∑ s ∈ S, ((H.neighborFinset s) ∩ B).card ≤ ∑ b ∈ B, H.degree b := by
  classical
  have he (s : W) : (H.neighborFinset s) ∩ B = B.filter (fun b => H.Adj s b) := by
    ext b
    simp [H.mem_neighborFinset, and_comm]
  calc
    _ = ∑ s ∈ S, ∑ b ∈ B, (if H.Adj s b then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro s _
      rw [he, ← sum_filter]
      simp
    _ = ∑ b ∈ B, ∑ s ∈ S, (if H.Adj s b then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ b ∈ B, H.degree b := by
      apply sum_le_sum
      intro b _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [← H.card_neighborFinset_eq_degree]
      apply card_le_card
      intro s hs
      exact (H.mem_neighborFinset _ s).2 ((mem_filter.mp hs).2.symm)

/-- Degree surplus of a minimum-degree-two finite graph bounds the total mass of
any selected set of high-degree vertices after subtracting two per vertex. -/
theorem surplus_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    (r : ℕ) (hrank : ecard H+1 = Fintype.card W+r)
    (hmin : ∀ v, 2 ≤ H.degree v) (B : Finset W) :
    ∑ b ∈ B, (H.degree b:ℝ) ≤ 2*(r:ℝ)-2+2*(B.card:ℝ) := by
  classical
  have hR : (ecard H:ℝ)+1 = (Fintype.card W:ℝ)+(r:ℝ) := by exact_mod_cast hrank
  have hs : ∑ b ∈ B, ((H.degree b:ℝ)-2) ≤ ∑ v : W, ((H.degree v:ℝ)-2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sub_nonneg.mpr (by exact_mod_cast hmin x))
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  rw [sum_degree_real] at hs
  linarith

/-- If all S vertices have no hub neighbor, one bad row contains all other S vertices. -/
theorem bad_row_zero_hub [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) (s : W)
    (hz : ((H.neighborFinset s) ∩ B).card = 0) :
    badPartners H S B s = S.erase s := by
  classical
  ext t
  rw [mem_badPartners_iff, mem_erase]
  have hno : ¬ ∃ b ∈ B, H.Adj s b ∧ H.Adj t b := by
    rintro ⟨b,hb,hsb,_⟩
    have hm : b ∈ H.neighborFinset s ∩ B :=
      mem_inter.mpr ⟨(H.mem_neighborFinset _ b).2 hsb,hb⟩
    have hp := card_pos.mpr ⟨b,hm⟩
    omega
  simp [hno, and_comm]

/-- At every vertex, two required incidences are paid by its true hub count
and the exceptional deficit 2 for no hub or 1 for exactly one. -/
theorem incidence_deficit [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) :
    2*S.card ≤
      (∑ s ∈ S, ((H.neighborFinset s) ∩ B).card) +
      2*(S.filter (fun s => ((H.neighborFinset s) ∩ B).card = 0)).card +
      (S.filter (fun s => ((H.neighborFinset s) ∩ B).card = 1)).card := by
  classical
  let d : W → ℕ := fun s => ((H.neighborFinset s) ∩ B).card
  have hp (s : W) : 2 ≤ d s + (if d s = 0 then 2 else 0) +
      (if d s = 1 then 1 else 0) := by
    split_ifs <;> omega
  have hh : ∑ s ∈ S, (2:ℕ) ≤ ∑ s ∈ S,
      (d s + (if d s = 0 then 2 else 0) + (if d s = 1 then 1 else 0)) :=
    sum_le_sum (fun s _ => hp s)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at hh
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_comm _ (2:ℕ)] at hh
  exact hh

/-- A row of an exactly-one-hub vertex accounts for every parent not adjacent
to its unique hub. -/
theorem one_hub_row_cover [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S B : Finset W) (s h : W)
    (hone : H.neighborFinset s ∩ B = {h}) :
    S ⊆ (H.neighborFinset h ∩ S) ∪ badPartners H S B s := by
  classical
  have hhin : h ∈ H.neighborFinset s ∩ B := by rw [hone]; simp
  have hsadj : H.Adj s h := (H.mem_neighborFinset _ h).1 (mem_inter.mp hhin).1
  intro t ht
  by_cases hadj : H.Adj h t
  · exact mem_union_left _ (mem_inter.mpr ⟨(H.mem_neighborFinset _ t).2 hadj,ht⟩)
  · apply mem_union_right
    apply (mem_badPartners_iff H S B s t).2
    refine ⟨ht, ?_, ?_⟩
    · intro heq
      subst t
      exact hadj hsadj.symm
    · rintro ⟨b,hb,hsb,htb⟩
      have hb' : b ∈ H.neighborFinset s ∩ B :=
        mem_inter.mpr ⟨(H.mem_neighborFinset _ b).2 hsb,hb⟩
      rw [hone, mem_singleton] at hb'
      subst b
      exact hadj htb.symm


end ERSDiameterFour
