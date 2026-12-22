module
public import problems.erdos_hall_separable_density.lean.Blocks
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
open Finset ErdosHall
open scoped BigOperators
namespace Occupancy
noncomputable section
open scoped Classical
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

def firstVisit (E:ℕ→Finset Ω) (t:ℕ) : Finset Ω :=
  (E t).filter (fun ω=>∀s<t,ω∉E s)

omit [Fintype Ω] [Nonempty Ω] in
theorem firstVisit_pairwise (E:ℕ→Finset Ω) :
    Pairwise (fun i j=>Disjoint (firstVisit E i) (firstVisit E j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro ω hi hj
  obtain ⟨hi,hi'⟩:=mem_filter.mp hi
  obtain ⟨hj,hj'⟩:=mem_filter.mp hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj' i h hi
  · exact hi' j h hj

omit [Fintype Ω] [Nonempty Ω] in
theorem firstVisit_inter_empty (E:ℕ→Finset Ω) {t j:ℕ} (h:j<t) :
    firstVisit E t ∩ E j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ω hw
  obtain ⟨ht,hj⟩:=mem_inter.mp hw
  exact (mem_filter.mp ht).2 j h hj

omit [Fintype Ω] [Nonempty Ω] in
theorem firstVisit_cover (E:ℕ→Finset Ω) {N j:ℕ} (hj:j≤N) :
    E j=(range (N+1)).biUnion (fun t=>firstVisit E t ∩ E j) := by
  ext ω
  constructor
  · intro hω
    let P:ℕ→Prop := fun t=>ω∈E t
    have hex:∃t,P t:=⟨j,hω⟩
    let t:=Nat.find hex
    have ht:t≤j:=Nat.find_min' hex hω
    have htmem:ω∈E t:=Nat.find_spec hex
    have hfirst:∀s<t,ω∉E s:=fun s hs=>Nat.find_min hex hs
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),mem_inter.mpr ⟨mem_filter.mpr ⟨htmem,hfirst⟩,hω⟩⟩
  · intro hω
    obtain ⟨t,_,ht⟩:=mem_biUnion.mp hω
    exact (mem_inter.mp ht).2

theorem firstVisit_total_le (E:ℕ→Finset Ω) (N:ℕ) :
    ∑ t∈range (N+1),eventProb (firstVisit E t)≤1 := by
  unfold eventProb
  rw [←sum_div,←Nat.cast_sum,←card_biUnion (fun i _ j _ hij=>firstVisit_pairwise E hij)]
  apply (div_le_one (by exact_mod_cast Fintype.card_pos (α:=Ω))).mpr
  exact_mod_cast card_le_univ _

omit [Nonempty Ω] in
theorem firstVisit_prob_partition (E:ℕ→Finset Ω) {N j:ℕ} (hj:j≤N) :
    eventProb (E j)=∑t∈range (N+1), eventProb (firstVisit E t ∩ E j) := by
  conv_lhs=>rw [firstVisit_cover E hj]
  unfold eventProb
  rw [←sum_div,←Nat.cast_sum,card_biUnion]
  intro i _ k _ hik
  exact (firstVisit_pairwise E hik).mono inter_subset_left inter_subset_left

/-- Finite first-visit potential.  The post-first-visit weights are
uniform in the first entry time, and no identical-distribution or
stopping-time theorem is needed. -/
theorem first_visit_potential (E:ℕ→Finset Ω) (b:ℕ→ℝ) (N:ℕ) (C:ℝ)
    (hb:∀n,0≤b n)(hC:0≤C)
    (hbound:∀t n,t+n≤N→eventProb (firstVisit E t ∩ E (t+n))≤eventProb (firstVisit E t)*b n)
    (hsum:∑ n∈range (N+1),b n≤C) :
    ∑ j∈range (N+1),eventProb (E j)≤C := by
  calc
    _ = ∑j∈range (N+1),∑t∈range (N+1),eventProb (firstVisit E t∩E j) := by
      apply sum_congr rfl
      intro j hj
      exact firstVisit_prob_partition E (by have:=mem_range.mp hj;omega)
    _ = ∑t∈range (N+1),∑j∈range (N+1),eventProb (firstVisit E t∩E j) := sum_comm
    _ ≤ ∑t∈range (N+1),eventProb (firstVisit E t)*C := by
      apply sum_le_sum
      intro t ht
      have htN:t≤N:=by have:=mem_range.mp ht;omega
      calc
        _ = ∑ j∈(range (N+1)).filter (fun j=>t≤j),eventProb (firstVisit E t∩E j) := by
          symm
          apply sum_subset (filter_subset _ _)
          intro j hj hj'
          have hjt:j<t:=by simp [hj] at hj';omega
          rw [firstVisit_inter_empty E hjt]
          simp [eventProb]
        _ ≤ ∑j∈(range (N+1)).filter (fun j=>t≤j),eventProb (firstVisit E t)*b (j-t) := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hj,hjt⟩:=mem_filter.mp hj
          have he:t+(j-t)=j:=by omega
          have H:=hbound t (j-t) (by have:=mem_range.mp hj;omega)
          simpa only [he] using H
        _ = eventProb (firstVisit E t)*∑j∈(range (N+1)).filter (fun j=>t≤j),b (j-t) := by rw [mul_sum]
        _ ≤ eventProb (firstVisit E t)*C := by
          apply mul_le_mul_of_nonneg_left _ (eventProb_nonneg _)
          apply le_trans _ hsum
          rw [←sum_image]
          · apply sum_le_sum_of_subset_of_nonneg
            · intro j hj
              obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
              have hi':=mem_range.mp (mem_filter.mp hi).1
              exact mem_range.mpr (by omega)
            · exact fun j _ _=>hb j
          · intro i hi j hj he
            have hi':=(mem_filter.mp hi).2
            have hj':=(mem_filter.mp hj).2
            change i-t=j-t at he
            omega
    _ = (∑t∈range (N+1),eventProb (firstVisit E t))*C := by rw [sum_mul]
    _ ≤ 1*C := mul_le_mul_of_nonneg_right (firstVisit_total_le E N) hC
    _ = C := one_mul _

/-- A geometric envelope for post-entry revisits. -/
def visitEnvelope (D:ℕ) (r:ℝ) (n:ℕ) : ℝ := if n<D then 1 else r^n

theorem visitEnvelope_nonneg (D:ℕ) {r:ℝ} (hr:0≤r) (n:ℕ) :
    0≤visitEnvelope D r n := by unfold visitEnvelope;split <;> positivity

theorem visitEnvelope_sum (D N:ℕ) {r:ℝ} (hr:0≤r) (hr1:r<1) :
    (∑ n∈range (N+1),visitEnvelope D r n)≤(D:ℝ)+1/(1-r) := by
  calc
    _ ≤ ∑ n∈range (N+1),((if n<D then (1:ℝ) else 0)+r^n) := by
      apply sum_le_sum
      intro n _
      unfold visitEnvelope
      split <;> simp_all [pow_nonneg hr]
    _ = (∑ n∈(range (N+1)).filter (·<D),(1:ℝ))+(∑n∈range (N+1),r^n) := by
      rw [sum_add_distrib,←sum_filter]
    _ ≤ (D:ℝ)+1/(1-r) := by
      apply add_le_add
      · simp only [sum_const,nsmul_eq_mul,mul_one]
        have H := card_le_card (show (range (N+1)).filter (·<D)⊆range D from
          fun n hn=>mem_range.mpr (mem_filter.mp hn).2)
        rw [card_range] at H
        exact_mod_cast H
      · rw [geom_sum_eq (ne_of_lt hr1)]
        have hh:0<1-r:=by linarith
        have he : (r^(N+1)-1)/(r-1)=(1-r^(N+1))/(1-r) := by
          have hne:r-1≠0:=by linarith
          field_simp [hne,hh.ne']; ring
        rw [he]
        apply div_le_div_of_nonneg_right _ hh.le
        linarith [pow_nonneg hr (N+1)]

def intervalVisit (Y:ℕ→Ω→ℝ) (B R:ℝ) (j:ℕ) : Finset Ω :=
  univ.filter (fun ω=>B-R≤Y j ω ∧ Y j ω≤B)

def incrementEvent (Y:ℕ→Ω→ℝ) (R:ℝ) (t n:ℕ) : Finset Ω :=
  univ.filter (fun ω=>Y (t+n) ω-Y t ω≤R)

/-- The finite renewal bound under first-visit/future-increment independence. -/
theorem interval_visit_potential (Y:ℕ→Ω→ℝ) (B R:ℝ) (N D:ℕ) (r:ℝ)
    (hr:0≤r) (hr1:r<1)
    (hind:∀t n,t+n≤N→eventProb (firstVisit (intervalVisit Y B R) t∩incrementEvent Y R t n)=
      eventProb (firstVisit (intervalVisit Y B R) t)*eventProb (incrementEvent Y R t n))
    (htail:∀t n,t+n≤N→D≤n→eventProb (incrementEvent Y R t n)≤r^n) :
    ∑ j∈range (N+1),eventProb (intervalVisit Y B R j)≤(D:ℝ)+1/(1-r) := by
  apply first_visit_potential _ (visitEnvelope D r) N _ (visitEnvelope_nonneg D hr)
    (by positivity) _ (visitEnvelope_sum D N hr hr1)
  intro t n htn
  unfold visitEnvelope
  split_ifs with hn
  · rw [mul_one]
    exact eventProb_mono inter_subset_left
  · have hs : firstVisit (intervalVisit Y B R) t∩intervalVisit Y B R (t+n) ⊆
        firstVisit (intervalVisit Y B R) t∩incrementEvent Y R t n := by
      intro ω hw
      obtain ⟨h₁,h₂⟩:=mem_inter.mp hw
      have ht:ω∈intervalVisit Y B R t:=(mem_filter.mp h₁).1
      have ht':= (mem_filter.mp ht).2
      have htn':=(mem_filter.mp h₂).2
      exact mem_inter.mpr ⟨h₁,mem_filter.mpr ⟨mem_univ _,by linarith [ht'.1,htn'.2]⟩⟩
    apply (eventProb_mono hs).trans
    rw [hind t n htn]
    exact mul_le_mul_of_nonneg_left (htail t n htn (by omega)) (eventProb_nonneg _)

#print axioms interval_visit_potential
#print axioms first_visit_potential
#print axioms visitEnvelope_sum
end
end Occupancy

