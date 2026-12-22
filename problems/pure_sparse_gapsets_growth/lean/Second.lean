module

public import problems.pure_sparse_gapsets_growth.lean.Matching
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


open Finset
namespace GapsetGrowth

def block (v i : ℕ) : ℕ := min i (v-i)
def secondRight (v e i : ℕ) : ℕ := v+e-i

def secondBase (v e : ℕ) : Finset ℕ := Icc (e+1) ((v+e-1)/2)
def secondEdges (v e : ℕ) : Finset ℕ :=
  (secondBase v e).filter fun i => 2*i ≠ v ∧ 2*secondRight v e i ≠ v

theorem mem_secondBase {v e i : ℕ} (h : i ∈ secondBase v e) (he : e < v) :
    0 < i ∧ i < secondRight v e i ∧ secondRight v e i < v ∧
      i + secondRight v e i = v+e := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp h
  unfold secondRight
  omega

theorem mem_secondEdges {v e i : ℕ} (h : i ∈ secondEdges v e) (he : e < v) :
    0 < i ∧ i < secondRight v e i ∧ secondRight v e i < v ∧
      i + secondRight v e i = v+e ∧ 2*i ≠ v ∧ 2*secondRight v e i ≠ v := by
  obtain ⟨hb,hm,hm'⟩ := mem_filter.mp h
  obtain ⟨h0,h1,h2,h3⟩ := mem_secondBase hb he
  exact ⟨h0,h1,h2,h3,hm,hm'⟩

theorem block_bounds {v i : ℕ} (h0 : 0 < i) (hv : i < v) (hm : 2*i ≠ v) :
    1 ≤ block v i ∧ block v i ≤ (v-1)/2 := by
  unfold block
  rcases le_total i (v-i) with h | h <;> simp only [min_eq_left h,min_eq_right h] <;> omega

theorem block_fibre {v i : ℕ} (hi : i ≤ v) :
    i = block v i ∨ i = v-block v i := by
  unfold block
  rcases le_total i (v-i) with h | h
  · rw [min_eq_left h]; exact Or.inl rfl
  · rw [min_eq_right h]; exact Or.inr (by omega)

theorem second_no_loop (v e : ℕ) (he : 0<e) (hev : e<v) :
    ∀ i ∈ secondEdges v e, block v i ≠ block v (secondRight v e i) := by
  intro i hi h
  obtain ⟨h0,hij,hjv,hs,hm,hm'⟩ := mem_secondEdges hi hev
  have hiv : i ≤ v := by omega
  have hjv' : secondRight v e i ≤ v := by omega
  have hb₁ := block_fibre hiv
  have hb₂ := block_fibre hjv'
  have hb₃ : block v i ≤ v := (Nat.min_le_left i _).trans hiv
  rw [← h] at hb₂
  rcases hb₁ with hi'|hi' <;> rcases hb₂ with hj'|hj' <;> omega

/-- Distinct edges of the second anti-diagonal have disjoint endpoints. -/
theorem second_disjoint (v e : ℕ) (he : e < v) {i j : ℕ}
    (hi : i ∈ secondBase v e) (hj : j ∈ secondBase v e) (hne : i ≠ j) :
    i ≠ j ∧ i ≠ secondRight v e j ∧ secondRight v e i ≠ j ∧
      secondRight v e i ≠ secondRight v e j := by
  obtain ⟨h0,h1,h2,h3⟩ := mem_secondBase hi he
  obtain ⟨k0,k1,k2,k3⟩ := mem_secondBase hj he
  exact ⟨hne, by omega, by omega, by omega⟩

theorem second_degree (v e : ℕ) (hev : e<v) :
    ∀ b : ℕ, ((secondEdges v e).filter fun i =>
      block v i = b ∨ block v (secondRight v e i) = b).card ≤ 2 := by
  intro b
  let s := (secondEdges v e).filter fun i =>
      block v i = b ∨ block v (secondRight v e i) = b
  let f := fun i : ℕ => if block v i = b then i else secondRight v e i
  have hmap : Set.MapsTo f (s : Set ℕ) ({b,v-b} : Finset ℕ) := by
    intro i hi
    have hi' : i ∈ s := hi
    obtain ⟨hE,hinc⟩ := mem_filter.mp hi'
    obtain ⟨h0,hij,hjv,hs,hm,hm'⟩ := mem_secondEdges hE hev
    unfold f
    split_ifs with h
    · have hfb := block_fibre (show i≤v by omega)
      rw [h] at hfb
      simpa using hfb
    · have h' : block v (secondRight v e i) = b := hinc.resolve_left h
      have hfb := block_fibre (show secondRight v e i≤v by omega)
      rw [h'] at hfb
      simpa using hfb
  have hinj : (s : Set ℕ).InjOn f := by
    intro i hi j hj hh
    by_contra hn
    obtain ⟨hi',_⟩ := mem_filter.mp (show i∈s from hi)
    obtain ⟨hj',_⟩ := mem_filter.mp (show j∈s from hj)
    obtain ⟨h1,h2,h3,h4⟩ := second_disjoint v e hev
      (mem_filter.mp hi').1 (mem_filter.mp hj').1 hn
    unfold f at hh
    split_ifs at hh <;> contradiction
  exact (card_le_card_of_injOn f hmap hinj).trans card_le_two

theorem second_count (v e : ℕ) (he : e < v) :
    (v-e-1)/2 ≤ (secondEdges v e).card+1 := by
  let s := secondBase v e
  let t := secondEdges v e
  have hst : t ⊆ s := filter_subset _ _
  have ht : (s \ t).card ≤ 1 := by
    have hinj : ((s \ t : Finset ℕ) : Set ℕ).InjOn (fun i => (0:ℕ)) := by
      intro i hi j hj _
      by_contra hn
      obtain ⟨hiS,hiT⟩ := mem_sdiff.mp (show i∈s\t from hi)
      obtain ⟨hjS,hjT⟩ := mem_sdiff.mp (show j∈s\t from hj)
      have hi' : 2*i=v ∨ 2*secondRight v e i=v := by
        by_contra h
        exact hiT (mem_filter.mpr ⟨hiS,fun hx=>h (Or.inl hx),fun hx=>h (Or.inr hx)⟩)
      have hj' : 2*j=v ∨ 2*secondRight v e j=v := by
        by_contra h
        exact hjT (mem_filter.mpr ⟨hjS,fun hx=>h (Or.inl hx),fun hx=>h (Or.inr hx)⟩)
      obtain ⟨h1,h2,h3,h4⟩ := second_disjoint v e he hiS hjS hn
      rcases hi' with h|h <;> rcases hj' with k|k <;> omega
    exact (card_le_card_of_injOn (fun i : ℕ => (0:ℕ)) (t := {0}) (by simp [Set.MapsTo]) hinj).trans (by simp)
  have hc : s.card = (v-e-1)/2 := by
    unfold s secondBase
    rw [Nat.card_Icc]
    omega
  have hsplit := card_sdiff_add_card_eq_card hst
  change (v-e-1)/2 ≤ t.card+1
  omega

/-- Under 0<e<v/2, disjoint first blocks meeting the second anti-diagonal occur
in number k with v≤12k+12. -/
theorem second_matching (v e : ℕ) (h0 : 0 < e) (he : 2*e < v) :
    ∃ t : Finset ℕ, t ⊆ secondEdges v e ∧
      IsDisjointMatching t (block v) (fun i => block v (secondRight v e i)) ∧
      v ≤ 12*t.card+12 := by
  have hev : e<v := by omega
  obtain ⟨t,ht,hm,hc⟩ := greedyMatching (secondEdges v e) (block v)
    (fun i => block v (secondRight v e i)) (second_no_loop v e h0 hev) (second_degree v e hev)
  have hs := second_count v e hev
  exact ⟨t,ht,hm,by omega⟩

#print axioms second_matching
end GapsetGrowth
