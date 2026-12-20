module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

@[expose] public section

namespace OrderedDiamondFamily
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every distinct nonadjacent pair has at least two distinct common neighbors. -/
def CommonTwo : Prop :=
  ∀ x y : V, x ≠ y → ¬G.Adj x y →
  ∃ a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b

theorem CommonTwo.degree_ge_two (h : CommonTwo G) (hn : 3 ≤ Fintype.card V)
    (x : V) : 2 ≤ G.degree x := by
  by_contra! hl
  have hc : (insert x (G.neighborFinset x)).card < (univ : Finset V).card := by
    rw [card_insert_of_notMem, G.card_neighborFinset_eq_degree, card_univ]
    · omega
    · simp
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card hc
  have hnxy : x ≠ y := by aesop
  have hnon : ¬G.Adj x y := by
    intro ht
    exact hy (mem_insert_of_mem (G.mem_neighborFinset x y |>.2 ht))
  obtain ⟨a,b,hab,hxa,_,hxb,_⟩ := h x y hnxy hnon
  have ht : ({a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    rcases (Finset.mem_insert.1 hz) with rfl | hz
    · exact (G.mem_neighborFinset _ _).2 hxa
    · obtain rfl := Finset.mem_singleton.1 hz
      exact (G.mem_neighborFinset _ _).2 hxb
  have := card_le_card ht
  simp [hab,G.card_neighborFinset_eq_degree] at this
  omega

private theorem sum_neighbors_cross (A B : Finset V) :
    (∑ a ∈ A, (B ∩ G.neighborFinset a).card) =
      ∑ b ∈ B, (A ∩ G.neighborFinset b).card := by
  have hf (a : V) (S : Finset V) :
      S ∩ G.neighborFinset a = S.filter (G.Adj a) := by
    ext x; simp [G.mem_neighborFinset]
  simp_rw [hf, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  simp only [G.adj_comm b a]

/-- The non-degree-two case for the two-common-neighbor property has the required
edge bound without using any edge labels. -/
theorem CommonTwo.dense_of_min_three (h : CommonTwo G)
    (hd : ∀ x, 3 ≤ G.degree x) : 2 * Fintype.card V - 3 ≤ G.edgeFinset.card := by
  classical
  have hds := G.sum_degrees_eq_twice_card_edges
  by_cases hn : Fintype.card V ≤ 6
  · have hh : 3 * Fintype.card V ≤ ∑ x, G.degree x := by
      simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset V)) (fun x _ => hd x)
    omega
  by_cases h4 : ∀ x, 4 ≤ G.degree x
  · have hh : 4 * Fintype.card V ≤ ∑ x, G.degree x := by
      simpa [Nat.mul_comm] using sum_le_sum (s := (univ : Finset V)) (fun x _ => h4 x)
    omega
  push Not at h4
  obtain ⟨x,hx⟩ := h4
  have hx3 : G.degree x = 3 := by have := hd x; omega
  let A := G.neighborFinset x
  let B := (insert x A)ᶜ
  have hAx : x ∉ A := by simp [A]
  have hAc : A.card = 3 := by simp [A,hx3]
  have hBc : B.card + 4 = Fintype.card V := by
    change (insert x A)ᶜ.card + 4 = _
    rw [card_compl, card_insert_of_notMem hAx, hAc]
    omega
  have hxd (b : V) (hb : b ∈ B) : x ≠ b ∧ ¬G.Adj x b := by
    have hh : b ∉ insert x A := mem_compl.1 hb
    refine ⟨?_,?_⟩
    · exact fun he => hh (by simp [←he])
    · exact fun he => hh (mem_insert_of_mem ((G.mem_neighborFinset x b).2 he))
  have hBA (b : V) (hb : b ∈ B) : 2 ≤ (A ∩ G.neighborFinset b).card := by
    obtain ⟨u,v,huv,hxu,hbu,hxv,hbv⟩ := h x b (hxd b hb).1 (hxd b hb).2
    have hsub : ({u,v} : Finset V) ⊆ A ∩ G.neighborFinset b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [A,hxu,hbu]
      · simp [A,hxv,hbv]
    simpa [huv] using card_le_card hsub
  have hAB : 2 * B.card ≤ ∑ a ∈ A, (B ∩ G.neighborFinset a).card := by
    rw [sum_neighbors_cross G]
    simpa [Nat.mul_comm] using sum_le_sum (fun b hb => hBA b hb)
  have hAd (a : V) (ha : a ∈ A) :
      1 + (B ∩ G.neighborFinset a).card ≤ G.degree a := by
    have hax : G.Adj a x := ((G.mem_neighborFinset x a).1 ha).symm
    have hsub : insert x (B ∩ G.neighborFinset a) ⊆ G.neighborFinset a := by
      intro z hz; simp only [mem_insert, mem_inter] at hz
      rcases hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).2 hax
      · exact hz.2
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem, G.card_neighborFinset_eq_degree] at hcard
    · omega
    · simp [B]
  have hAs : 3 + 2 * B.card ≤ ∑ a ∈ A, G.degree a := by
    have hh := sum_le_sum (fun a ha => hAd a ha)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hAc] at hh
    omega
  have hBs : 3 * B.card ≤ ∑ b ∈ B, G.degree b := by
    simpa [Nat.mul_comm] using sum_le_sum (fun b (_ : b ∈ B) => hd b)
  have hsplit : (∑ v, G.degree v) = 3 + (∑ a ∈ A, G.degree a) +
      (∑ b ∈ B, G.degree b) := by
    rw [← sum_add_sum_compl (insert x A),sum_insert hAx,hx3]
  omega

/-- Under the 2-common-neighbor constraint, any graph with fewer than
2n-3 edges is a complete bipartite graph with two hubs. -/
theorem CommonTwo.two_hubs_of_sparse (h : CommonTwo G) (hn : 3 ≤ Fintype.card V)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 3) :
    ∃ a b : V, a ≠ b ∧ ∀ u v : V,
       G.Adj u v ↔ ((u = a ∨ u = b) ∧ (v ≠ a ∧ v ≠ b)) ∨
                   ((v = a ∨ v = b) ∧ (u ≠ a ∧ u ≠ b)) := by
  classical
  have hlow : ∃ x, G.degree x < 3 := by
    by_contra! hh
    have := h.dense_of_min_three G hh
    omega
  obtain ⟨x,hx⟩ := hlow
  have hx2 : G.degree x = 2 := by have := h.degree_ge_two G hn x; omega
  obtain ⟨a,b,hab,hxa⟩ := card_eq_two.1 (by simpa using hx2 : (G.neighborFinset x).card = 2)
  let A : Finset V := {a,b}
  let B := Aᶜ
  have hA2 : A.card = 2 := by simp [A,hab]
  have hNB : G.neighborFinset x = A := hxa
  have hxb : x ∈ B := by simp [B,← hNB]
  have hadd (y : V) (hy : y ∈ B) : A ⊆ G.neighborFinset y := by
    by_cases hxy : x = y
    · subst y; rw [hNB]
    have hnxy : ¬G.Adj x y := by
      intro hh
      exact (mem_compl.1 hy) (hNB ▸ (G.mem_neighborFinset x y).2 hh)
    obtain ⟨c,d,hcd,hxc,hyc,hxd,hyd⟩ := h x y hxy hnxy
    have hc : c ∈ A := hNB ▸ (G.mem_neighborFinset x c).2 hxc
    have hd : d ∈ A := hNB ▸ (G.mem_neighborFinset x d).2 hxd
    have ht : ({c,d} : Finset V) ⊆ A := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hEq : ({c,d} : Finset V) = A :=
      eq_of_subset_of_card_le ht (by simp [hA2,hcd])
    rw [← hEq]
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).2 hyc
    · exact (G.mem_neighborFinset _ _).2 hyd
  have hBsub (y : V) (hy : y ∈ A) : B ⊆ G.neighborFinset y := by
    intro z hz
    exact (G.mem_neighborFinset y z).2 ((G.mem_neighborFinset z y).1 (hadd z hz hy)).symm
  let expect (y : V) := if y ∈ A then B.card else A.card
  have hle (y : V) : expect y ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    by_cases hy : y ∈ A
    · simpa [expect,hy] using card_le_card (hBsub y hy)
    · simpa [expect,hy] using card_le_card (hadd y (mem_compl.2 hy))
  have hsum : (∑ y, expect y) = 4 * (Fintype.card V - 2) := by
    rw [← sum_add_sum_compl A]
    have h1 : (∑ y ∈ A, expect y) = 2 * B.card := by
      trans ∑ _y ∈ A, B.card
      · apply sum_congr rfl
        intro y hy
        simp [expect,hy]
      · simp [hA2]
    have h2 : (∑ y ∈ B, expect y) = B.card * 2 := by
      trans ∑ _y ∈ B, A.card
      · apply sum_congr rfl
        intro y hy
        simp [expect,mem_compl.1 hy]
      · simp [hA2]
    change (∑ y ∈ A, expect y) + (∑ y ∈ B, expect y) = _
    rw [h1,h2]
    simp [B,card_compl,hA2]
    omega
  have hds := G.sum_degrees_eq_twice_card_edges
  have heq (y : V) : expect y = G.degree y := by
    by_contra hh
    have hlt : expect y < G.degree y := lt_of_le_of_ne (hle y) hh
    have hsumlt : (∑ z, expect z) < ∑ z, G.degree z :=
      sum_lt_sum (fun z _ => hle z) ⟨y, mem_univ y, hlt⟩
    omega
  have hneigh (y : V) : G.neighborFinset y = if y ∈ A then B else A := by
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy]
      apply (eq_of_subset_of_card_le (hBsub y hy) _).symm
      rw [G.card_neighborFinset_eq_degree,← heq]
      simp [expect,hy]
    · rw [ite_eq_right hy]
      apply (eq_of_subset_of_card_le (hadd y (mem_compl.2 hy)) _).symm
      rw [G.card_neighborFinset_eq_degree,← heq]
      simp [expect,hy]
  refine ⟨a,b,hab,?_⟩
  intro u v
  rw [← G.mem_neighborFinset, hneigh]
  by_cases hu : u ∈ A
  · rw [ite_eq_left hu]
    simp only [B, A, mem_compl, mem_insert, mem_singleton, not_or] at hu ⊢
    tauto
  · rw [ite_eq_right hu]
    simp only [A, mem_insert, mem_singleton, not_or] at hu ⊢
    tauto

end OrderedDiamondFamily

