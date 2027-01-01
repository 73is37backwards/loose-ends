module
public import problems.erdos_nathanson_squarefree_oscillation.lean.ReservoirFinite
@[expose] public section
namespace SquarefreeOscillation
open scoped BigOperators

noncomputable def crossPairs (h : ℕ) (S : Set ℕ) (m n : ℕ) :=
  ((reps h S m) ×ˢ (reps h S n)).filter (fun z => ¬Disjoint z.1 z.2)

def crossVertices (p : Finset ℕ × Finset ℕ) := p.1 ∪ p.2

/-- ENT (1995), Lemma 5(ii), is a bound on this packing number, not on all pairs. -/
def DisjointOverlapBound (h : ℕ) (S : Set ℕ) : Prop :=
  ∃ k : ℕ, ∀ m n : ℕ, m < n → ∀ A ⊆ crossPairs h S m n,
    (A : Set _).PairwiseDisjoint crossVertices → A.card ≤ k

private theorem rep_card {h n : ℕ} {S : Set ℕ} {t : Finset ℕ} (ht : t ∈ reps h S n) :
    t.card = h := by
  classical
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2

private theorem neighborhood_card {h n y c : ℕ} {S : Set ℕ}
    (hi : ∀ n a, (incident h S n a).card ≤ c) :
    ((incident h S n y).biUnion id).card ≤ c*h := by
  classical
  calc
    _ ≤ ∑ t ∈ incident h S n y, t.card := Finset.card_biUnion_le
    _ = (incident h S n y).card*h := by
      rw [← Finset.sum_const_nat (m := h) (s := incident h S n y)]
      intro t ht
      exact rep_card (Finset.mem_filter.mp ht).1
    _ ≤ _ := Nat.mul_le_mul_right _ (hi _ _)

/-- The union of any maximum packing hits every overlap pair. Combining this with
    bounded incidence proves the support bound without any transitivity argument. -/
theorem commonSupport_of_disjointOverlap {h : ℕ} {S : Set ℕ}
    (Hinc : ∃ c : ℕ, ∀ n a, (incident h S n a).card ≤ c)
    (Hpack : DisjointOverlapBound h S) :
    ∃ d : ℕ, ∀ m n, m ≠ n → ((support h S m) ∩ (support h S n)).card ≤ d := by
  classical
  obtain ⟨c,hc⟩ := Hinc
  obtain ⟨b,hb⟩ := Hpack
  refine ⟨b*(2*h)*(2*(c*h)), ?_⟩
  have H (m n : ℕ) (hmn : m<n) :
      ((support h S m) ∩ (support h S n)).card ≤ b*(2*h)*(2*(c*h)) := by
    let P := crossPairs h S m n
    let F : Finset (Finset (Finset ℕ × Finset ℕ)) := P.powerset.filter (fun (A : Finset (Finset ℕ × Finset ℕ)) => (A : Set _).PairwiseDisjoint crossVertices)
    have H0 : ∅ ∈ F := by simp [F]
    obtain ⟨A,hAF,hmax⟩ := Finset.exists_max_image F Finset.card ⟨_,H0⟩
    obtain ⟨hAP,hAd⟩ := Finset.mem_filter.mp hAF
    have hAP' := Finset.mem_powerset.mp hAP
    have hAc := hb m n hmn A hAP' hAd
    let U := A.biUnion crossVertices
    have hit (p : Finset ℕ × Finset ℕ) (hp : p ∈ P) : ¬Disjoint (crossVertices p) U := by
      intro hd
      have hp' := Finset.mem_filter.mp hp
      have hy : (crossVertices p).Nonempty := by
        obtain ⟨x,h1,-⟩ := Finset.not_disjoint_iff.mp hp'.2
        exact ⟨x,Finset.mem_union.mpr (Or.inl h1)⟩
      have hpA : p ∉ A := by
        intro h
        obtain ⟨x,hx⟩ := hy
        exact Finset.disjoint_left.mp hd hx (Finset.mem_biUnion.mpr ⟨p,h,hx⟩)
      have hd' : ((insert p A : Finset _) : Set _).PairwiseDisjoint crossVertices := by
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hAd, ?_⟩
        intro a ha _
        exact Finset.disjoint_left.mpr (fun x hx hy => Finset.disjoint_left.mp hd hx
          (Finset.mem_biUnion.mpr ⟨a,ha,hy⟩))
      have hF : insert p A ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hAP'),hd'⟩
      have Hmax := hmax _ hF
      rw [Finset.card_insert_of_notMem hpA] at Hmax
      omega
    have Ucard : U.card ≤ b*(2*h) := by
      calc
        U.card ≤ ∑ p ∈ A, (crossVertices p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ A, 2*h := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_product.mp (Finset.mem_filter.mp (hAP' hp)).1
          calc
            _ ≤ p.1.card+p.2.card := Finset.card_union_le _ _
            _ = _ := by rw [rep_card hp'.1, rep_card hp'.2]; omega
        _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*h) hAc
    let nb := fun y => (incident h S m y).biUnion id ∪ (incident h S n y).biUnion id
    have sub : support h S m ∩ support h S n ⊆ U.biUnion nb := by
      intro x hx
      obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
      obtain ⟨u,hu,xu⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).2
      have hp : (t,u) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,hu⟩,
        Finset.not_disjoint_iff.mpr ⟨x,xt,xu⟩⟩
      obtain ⟨y,hy,hyU⟩ := Finset.not_disjoint_iff.mp (hit (t,u) hp)
      refine Finset.mem_biUnion.mpr ⟨y,hyU,Finset.mem_union.mpr ?_⟩
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,hy⟩,xt⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hy⟩,xu⟩)
    calc
      _ ≤ (U.biUnion nb).card := Finset.card_le_card sub
      _ ≤ ∑ y ∈ U, (nb y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ U, 2*(c*h) := by
        apply Finset.sum_le_sum
        intro y _
        calc
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ c*h+c*h := Nat.add_le_add (neighborhood_card hc) (neighborhood_card hc)
          _ = _ := by omega
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*(c*h)) Ucard
  intro m n hmn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · exact H _ _ hlt
  · simpa only [Finset.inter_comm] using H n m hgt
end SquarefreeOscillation
