module
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionReservoir
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionStages
public import problems.erdos_nathanson_squarefree_oscillation.lean.PartitionResults
@[expose] public section

namespace SquarefreeOscillation

/-- The two colors of a single dense host can simultaneously obey the
absolute finite-exchange law. All additions, even outside the host, are allowed. -/
theorem dense_host_partition {h : ℕ} (hh : 3≤h) {E : Set ℕ} (hd : Dense E)
    (J : JansonHalf) (ET : PublishedETModel h) : OscillatingPartition h E := by
  obtain ⟨A,B,hA,hB,hAB,hRA,hRB,hdA,hdB⟩ := two_reservoirs (by omega : 2≤h) hd J ET
  let X : Bool → Set ℕ := fun c => if c then A else B
  have hXE (c : Bool) : X c ⊆ E := by cases c <;> simp [X,hA,hB]
  have hDisj (c : Bool) : Disjoint (X c) (X (!c)) := by
    cases c
    · simpa [X] using hAB.symm
    · simpa [X] using hAB
  have hres (c : Bool) : Reservoir h (X c) := by cases c <;> simp [X,hRA,hRB]
  have hdX (c : Bool) : Dense (E \ X c) := by cases c <;> simp [X,hdA,hdB]
  have hp (c : Bool) (V T : Finset ℕ) (B : ℕ) (hTV : T⊆V) :
      ∃ w > h*B, Nonempty (Packet h (E \ X (!c)) (X c) V T w B) :=
    packets_for_target hh (dense_balanced _ (h-1) (by omega) (hdX (!c))) (hres c) V T B hTV
  exact partition_of_packets hh hXE hDisj hres hp

/-- Simultaneous absolute oscillation within the positive squarefree integers. -/
theorem squarefree_partition (h : ℕ) (hh : 3≤h) (J : JansonHalf) (ET : PublishedETModel h) :
    OscillatingPartition h {n : ℕ | 0<n ∧ Squarefree n} :=
  dense_host_partition hh squarefree_dense J ET

/-- Exact higher-order simultaneous oscillation problem posed in Nathanson (1977),
    p.219; also the fourth question in Nathanson (2015), p.142. -/
theorem nathanson_1977_partition (h : ℕ) (hh : 3≤h) (J : JansonHalf) (ET : PublishedETModel h) :
    OscillatingPartition h Set.univ := by
  apply dense_host_partition hh _ J ET
  refine ⟨1,by norm_num,0,?_⟩
  intro n _
  simp [initialSegment]

/-- In particular, Nathanson's alternating-transfer rule keeps the
    minimal/maximal pair and reverses the orientation at every transfer. -/
theorem nathanson_1977_singleton_transfer (h : ℕ) (hh : 3≤h) (J : JansonHalf) (ET : PublishedETModel h) :
    ∃ A B : Set ℕ, A∪B=Set.univ ∧ Disjoint A B ∧ Oscillation h 1 A ∧ Oscillation h 0 B ∧
      ∀ a∈A, (A \ {a}) ∪ (B ∪ {a})=Set.univ ∧ Disjoint (A \ {a}) (B ∪ {a}) ∧
        Oscillation h 0 (A \ {a}) ∧ Oscillation h 1 (B ∪ {a}) ∧
        IsMaximalNonbasis h (A \ {a}) ∧ IsMinimalBasis h (B ∪ {a}) := by
  obtain ⟨A,B,hU,hD,hA,hB⟩ := nathanson_1977_partition h hh J ET
  refine ⟨A,B,hU,hD,hA,hB,?_⟩
  intro a ha
  have H := finite_exchange_reverse hU hD hA hB (F:={a}) (G:=∅) (by simpa) (by simp) (by simp)
  simpa using H

end SquarefreeOscillation
