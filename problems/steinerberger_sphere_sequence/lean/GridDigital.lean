module

public import problems.steinerberger_sphere_sequence.lean.DyadicSequence
public import problems.steinerberger_sphere_sequence.lean.GridCells

@[expose] public section


namespace SphereSequence.GridDigital
open GridCells
open scoped BigOperators

/-- The four offsets in the actual aligned block belonging to a specified cell. -/
def samples (l m:ℕ) (i:CellIdx (2^m)) : Finset ℕ := cellIndices l m i.1.val i.2.val

theorem mem_samples (l m k:ℕ) (i:CellIdx (2^m)) :
    k∈samples l m i ↔ k<4^(m+1) ∧ parameterReal (l*4^(m+1)+k) ∈ cell (2^m) i := by
  rw [samples,mem_cellIndices_real]
  simp only [inCellReal,cell,Set.mem_prod,Set.mem_Ioo,lo,hi]
  tauto

theorem samples_card (l m:ℕ) (i:CellIdx (2^m)) : (samples l m i).card=4 :=
  cellIndices_card l m _ _ i.1.isLt i.2.isLt

theorem samples_first_moment (l m:ℕ) (i:CellIdx (2^m)) :
    (∑ k ∈ samples l m i, (parameterReal (l*4^(m+1)+k)).1)=4*(midpoint (2^m) i).1 ∧
    (∑ k ∈ samples l m i, (parameterReal (l*4^(m+1)+k)).2)=4*(midpoint (2^m) i).2 := by
  obtain ⟨h1,h2⟩ := cellIndices_real_first_moment l m i.1.val i.2.val i.1.isLt i.2.isLt
  exact ⟨by simpa only [samples,GridCells.midpoint,middle,← mul_div_assoc] using h1,
    by simpa only [samples,GridCells.midpoint,middle,← mul_div_assoc] using h2⟩

theorem samples_disjoint (l m:ℕ) : Pairwise (fun i j:CellIdx (2^m) => Disjoint (samples l m i) (samples l m j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  exact Set.disjoint_left.mp (cells_disjoint (2^m) hij) ((mem_samples l m k i).mp hk).2 ((mem_samples l m k j).mp hk').2

theorem samples_partition (l m:ℕ) : Finset.univ.biUnion (samples l m)=Finset.range (4^(m+1)) := by
  ext k
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_range]
  constructor
  · rintro ⟨i,hi⟩; exact ((mem_samples l m k i).mp hi).1
  · intro hk
    obtain ⟨ij,hij,_⟩ := aligned_block_real_cell_unique l m k hk
    let i : CellIdx (2^m) := (⟨ij.1,hij.1⟩,⟨ij.2,hij.2.1⟩)
    have hc : inCellReal (2^m) i.1.val i.2.val (parameterReal (l*4^(m+1)+k)) := hij.2.2
    exact ⟨i,(mem_cellIndices_real l m _ _ k).mpr ⟨hk,hc⟩⟩

/-- Every finite sum over the actual aligned block can be partitioned cellwise. -/
theorem sum_samples {A:Type*} [AddCommMonoid A] (l m:ℕ) (f:ℕ→A) :
    (∑ k ∈ Finset.range (4^(m+1)), f k)=∑ i : CellIdx (2^m), ∑ k∈samples l m i, f k := by
  rw [← samples_partition l m, Finset.sum_biUnion]
  exact fun a _ b _ hab => samples_disjoint l m hab

#print axioms samples_card
#print axioms samples_first_moment
#print axioms samples_partition
#print axioms sum_samples
end SphereSequence.GridDigital
