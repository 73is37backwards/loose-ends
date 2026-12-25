module

public import problems.eberhard_nonschurian_cameron.lean.VertexCounts

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Johnson
variable {m k : ℕ}

/-- An equivalence containing all single swaps of k-subsets is the universal relation. -/
theorem one_swap_generates (R : Vertex m k → Vertex m k → Prop) (hR : Equivalence R)
    (step : ∀ x y, (dist x y).val = 1 → R x y) (x y : Vertex m k) : R x y := by
  classical
  by_cases he : x = y
  · subst y; exact hR.refl _
  have hn : ¬ x.1 ⊆ y.1 := by
    intro h; exact he (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [x.2,y.2])))
  have hn' : ¬ y.1 ⊆ x.1 := by
    intro h; exact (Ne.symm he) (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [x.2,y.2])))
  obtain ⟨a,ha⟩ := Finset.sdiff_nonempty.mpr hn
  obtain ⟨b,hb⟩ := Finset.sdiff_nonempty.mpr hn'
  obtain ⟨ax,ay⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨by',bx⟩ := Finset.mem_sdiff.mp hb
  have ab : a ≠ b := by rintro rfl; exact bx ax
  let zset := insert b (x.1.erase a)
  have hc : zset.card = k := by
    have hh : b ∉ x.1.erase a := fun h => bx (Finset.mem_of_mem_erase h)
    simp only [zset,Finset.card_insert_of_notMem hh,Finset.card_erase_of_mem ax,x.2]
    have hk : 0 < k := by rw [← x.2]; exact Finset.card_pos.mpr ⟨a,ax⟩
    omega
  let z : Vertex m k := ⟨zset,hc⟩
  have hxz : (dist x z).val = 1 := by
    change (x.1 \ zset).card = 1
    have eq : x.1 \ zset = {a} := by
      ext i
      simp only [zset,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,Finset.mem_singleton]
      by_cases h : i = a <;> aesop
    rw [eq,Finset.card_singleton]
  have dec : (dist z y).val < (dist x y).val := by
    change (zset \ y.1).card < (x.1 \ y.1).card
    have eq : zset \ y.1 = (x.1 \ y.1).erase a := by
      ext i
      simp only [zset,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      aesop
    rw [eq,Finset.card_erase_of_mem ha]
    have hp := Finset.card_pos.mpr ⟨a,ha⟩; omega
  exact hR.trans (step x z hxz) (one_swap_generates R hR step z y)
termination_by (dist x y).val

/-- At every prescribed positive distance from the endpoints of a single swap
there is a common Johnson neighbor, even at distance k. -/
theorem common_at_distance (hm : 2*k+1 ≤ m) (x y : Vertex m k) (hxy : (dist x y).val = 1)
    (j : Fin (k+1)) (hj : 0 < j.val) :
    ∃ z : Vertex m k, dist x z = j ∧ dist y z = j := by
  classical
  have hint : (x.1 ∩ y.1).card+1 = k := by
    have h := Finset.card_inter_add_card_sdiff x.1 y.1
    change _ + (dist x y).val = _ at h
    simpa [hxy,x.2] using h
  have hun : (x.1 ∪ y.1).card = k+1 := by
    have h := Finset.card_union_add_card_inter x.1 y.1
    rw [x.2,y.2] at h; omega
  have hin : k-j.val ≤ (x.1 ∩ y.1).card := by omega
  have hout : j.val ≤ ((Finset.univ : Finset (Fin m)) \ (x.1 ∪ y.1)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hun]; omega
  obtain ⟨A,hA,hca⟩ := Finset.exists_subset_card_eq hin
  obtain ⟨B,hB,hcb⟩ := Finset.exists_subset_card_eq hout
  have ax : A ⊆ x.1 := fun i hi => (Finset.mem_inter.mp (hA hi)).1
  have ay : A ⊆ y.1 := fun i hi => (Finset.mem_inter.mp (hA hi)).2
  have bx : Disjoint x.1 B := Finset.disjoint_left.mpr fun i hi hb =>
    (Finset.mem_sdiff.mp (hB hb)).2 (Finset.mem_union.mpr (Or.inl hi))
  have by' : Disjoint y.1 B := Finset.disjoint_left.mpr fun i hi hb =>
    (Finset.mem_sdiff.mp (hB hb)).2 (Finset.mem_union.mpr (Or.inr hi))
  have hc : (A∪B).card = k := by
    rw [Finset.card_union_of_disjoint (bx.mono_left ax),hca,hcb]; omega
  refine ⟨⟨A∪B,hc⟩,?_,?_⟩
  all_goals
    apply Fin.ext
    rw [dist]
    dsimp only
  · have eq : x.1 \ (A∪B) = x.1 \ A := by
      ext i; simp only [Finset.mem_sdiff,Finset.mem_union,not_or]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Finset.disjoint_left.mp bx h.1⟩⟩
    rw [eq,Finset.card_sdiff_of_subset ax,x.2,hca]; omega
  · have eq : y.1 \ (A∪B) = y.1 \ A := by
      ext i; simp only [Finset.mem_sdiff,Finset.mem_union,not_or]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Finset.disjoint_left.mp by' h.1⟩⟩
    rw [eq,Finset.card_sdiff_of_subset ay,y.2,hca]; omega

/-- Any distance is realized from any prescribed first vertex. -/
theorem distance_from (hm : 2*k ≤ m) (x : Vertex m k) (j : Fin (k+1)) :
    ∃ z : Vertex m k, dist x z = j := by
  obtain ⟨u,v,huv⟩ := dist_exists hm j
  have he : dist u u = dist x x := by apply Fin.ext; simp [dist]
  obtain ⟨σ,hσ,_,hD⟩ := pair_homogeneous u u x x he
  refine ⟨σ v,?_⟩
  rw [← hσ,hD,huv]

end Cameron.Johnson

