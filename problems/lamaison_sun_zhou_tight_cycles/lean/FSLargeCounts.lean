module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainLists
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeOrder
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

def fsResidueSet (d K N : ℕ) (i : Fin (d*N)) (C : Finset ℕ) : Finset (Fin (d*N)) :=
  (edge (d*K) i).filter (fun v=>v.val%d∈C)

theorem fsSingleResidue_card {d K N c : ℕ} (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N)
    (hc' : c<d) (i : Fin (d*N)) : (fsResidueSet d K N i {c}).card=K := by
  let L := fsSegment d N K c 0 N
  let A := L.filter (fun v => decide (fsInWindow (d*N) (d*K) i.val v))
  have he : (fsResidueSet d K N i {c}).image Fin.val=A.toFinset := by
    ext v
    simp only [mem_image,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,A]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hxe,hxc⟩ := mem_filter.mp hx
      have H : x.val%d=c := mem_singleton.mp hxc
      exact ⟨fsSegment_full_mem hN hc hc' x.isLt H, (fs_window_edge (Nat.mul_le_mul_left d (Nat.le_of_lt hKN)) i x).2 hxe⟩
    · rintro ⟨hv,hw⟩
      let x : Fin (d*N) := ⟨v,fsSegment_vertex_bound hN hc' hv⟩
      have H := fsSegment_vertex_residue hc' hv
      refine ⟨x,mem_filter.mpr ⟨(fs_window_edge (Nat.mul_le_mul_left d (Nat.le_of_lt hKN)) i x).1 hw,mem_singleton.mpr H⟩,rfl⟩
  have E := congrArg Finset.card he
  rw [card_image_of_injective _ Fin.val_injective,List.toFinset_card_of_nodup] at E
  · change (fsResidueSet d K N i {c}).card=fsListCount (d*N) (d*K) i.val L at E
    rw [fsListCount_segment,fsSegment_full hN hKN hc' i.isLt] at E
    exact E
  · exact (fsSegment_nodup (a:=0) hc hc' le_rfl).filter _

theorem fsResidueSet_card {d K N : ℕ} (hN : 0<N) (hKN : K<N) (hc : Nat.Coprime K N)
    (i : Fin (d*N)) (C : Finset ℕ) (hC : ∀ c∈C,c<d) :
    (fsResidueSet d K N i C).card=K*C.card := by
  have E : fsResidueSet d K N i C = C.biUnion (fun c=>fsResidueSet d K N i {c}) := by
    ext x
    simp only [fsResidueSet,mem_filter,mem_biUnion,mem_singleton]
    constructor
    · rintro ⟨hx,hc⟩
      exact ⟨x.val%d,hc,hx,rfl⟩
    · rintro ⟨c,hc,hx,rfl⟩
      exact ⟨hx,hc⟩
  rw [E,card_biUnion]
  · rw [sum_congr rfl (fun c h=>fsSingleResidue_card hN hKN hc (hC c h) i)]
    simp [Nat.mul_comm]
  · intro a ha b hb hab
    apply disjoint_left.mpr
    intro x hxa hxb
    have H := mem_singleton.mp (mem_filter.mp hxa).2
    have J := mem_singleton.mp (mem_filter.mp hxb).2
    exact hab (H.symm.trans J)

/-- The selected vertices of a fixed quotient row and class set. -/
def fsRowSet (d K N : ℕ) (i : Fin (d*N)) (q : ℕ) (C : Finset ℕ) : Finset (Fin (d*N)) :=
  (edge (d*K) i).filter (fun v=>v.val/d=q ∧ v.val%d∈C)

theorem fsRowSet_card {d K N q : ℕ} (hd : 0<d) (_hN : 0<N) (hKN : K≤N) (hq : q<N)
    (i : Fin (d*N)) (C : Finset ℕ) (hC : ∀ c∈C,c<d) :
    (fsRowSet d K N i q C).card=(C.filter (fun c=>fsInWindow (d*N) (d*K) i.val (d*q+c))).card := by
  let U := C.filter (fun c=>fsInWindow (d*N) (d*K) i.val (d*q+c))
  have he : (fsRowSet d K N i q C).image (fun x=>x.val%d)=U := by
    ext c
    simp only [mem_image,U,mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hxe,hxq,hxc⟩ := mem_filter.mp hx
      refine ⟨hxc,?_⟩
      have H := Nat.div_add_mod x.val d
      rw [hxq] at H
      rw [H]
      exact (fs_window_edge (Nat.mul_le_mul_left d hKN) i x).2 hxe
    · rintro ⟨hC',hw⟩
      let x : Fin (d*N) := ⟨d*q+c,by
        have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hq)
        rw [Nat.mul_succ] at H
        have J := hC _ hC'
        omega⟩
      have hxc : x.val%d=c := by dsimp [x]; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (hC _ hC')]
      have hxq : x.val/d=q := by dsimp [x]; rw [Nat.mul_add_div hd,Nat.div_eq_of_lt (hC _ hC'),Nat.add_zero]
      exact ⟨x,mem_filter.mpr ⟨(fs_window_edge (Nat.mul_le_mul_left d hKN) i x).1 hw,hxq,hxc ▸ hC'⟩,hxc⟩
  have H := congrArg Finset.card he
  rw [card_image_of_injOn] at H
  · exact H
  · intro a ha b hb hab
    obtain ⟨_,haq,_⟩ := mem_filter.mp ha
    obtain ⟨_,hbq,_⟩ := mem_filter.mp hb
    apply Fin.ext
    change a.val%d=b.val%d at hab
    have h1 := Nat.div_add_mod a.val d
    have h2 := Nat.div_add_mod b.val d
    rw [haq,hab,←hbq] at h1
    exact h1.symm.trans h2

/-- Exact rank bounds when a vertex is minimal/maximal of its absolute block
in an actual window. The count outside the block is sufficient; a full
rank tape need not enumerate diagonal entries. -/
theorem fsRankCount_eq_of_filter {n : ℕ} {Q : ℕ→ℕ} (E : Finset (Fin n)) (v : Fin n)
    (A : Finset (Fin n)) (H : ∀ x : Fin n, x∈A ↔ x∈E ∧ Q x.val<Q v.val) :
    rankCount (fsKeyRank n Q) E v=A.card := by
  rw [fsKeyRank_count]
  congr 1
  ext x
  rw [mem_filter,H]

end LSZTightCycles.GeneralCycle
