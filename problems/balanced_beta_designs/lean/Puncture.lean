module

public import problems.balanced_beta_designs.lean.Distance

@[expose] public section
namespace BalancedBeta
variable {α : Type*} [DecidableEq α]

/-- The β(R) partition condition in a balanced universe of 2k points.
The separation condition allows maximum intersection at most k-2R; the
original parameter d=k-2R also requires equality for some distinct pair. -/
def Beta (U : Finset α) (k R : ℕ) (C : Family α) : Prop :=
  U.card = 2*k ∧ C ⊆ verts U k ∧
  (∀ B∈C, ∀ D∈C, B≠D → 2*R ≤ dist B D) ∧
  ∀ X∈verts U (k-1), ∃! B, B∈C ∧ k-R ≤ (X∩B).card

def ComplementClosed (U : Finset α) (C : Family α) : Prop :=
  ∀ B∈C, U\B∈C

def Nontrivial (C : Family α) : Prop :=
  ∃ B∈C, ∃ D∈C, B≠D ∧ 0 < (B∩D).card

/-- The actual graph-theoretic perfect-code condition, not Johnson distance. -/
def PerfectOdd (W : Finset α) (m R : ℕ) (P : Family α) : Prop :=
  W.card = 2*m+1 ∧ P⊆verts W m ∧
  ∀ X∈verts W m, ∃! c, c∈P ∧ NearOdd W m R X c

def puncture (p : α) (C : Family α) : Family α :=
  (C.filter (fun B => p∈B)).image (fun B => B.erase p)

theorem mem_puncture {p : α} {C : Family α} {c : Finset α} :
    c∈puncture p C ↔ p∉c ∧ insert p c∈C := by
  constructor
  · intro h
    obtain ⟨B,hB,he⟩ := Finset.mem_image.mp h
    obtain ⟨hBC,hpB⟩ := Finset.mem_filter.mp hB
    subst c
    exact ⟨Finset.notMem_erase p B,by simpa [Finset.insert_erase hpB] using hBC⟩
  · rintro ⟨hnp,hC⟩
    exact Finset.mem_image.mpr ⟨insert p c,Finset.mem_filter.mpr ⟨hC,Finset.mem_insert_self _ _⟩,
      by simp [hnp]⟩

theorem puncture_subset {U : Finset α} {k p R C} (h : Beta U k R C) (_hp : p∈U) :
    puncture p C ⊆ verts (U.erase p) (k-1) := by
  intro c hc
  obtain ⟨B,hB,he⟩ := Finset.mem_image.mp hc
  obtain ⟨hBC,hpB⟩ := Finset.mem_filter.mp hB
  obtain ⟨hBU,hBc⟩ := mem_verts.mp (h.2.1 hBC)
  subst c
  refine mem_verts.mpr ⟨?_,by rw [Finset.card_erase_of_mem hpB,hBc]⟩
  intro x hx
  simp only [Finset.mem_erase] at *
  exact ⟨hx.1,hBU hx.2⟩

theorem card_punctured_ground {U : Finset α} {k p R C} (hk : 1≤k)
    (h : Beta U k R C) (hp : p∈U) : (U.erase p).card = 2*(k-1)+1 := by
  rw [Finset.card_erase_of_mem hp,h.1]; omega

theorem insert_block_inter {p : α} {X c : Finset α} (hpX : p∉X) :
    X∩insert p c = X∩c := by
  ext a
  simp only [Finset.mem_inter,Finset.mem_insert]
  constructor
  · rintro ⟨hX, h|hc⟩
    · exact (hpX (h ▸ hX)).elim
    · exact ⟨hX,hc⟩
  · tauto

theorem block_compl_inter {p : α} {U X c : Finset α} (hX : X⊆U) (hpX : p∉X) :
    X∩(U\insert p c) = X\c := by
  ext a
  simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert]
  constructor
  · tauto
  · rintro ⟨hXa,hca⟩
    exact ⟨hXa,hX hXa,by rintro (he|he); exact hpX (he ▸ hXa); exact hca he⟩

theorem odd_hit_iff {p : α} {U X c : Finset α} {k R : ℕ}
    (hR : 0<R) (hk : 1≤k) (hp : p∈U) (hUc : U.card=2*k)
    (hX : X∈verts (U.erase p) (k-1)) (hc : c∈verts (U.erase p) (k-1)) :
    NearOdd (U.erase p) (k-1) R X c ↔
      k-R ≤ (X∩insert p c).card ∨ k-R ≤ (X∩(U\insert p c)).card := by
  have hW : (U.erase p).card=2*(k-1)+1 := by rw [Finset.card_erase_of_mem hp,hUc]; omega
  have hxU := (mem_verts.mp hX).1.trans (Finset.erase_subset _ _)
  have hpx : p∉X := fun hmem => Finset.notMem_erase p U ((mem_verts.mp hX).1 hmem)
  rw [near_odd_iff hW hR hX hc, insert_block_inter hpx, block_compl_inter hxU hpx]
  have H := dist_inter X c
  have HX := (mem_verts.mp hX).2
  change (dist X c < R ∨ (X∩c).card < R) ↔ _ ≤ _ ∨ _ ≤ dist X c
  omega

def centre (U : Finset α) (p : α) (B : Finset α) : Finset α :=
  if p∈B then B.erase p else (U\B).erase p

theorem centre_mem {U : Finset α} {C : Family α} {p : α} (hp : p∈U)
    (hcc : ComplementClosed U C) {B : Finset α} (hB : B∈C) : centre U p B∈puncture p C := by
  unfold centre
  split_ifs with h
  · exact Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,h⟩,rfl⟩
  · exact Finset.mem_image.mpr ⟨U\B,Finset.mem_filter.mpr ⟨hcc B hB,Finset.mem_sdiff.mpr ⟨hp,h⟩⟩,rfl⟩

theorem centre_fibre {U B : Finset α} {p : α} (hp : p∈U) (hBU : B⊆U) :
    B = insert p (centre U p B) ∨ B = U\insert p (centre U p B) := by
  unfold centre
  split_ifs with h
  · exact Or.inl (Finset.insert_erase h).symm
  · right
    rw [Finset.insert_erase (Finset.mem_sdiff.mpr ⟨hp,h⟩)]
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · intro ha; exact ⟨hBU ha,by tauto⟩
    · tauto

theorem centre_insert {U c : Finset α} {p : α} (hpc : p∉c) :
    centre U p (insert p c) = c := by simp [centre,hpc]

theorem centre_complement {U c : Finset α} {p : α} (hp : p∈U) (hpc : p∉c)
    (hcU : c⊆U) : centre U p (U\insert p c) = c := by
  have H : U\(U\insert p c) = insert p c := by
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_insert]
    constructor
    · tauto
    · rintro (he|he)
      · exact ⟨he ▸ hp,by tauto⟩
      · exact ⟨hcU he,by tauto⟩
  simp [centre,H,hpc]

theorem beta_puncture_perfect {U : Finset α} {k R : ℕ} {C : Family α} {p : α}
    (hR : 0<R) (hk : 1≤k) (h : Beta U k R C) (hp : p∈U)
    (hcc : ComplementClosed U C) : PerfectOdd (U.erase p) (k-1) R (puncture p C) := by
  refine ⟨card_punctured_ground hk h hp,puncture_subset h hp,?_⟩
  intro X hX
  have hX' : X∈verts U (k-1) := mem_verts.mpr
    ⟨(mem_verts.mp hX).1.trans (Finset.erase_subset _ _),(mem_verts.mp hX).2⟩
  obtain ⟨B,hB,huniq⟩ := h.2.2.2 X hX'
  let c := centre U p B
  have hc : c∈puncture p C := centre_mem hp hcc hB.1
  have hcv := puncture_subset h hp hc
  have hHit := (odd_hit_iff hR hk hp h.1 hX hcv)
  refine ⟨c,⟨hc,hHit.mpr ?_⟩,?_⟩
  · have hf := centre_fibre hp (mem_verts.mp (h.2.1 hB.1)).1
    rcases hf with he|he
    · left; rw [←he]; exact hB.2
    · right; rw [←he]; exact hB.2
  · intro e he
    obtain ⟨hep,heB⟩ := mem_puncture.mp he.1
    have heU := (mem_verts.mp (h.2.1 heB)).1
    have he' := (odd_hit_iff hR hk hp h.1 hX (puncture_subset h hp he.1)).mp he.2
    rcases he' with hb|hb
    · have hEq := huniq (insert p e) ⟨heB,hb⟩
      exact (centre_insert (U:=U) hep).symm.trans (congrArg (centre U p) hEq)
    · have hEq := huniq (U\insert p e) ⟨hcc _ heB,hb⟩
      exact (centre_complement hp hep (fun a ha => heU (Finset.mem_insert_of_mem ha))).symm.trans
        (congrArg (centre U p) hEq)

theorem puncture_nontrivial {U : Finset α} {k R : ℕ} {C : Family α} {p : α}
    (h : Beta U k R C) (hp : p∈U) (hcc : ComplementClosed U C) (hn : Nontrivial C) :
    2 ≤ (puncture p C).card := by
  obtain ⟨B,hB,D,hD,hne,hInt⟩ := hn
  have hBmem := centre_mem hp hcc hB
  have hDmem := centre_mem hp hcc hD
  have hne' : centre U p B ≠ centre U p D := by
    intro he
    have hBf := centre_fibre hp (mem_verts.mp (h.2.1 hB)).1
    have hDf := centre_fibre hp (mem_verts.mp (h.2.1 hD)).1
    rw [←he] at hDf
    rcases hBf with hb|hb <;> rcases hDf with hd|hd
    · exact hne (hb.trans hd.symm)
    · rw [hb,hd,Finset.inter_sdiff_self,Finset.card_empty] at hInt; omega
    · rw [hb,hd,Finset.inter_comm,Finset.inter_sdiff_self,Finset.card_empty] at hInt; omega
    · exact hne (hb.trans hd.symm)
  have hsub : {centre U p B,centre U p D} ⊆ puncture p C := by
    simp [Finset.insert_subset_iff,hBmem,hDmem]
  have H := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem, hne'] using H

end BalancedBeta
