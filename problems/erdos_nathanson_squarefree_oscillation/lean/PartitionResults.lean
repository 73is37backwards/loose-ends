module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Results
@[expose] public section

namespace SquarefreeOscillation

/-- Both sides of the same partition obey the absolute exchange criterion. -/
def OscillatingPartition (h : ℕ) (E : Set ℕ) : Prop :=
  ∃ A B : Set ℕ, A ∪ B = E ∧ Disjoint A B ∧ Oscillation h 1 A ∧ Oscillation h 0 B

theorem rebase_oscillation {h s t : ℕ} {A : Set ℕ} (H : Oscillation h s A)
    {F G : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ A) (hG : Disjoint (↑G : Set ℕ) A)
    (ht : t + F.card = s + G.card) :
    Oscillation h t ((A \ ↑F) ∪ ↑G) := by
  classical
  intro U V hU hV
  let R := (F \ V) ∪ (U \ G)
  let S := (G \ U) ∪ (V \ F)
  have f_ng (x : ℕ) (hx : x ∈ F) : x ∉ G := by
    intro hg
    exact Set.disjoint_left.mp hG hg (hF hx)
  have f_nu (x : ℕ) (hx : x ∈ F) : x ∉ U := by
    intro hu
    rcases hU hu with ⟨_,bad⟩ | hg
    · exact bad hx
    · exact f_ng x hx hg
  have g_nv (x : ℕ) (hx : x ∈ G) : x ∉ V := by
    intro hv
    exact Set.disjoint_left.mp hV hv (Or.inr hx)
  have hr : (R : Set ℕ) ⊆ A := by
    intro x hx
    simp only [R, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with ⟨hf,_⟩ | ⟨hu,hng⟩
    · exact hF hf
    · rcases hU hu with ⟨ha,_⟩ | hg
      · exact ha
      · exact (hng hg).elim
  have hs : Disjoint (↑S : Set ℕ) A := by
    apply Set.disjoint_left.mpr
    intro x hx ha
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff] at hx
    rcases hx with ⟨hg,_⟩ | ⟨hv,hnf⟩
    · exact Set.disjoint_left.mp hG hg ha
    · exact Set.disjoint_left.mp hV hv (Or.inl ⟨ha,hnf⟩)
  have hsets : ((((A \ ↑F) ∪ ↑G) \ ↑U) ∪ ↑V : Set ℕ) = (A \ ↑R) ∪ ↑S := by
    ext x
    have Hf : x ∈ F → x ∈ A := fun hf => hF hf
    have Hg : x ∈ G → x ∉ A := fun hg => Set.disjoint_left.mp hG hg
    have Hu : x ∈ U → (x ∈ A ∧ x ∉ F) ∨ x ∈ G := fun hu => hU hu
    have Hv : x ∈ V → ¬((x ∈ A ∧ x ∉ F) ∨ x ∈ G) := fun hv => Set.disjoint_left.mp hV hv
    simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, R, S, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hRdis : Disjoint (F \ V) (U \ G) := by
    exact Finset.disjoint_left.mpr (fun x hx hy =>
      f_nu x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1)
  have hSdis : Disjoint (G \ U) (V \ F) := by
    exact Finset.disjoint_left.mpr (fun x hx hy =>
      g_nv x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1)
  have cardR : R.card = (F \ V).card + (U \ G).card :=
    Finset.card_union_of_disjoint hRdis
  have cardS : S.card = (G \ U).card + (V \ F).card :=
    Finset.card_union_of_disjoint hSdis
  have c1 := Finset.card_sdiff_add_card_inter F V
  have c2 := Finset.card_sdiff_add_card_inter V F
  have c3 := Finset.card_sdiff_add_card_inter G U
  have c4 := Finset.card_sdiff_add_card_inter U G
  rw [Finset.inter_comm V F] at c2
  rw [Finset.inter_comm U G] at c4
  rw [hsets, H R S hr hs]
  omega

/-- Moving a finite set F from the first color to the second color and G in
    the opposite direction preserves the partition of the same host. -/
theorem finite_exchange_partition {E A B : Set ℕ} (hU : A ∪ B = E)
    (hD : Disjoint A B) {F G : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ A)
    (hG : (↑G : Set ℕ) ⊆ B) :
    ((A \ ↑F) ∪ ↑G) ∪ ((B \ ↑G) ∪ ↑F) = E ∧
    Disjoint ((A \ ↑F) ∪ ↑G) ((B \ ↑G) ∪ ↑F) := by
  constructor
  · rw [← hU]
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    have hf : x ∈ (↑F : Set ℕ) → x ∈ A := fun H => hF H
    have hg : x ∈ (↑G : Set ℕ) → x ∈ B := fun H => hG H
    tauto
  · apply Set.disjoint_left.mpr
    intro x ha hb
    have hf : x ∈ (↑F : Set ℕ) → x ∈ A := fun H => hF H
    have hg : x ∈ (↑G : Set ℕ) → x ∈ B := fun H => hG H
    have hd : x ∈ A → x ∉ B := fun H => Set.disjoint_left.mp hD H
    simp only [Set.mem_union, Set.mem_sdiff] at ha hb
    tauto

/-- The basis/nonbasis status of the two complementary colors is always opposite,
    even after an arbitrary finite exchange. -/
theorem finite_exchange_status {h : ℕ} {A B : Set ℕ}
    (hD : Disjoint A B) (HA : Oscillation h 1 A) (HB : Oscillation h 0 B)
    {F G : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ A) (hG : (↑G : Set ℕ) ⊆ B) :
    (IsBasis h ((A \ ↑F) ∪ ↑G) ↔ F.card ≤ G.card) ∧
    (IsBasis h ((B \ ↑G) ∪ ↑F) ↔ G.card < F.card) := by
  have hNG : Disjoint (↑G : Set ℕ) A := Set.disjoint_left.mpr
    (fun x hx ha => Set.disjoint_left.mp hD ha (hG hx))
  have hNF : Disjoint (↑F : Set ℕ) B := Set.disjoint_left.mpr
    (fun _ hx hb => Set.disjoint_left.mp hD (hF hx) hb)
  exact ⟨(HA F G hF hNG).trans (Nat.lt_succ_iff), HB G F hG hNF⟩

/-- Equal-size exchanges preserve the original orientation and the entire
    infinite-oscillation invariant, not merely minimality/maximality. -/
theorem finite_exchange_equal {h : ℕ} {E A B : Set ℕ} (hU : A ∪ B = E)
    (hD : Disjoint A B) (HA : Oscillation h 1 A) (HB : Oscillation h 0 B)
    {F G : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ A) (hG : (↑G : Set ℕ) ⊆ B)
    (hc : F.card = G.card) :
    let A' := (A \ ↑F) ∪ ↑G
    let B' := (B \ ↑G) ∪ ↑F
    A' ∪ B' = E ∧ Disjoint A' B' ∧ Oscillation h 1 A' ∧ Oscillation h 0 B' ∧
      IsMinimalBasis h A' ∧ IsMaximalNonbasis h B' := by
  have hNG : Disjoint (↑G : Set ℕ) A := Set.disjoint_left.mpr
    (fun x hx ha => Set.disjoint_left.mp hD ha (hG hx))
  have hNF : Disjoint (↑F : Set ℕ) B := Set.disjoint_left.mpr
    (fun _ hx hb => Set.disjoint_left.mp hD (hF hx) hb)
  have hA := rebase_oscillation HA hF hNG (t:=1) (by omega)
  have hB := rebase_oscillation HB hG hNF (t:=0) (by omega)
  obtain ⟨hu,hd⟩ := finite_exchange_partition hU hD hF hG
  exact ⟨hu,hd,hA,hB,minimal_of_oscillation hA,maximal_of_oscillation hB⟩

/-- A net one-point transfer from the basis reverses both colors, while
    preserving their entire infinite-oscillation invariant. -/
theorem finite_exchange_reverse {h : ℕ} {E A B : Set ℕ} (hU : A ∪ B = E)
    (hD : Disjoint A B) (HA : Oscillation h 1 A) (HB : Oscillation h 0 B)
    {F G : Finset ℕ} (hF : (↑F : Set ℕ) ⊆ A) (hG : (↑G : Set ℕ) ⊆ B)
    (hc : F.card = G.card + 1) :
    let A' := (A \ ↑F) ∪ ↑G
    let B' := (B \ ↑G) ∪ ↑F
    A' ∪ B' = E ∧ Disjoint A' B' ∧ Oscillation h 0 A' ∧ Oscillation h 1 B' ∧
      IsMaximalNonbasis h A' ∧ IsMinimalBasis h B' := by
  have hNG : Disjoint (↑G : Set ℕ) A := Set.disjoint_left.mpr
    (fun x hx ha => Set.disjoint_left.mp hD ha (hG hx))
  have hNF : Disjoint (↑F : Set ℕ) B := Set.disjoint_left.mpr
    (fun _ hx hb => Set.disjoint_left.mp hD (hF hx) hb)
  have hA := rebase_oscillation HA hF hNG (t:=0) (by omega)
  have hB := rebase_oscillation HB hG hNF (t:=1) (by omega)
  obtain ⟨hu,hd⟩ := finite_exchange_partition hU hD hF hG
  exact ⟨hu,hd,hA,hB,maximal_of_oscillation hA,minimal_of_oscillation hB⟩

end SquarefreeOscillation
