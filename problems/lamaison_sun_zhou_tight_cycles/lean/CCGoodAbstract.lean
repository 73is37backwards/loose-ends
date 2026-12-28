module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCKernel
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCArithmetic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

namespace LSZTightCycles.ShortCycle

def ccGoodAbstract (k n h : ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (Finset.Ico 2 k).filter (fun j => 4*h+1 ≤ d j ∧ d j ≤ n-1-4*h)

def ccBoundary (n h : ℕ) : Finset ℕ :=
  Finset.Ico 1 (4*h+1) ∪ Finset.Ico (n-4*h) n

theorem ccBoundary_card (n h : ℕ) : (ccBoundary n h).card ≤ 8*h := by
  have H := Finset.card_union_le (Finset.Ico 1 (4*h+1)) (Finset.Ico (n-4*h) n)
  rw [Nat.card_Ico, Nat.card_Ico] at H
  unfold ccBoundary
  omega

theorem ccGoodAbstract_card (k n h : ℕ) (d : ℕ → ℕ)
    (hd : ∀ j ∈ Finset.Ico 2 k, 1 ≤ d j ∧ d j < n)
    (hinj : Set.InjOn d (↑(Finset.Ico 2 k) : Set ℕ)) :
    k-2-8*h ≤ (ccGoodAbstract k n h d).card := by
  classical
  let J := Finset.Ico 2 k
  let G := ccGoodAbstract k n h d
  let B := J \ G
  have hGJ : G ⊆ J := Finset.filter_subset _ _
  have hBJ : B ⊆ J := Finset.sdiff_subset
  have hB : B.image d ⊆ ccBoundary n h := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hjJ := hBJ hj
    have hdn := hd j hjJ
    have hnot := (Finset.mem_sdiff.mp hj).2
    have hbad : ¬ (4*h+1 ≤ d j ∧ d j ≤ n-1-4*h) := by
      intro hh
      exact hnot (Finset.mem_filter.mpr ⟨hjJ,hh⟩)
    push Not at hbad
    by_cases hlt : d j < 4*h+1
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Ico.mpr ⟨hdn.1,hlt⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Ico.mpr
        ⟨by have HH := hbad (by omega); omega,hdn.2⟩))
  have hcard : (B.image d).card=B.card :=
    Finset.card_image_of_injOn (fun a ha b hb he => hinj (hBJ ha) (hBJ hb) he)
  have hc := (Finset.card_le_card hB).trans (ccBoundary_card n h)
  rw [hcard] at hc
  have hBC : B.card=J.card-G.card := Finset.card_sdiff_of_subset hGJ
  have hJ : J.card=k-2 := Nat.card_Ico _ _
  change k-2-8*h≤G.card
  omega

theorem ccGoodAbstract_bounds (k n h : ℕ) (d : ℕ→ℕ)
    {j : ℕ} (hj : j∈ccGoodAbstract k n h d) :
    2≤j ∧ j<k ∧ 4*h+1≤d j ∧ d j≤n-1-4*h := by
  simp only [ccGoodAbstract,Finset.mem_filter,Finset.mem_Ico] at hj
  exact ⟨hj.1.1,hj.1.2,hj.2.1,hj.2.2⟩

/-- Count a family of two words per selected interior rank and four fixed words. -/
def ccWordFamily (J : Finset ℕ) (U V : ℕ→List ℕ)
    (W0 W1 W2 W3 : List ℕ) : Finset (List ℕ) :=
  J.image U ∪ J.image V ∪ {W0,W1,W2,W3}

theorem ccWordFamily_card (k : ℕ) (hk : 2≤k) (J : Finset ℕ)
    (hJ : J⊆Finset.Ico 2 k) (U V : ℕ→List ℕ) (W0 W1 W2 W3 : List ℕ) :
    (ccWordFamily J U V W0 W1 W2 W3).card ≤ 2*k := by
  have hJc := Finset.card_le_card hJ
  rw [Nat.card_Ico] at hJc
  have hU := Finset.card_image_le (s:=J) (f:=U)
  have hV := Finset.card_image_le (s:=J) (f:=V)
  have hUV := Finset.card_union_le (J.image U) (J.image V)
  have hs : ({W0,W1,W2,W3} : Finset (List ℕ)).card ≤ 4 := by
    have H0 := Finset.card_insert_le W0 ({W1,W2,W3}:Finset (List ℕ))
    have H1 := Finset.card_insert_le W1 ({W2,W3}:Finset (List ℕ))
    have H2 := Finset.card_insert_le W2 ({W3}:Finset (List ℕ))
    simp only [Finset.card_singleton] at H2
    omega
  have H := Finset.card_union_le (J.image U ∪ J.image V) {W0,W1,W2,W3}
  unfold ccWordFamily
  omega

theorem ccWordFamily_mem (J : Finset ℕ) (U V : ℕ→List ℕ)
    (W0 W1 W2 W3 W : List ℕ) :
    W ∈ ccWordFamily J U V W0 W1 W2 W3 ↔
      (∃ j ∈ J, U j = W) ∨ (∃ j ∈ J, V j = W) ∨
      W = W0 ∨ W = W1 ∨ W = W2 ∨ W = W3 := by
  simp only [ccWordFamily,Finset.mem_union,Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ((hu|hv)|h0|h1|h2|h3)
    · exact Or.inl hu
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl h0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
  · rintro (hu|hv|h0|h1|h2|h3)
    · exact Or.inl (Or.inl hu)
    · exact Or.inl (Or.inr hv)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))

/-- At most two entries in a nodup index list can map to a given value when
equal values force index distance at most one. -/
theorem cc_count_map_two (f : ℕ→ℕ) (P : List ℕ) (hP : P.Nodup)
    (hf : ∀ x∈P, ∀ y∈P, f x=f y → x≤y+1 ∧ y≤x+1) :
    ∀ a, (P.map f).count a ≤ 2 := by
  intro a
  classical
  let Q := P.filter (fun x => f x = a)
  have hQ : Q.Nodup := hP.filter _
  have hlen_aux (L : List ℕ) :
      (L.map f).count a = (L.filter (fun x => f x = a)).length := by
    induction L with
    | nil => simp
    | cons x L ih =>
      by_cases he : f x = a
      · simp [he,ih]
      · simp [he,ih]
  have hlen : (P.map f).count a = Q.length := hlen_aux P
  rw [hlen]
  by_cases h : Q = []
  · simp [h]
  · have hn : Q.toFinset.Nonempty := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil Q h
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    let m := Q.toFinset.min' hn
    have hm : m∈Q := List.mem_toFinset.mp (Finset.min'_mem _ _)
    have hcap : Q.toFinset ⊆ ({m,m+1}:Finset ℕ) := by
      intro x hx
      have hxm := Finset.min'_le _ _ hx
      have hxQ := List.mem_toFinset.mp hx
      have hxP := (List.mem_filter.mp hxQ).1
      have hmP := (List.mem_filter.mp hm).1
      have he : f x=f m := by
        have h1 : f x = a := by simpa using (List.mem_filter.mp hxQ).2
        have h2 : f m = a := by simpa using (List.mem_filter.mp hm).2
        exact h1.trans h2.symm
      have h := (hf x hxP m hmP he).1
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [← List.toFinset_card_of_nodup hQ]
    exact (Finset.card_le_card hcap).trans (by simp)

end LSZTightCycles.ShortCycle
