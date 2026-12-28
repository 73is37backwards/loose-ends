module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCKernel
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCConditions
@[expose] public section

namespace LSZTightCycles.ShortCycle

variable {I C : Type*}

theorem reach_of_sublist {T : Finset (I → C)} {l r : List I} {x y : I → C}
    (hs : l.Sublist r) (hx : x∈T) (hr : Reach T l x y) : Reach T r x y := by
  induction hs generalizing x y with
  | slnil => exact hr
  | cons a hs ih => exact ⟨x,hx,rfl,ih hx hr⟩
  | cons_cons a hs ih =>
    obtain ⟨z,hz,he,hrest⟩ := hr
    exact ⟨z,hz,he,ih hz hrest⟩

def gcOrientedWords {k : ℕ} (coord : Bool → ℕ → Fin k) (B : Finset (List ℕ)) :
    Finset (List (Fin k)) :=
  B.image (List.map (coord false)) ∪ B.image (List.map (coord true))

def gcTest [DecidableEq I] (h span : ℕ) (W : List I) : List I :=
  ((W.take span).dedup).take h

def gcConditions [DecidableEq I] (h span : ℕ) (B : Finset (List I)) : Finset (List I) :=
  B.image (gcTest h span) ∪ B.image (fun W => gcTest h span W.reverse)

theorem gcOrientedWords_card {k : ℕ} (coord : Bool → ℕ → Fin k) (B : Finset (List ℕ)) :
    (gcOrientedWords coord B).card ≤ 2*B.card := by
  unfold gcOrientedWords
  have H := Finset.card_union_le (B.image (List.map (coord false))) (B.image (List.map (coord true)))
  have H₁ := Finset.card_image_le (s:=B) (f:=List.map (coord false))
  have H₂ := Finset.card_image_le (s:=B) (f:=List.map (coord true))
  omega

theorem gcOrientedWords_mem {k : ℕ} (coord : Bool → ℕ → Fin k) (B : Finset (List ℕ))
    (rev : Bool) {W : List ℕ} (hW : W∈B) : W.map (coord rev)∈gcOrientedWords coord B := by
  cases rev
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)

theorem gcConditions_card [DecidableEq I] (h span : ℕ) (B : Finset (List I)) :
    (gcConditions h span B).card ≤ 2*B.card := by
  unfold gcConditions
  have H := Finset.card_union_le (B.image (gcTest h span)) (B.image (fun W=>gcTest h span W.reverse))
  have H₁ := Finset.card_image_le (s:=B) (f:=gcTest h span)
  have H₂ := Finset.card_image_le (s:=B) (f:=fun W=>gcTest h span W.reverse)
  omega

theorem gcTest_sublist [DecidableEq I] (h span : ℕ) (W : List I) :
    (gcTest h span W).Sublist (W.take span) :=
  (List.take_sublist _ _).trans (List.dedup_sublist _)

theorem gcTest_spec [DecidableEq I] (h span : ℕ) (W : List I)
    (hlen : h ≤ (W.take span).dedup.length) :
    (gcTest h span W).Nodup ∧ (gcTest h span W).length=h := by
  unfold gcTest
  exact ⟨(List.nodup_dedup _).sublist (List.take_sublist _ _),
    by rw [List.length_take,min_eq_left hlen]⟩

theorem gcConditions_spec [DecidableEq I] (h span : ℕ) (B : Finset (List I))
    (hspec : ∀ W∈B, h ≤ (W.take span).dedup.length ∧
      h ≤ (W.reverse.take span).dedup.length) :
    ∀ W∈gcConditions h span B, W.Nodup ∧ W.length=h := by
  intro W hW
  simp only [gcConditions,Finset.mem_union,Finset.mem_image] at hW
  rcases hW with ⟨V,hV,rfl⟩|⟨V,hV,rfl⟩
  · exact gcTest_spec _ _ _ (hspec V hV).1
  · exact gcTest_spec _ _ _ (hspec V hV).2

theorem gcConditions_connect {k : ℕ} [Fintype C] [DecidableEq C]
    (h span : ℕ) (B : Finset (List (Fin k)))
    {w : C→ℝ} {T : Finset (Tuple k C)} (hw : weightOK w)
    {W : List (Fin k)} (hW : W∈B) (hlen : 2*span ≤ W.length)
    {x y : Tuple k C} (hx : x∈kernel w T (gcConditions h span B))
    (hy : y∈kernel w T (gcConditions h span B)) : Reach T W x y := by
  let a := gcTest h span W
  let b := gcTest h span W.reverse
  have ha : a∈gcConditions h span B :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)
  have hb : b∈gcConditions h span B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)
  have hs₁ := gcTest_sublist h span W
  have hs₂ := (gcTest_sublist h span W.reverse).reverse
  have hj : (a ++ b.reverse).Sublist W := by
    let mid := (W.take (W.length-span)).drop span
    have H : W.take span ++ mid ++ (W.reverse.take span).reverse = W :=
      word_split_three W span hlen
    have H₁ : a.Sublist (W.take span ++ mid) :=
      hs₁.trans (by simp)
    rw [←H]
    exact H₁.append hs₂
  have hreach := reach_large_intersect (a:=a) (b:=b.reverse) hw
    (kernel_subset w T _ hy) (kernel_good hx ha) (by simpa using kernel_good hy hb)
  exact reach_of_sublist hj (kernel_subset w T _ hx) hreach

theorem gc_dedup_len_nodup [DecidableEq I] {h : ℕ} {W : List I}
    (hn : W.Nodup) (hl : 2*h≤W.length) :
    h ≤ (W.take h).dedup.length ∧ h ≤ (W.reverse.take h).dedup.length := by
  have H := (hn.sublist (List.take_sublist h W)).dedup
  have H' := ((List.nodup_reverse.mpr hn).sublist (List.take_sublist h W.reverse)).dedup
  rw [H,H',List.length_take,List.length_take,List.length_reverse,min_eq_left (by omega)]
  exact ⟨le_rfl,le_rfl⟩


theorem gc_len_le_two_dedup [DecidableEq I] (W : List I)
    (hc : ∀ a, W.count a≤2) : W.length≤2*W.dedup.length := by
  have hd : (↑W.dedup : Multiset I)=(↑W : Multiset I).dedup := by
    rw [←List.toFinset_val]
    rfl
  have H : (↑W : Multiset I) ≤ 2 • (↑W.dedup : Multiset I) := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul,hd,Multiset.count_dedup,Multiset.coe_count]
    split_ifs with ha
    · simpa using hc a
    · rw [List.count_eq_zero.mpr (fun hm => ha (Multiset.mem_coe.mpr hm))]
  have Hc := Multiset.card_le_card H
  simpa only [Multiset.card_nsmul,Multiset.coe_card] using Hc

theorem gc_dedup_len_two [DecidableEq I] {h : ℕ} {W : List I}
    (hc : ∀ a, W.count a≤2) (hl : 4*h≤W.length) :
    h ≤ (W.take (2*h)).dedup.length ∧ h ≤ (W.reverse.take (2*h)).dedup.length := by
  have H := gc_len_le_two_dedup (W.take (2*h))
    (fun a => (List.Sublist.count_le a (List.take_sublist (2*h) W)).trans (hc a))
  have H' := gc_len_le_two_dedup (W.reverse.take (2*h))
    (fun a => (List.Sublist.count_le a (List.take_sublist (2*h) W.reverse)).trans
      (by rw [List.count_reverse]; exact hc a))
  rw [List.length_take,min_eq_left (by omega)] at H
  rw [List.length_take,List.length_reverse,min_eq_left (by omega)] at H'
  omega

theorem gc_count_map_of_injOn [DecidableEq I] {J : Type*} [DecidableEq J]
    (W : List I) (f : I→J) (hf : ∀ a∈W, ∀ b∈W, f a=f b→a=b)
    (hc : ∀ a, W.count a≤2) : ∀ b, (W.map f).count b≤2 := by
  intro b
  classical
  by_cases H : ∃ a∈W, f a=b
  · obtain ⟨a,ha, hab⟩ := H
    have Hcount : ∀ l : List I, l.Sublist W → (l.map f).count b=l.count a := by
      intro l hs
      induction l with
      | nil => simp
      | cons x l ih =>
        have hx := hs.subset (List.mem_cons_self ..)
        have hsl : l.Sublist W := (List.sublist_cons_self ..).trans hs
        have hiff : f x=b ↔ x=a := ⟨fun h=>hf x hx a ha (h.trans hab.symm),fun h=>h ▸ hab⟩
        simp only [List.map_cons,List.count_cons,ih hsl]
        by_cases he : x=a
        · simp [he,hab]
        · have hb : f x≠b := fun h=>he (hiff.mp h)
          simp [he,hb]
    rw [Hcount W (List.Sublist.refl W)]
    exact hc a
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro hm
      obtain ⟨a,ha,hab⟩ := List.mem_map.mp hm
      exact H ⟨a,ha,hab⟩

end LSZTightCycles.ShortCycle
