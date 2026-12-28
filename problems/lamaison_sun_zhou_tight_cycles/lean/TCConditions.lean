module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCConditionLists
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCColoringRank
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCKernel
public import Mathlib.Data.List.DropRight
@[expose] public section

namespace LSZTightCycles.ShortCycle

def condWord (m : ℕ) (hm : 2 ≤ m) (rev : Bool) (W : List ℕ) : List (Fin (CycleK m)) :=
  W.map (ocoord m hm rev)

def orientedWords (m : ℕ) (hm : 2 ≤ m) (h : ℕ) : Finset (List (Fin (CycleK m))) :=
  (baseLongWords m h).image (condWord m hm false) ∪
  (baseLongWords m h).image (condWord m hm true)

def conditions (m : ℕ) (hm : 2 ≤ m) (h : ℕ) : Finset (List (Fin (CycleK m))) :=
  (orientedWords m hm h).image (fun W=>W.take h) ∪
  (orientedWords m hm h).image (fun W=>W.reverse.take h)

theorem orientedWords_card (m : ℕ) (hm : 2 ≤ m) (h : ℕ) :
    (orientedWords m hm h).card  ≤  4*CycleK m-2 := by
  have H := baseLongWords_card m h hm
  have Hf := Finset.card_image_le (s:=baseLongWords m h) (f:=condWord m hm false)
  have Ht := Finset.card_image_le (s:=baseLongWords m h) (f:=condWord m hm true)
  have Hc := Finset.card_union_le ((baseLongWords m h).image (condWord m hm false))
    ((baseLongWords m h).image (condWord m hm true))
  unfold orientedWords
  change _  ≤  4*width m-2
  omega

theorem conditions_card (m : ℕ) (hm : 2 ≤ m) (h : ℕ) :
    (conditions m hm h).card ≤ 8*CycleK m := by
  have H := orientedWords_card m hm h
  have Hf := Finset.card_image_le (s:=orientedWords m hm h) (f:=fun W=>W.take h)
  have Ht := Finset.card_image_le (s:=orientedWords m hm h) (f:=fun W=>W.reverse.take h)
  have Hc := Finset.card_union_le ((orientedWords m hm h).image (fun W=>W.take h))
    ((orientedWords m hm h).image (fun W=>W.reverse.take h))
  unfold conditions
  omega

theorem condWord_mem_oriented (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (rev : Bool)
    {W : List ℕ} (hW : W∈baseLongWords m h) : condWord m hm rev W∈orientedWords m hm h := by
  cases rev
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)

theorem orientedWords_spec (m : ℕ) (hm : 2 ≤ m) (h : ℕ)
    {W : List (Fin (CycleK m))} (hW : W∈orientedWords m hm h) :
    W.Nodup ∧ 2*h ≤ W.length := by
  have aux : ∀ rev : Bool, ∀ U0∈baseLongWords m h,
      (condWord m hm rev U0).Nodup ∧ 2*h ≤ (condWord m hm rev U0).length := by
    intro rev U0 hU
    obtain ⟨hb,hl⟩ := Finset.mem_filter.mp hU
    obtain ⟨hn,hb⟩ := baseWords_spec m hm hb
    constructor
    · unfold condWord
      apply List.Nodup.map_on _ hn
      intro a ha b hb' he
      exact ocoord_inj m hm rev (hb a ha).1 (hb a ha).2 (hb b hb').1 (hb b hb').2 he
    · simpa [condWord] using hl
  simp only [orientedWords,Finset.mem_union,Finset.mem_image] at hW
  rcases hW with ⟨U0,hU,rfl⟩|⟨U0,hU,rfl⟩
  · exact aux false U0 hU
  · exact aux true U0 hU

theorem conditions_spec (m : ℕ) (hm : 2 ≤ m) (h : ℕ)
    {W : List (Fin (CycleK m))} (hW : W∈conditions m hm h) :
    W.Nodup ∧ W.length=h := by
  simp only [conditions,Finset.mem_union,Finset.mem_image] at hW
  rcases hW with ⟨U0,hU,rfl⟩|⟨U0,hU,rfl⟩
  · obtain ⟨hn,hl⟩ := orientedWords_spec m hm h hU
    refine ⟨hn.sublist (List.take_sublist _ _),?_⟩
    rw [List.length_take,min_eq_left (by omega)]
  · obtain ⟨hn,hl⟩ := orientedWords_spec m hm h hU
    refine ⟨(List.nodup_reverse.mpr hn).sublist (List.take_sublist _ _),?_⟩
    rw [List.length_take,List.length_reverse,min_eq_left (by omega)]

theorem conditions_prefix (m : ℕ) (hm : 2 ≤ m) (h : ℕ)
    {W : List (Fin (CycleK m))} (hW : W∈orientedWords m hm h) :
    W.take h∈conditions m hm h :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)

theorem conditions_suffix (m : ℕ) (hm : 2 ≤ m) (h : ℕ)
    {W : List (Fin (CycleK m))} (hW : W∈orientedWords m hm h) :
    W.reverse.take h∈conditions m hm h :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨W,hW,rfl⟩)

theorem word_split_three {α : Type*} (W : List α) (h : ℕ) (hl : 2*h ≤ W.length) :
    W.take h ++ (W.take (W.length-h)).drop h ++ (W.reverse.take h).reverse=W := by
  rw [←List.rtake_eq_reverse_take_reverse,List.rtake]
  have H : (W.take (W.length-h)).take h = W.take h := by
    rw [List.take_take,min_eq_left (by omega)]
  rw [←H,List.take_append_drop,List.take_append_drop]

theorem conditions_connect {C : Type*} [Fintype C] [DecidableEq C]
    (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (rev : Bool)
    {w : C→ℝ} {T : Finset (Tuple (CycleK m) C)} (hw : weightOK w)
    {W : List ℕ} (hW : W∈baseLongWords m h)
    {x y : Tuple (CycleK m) C} (hx : x∈kernel w T (conditions m hm h))
    (hy : y∈kernel w T (conditions m hm h)) :
    Reach T (condWord m hm rev W) x y := by
  let V0 := condWord m hm rev W
  have hV := condWord_mem_oriented m hm h rev hW
  have H := orientedWords_spec m hm h hV
  have hA := conditions_prefix m hm h hV
  have hB := conditions_suffix m hm h hV
  have join := kernel_connect (a:=V0.take h) (m:=(V0.take (V0.length-h)).drop h)
    (b:=(V0.reverse.take h).reverse) hw hx hy hA (by simpa using hB)
  rw [word_split_three V0 h H.2] at join
  exact join

def orientedGoodIndices (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (rev : Bool) : Finset (Fin (CycleK m)) :=
  (goodIndices m h).image (ocoord m hm rev)

theorem orientedGoodIndices_card (m : ℕ) (hm : 2 ≤ m) (hk : 601 ≤ CycleK m) (rev : Bool) :
    (orientedGoodIndices m hm (tcH (CycleK m)) rev).card=tcL (CycleK m) := by
  unfold orientedGoodIndices
  rw [Finset.card_image_of_injOn,goodIndices_card m hk]
  intro a ha b hb he
  have hh : 1 ≤ tcH (CycleK m) := by unfold tcH; omega
  obtain ⟨ha1,ha2,_,_⟩ := (mem_goodIndices m _ a hh).mp ha
  obtain ⟨hb1,hb2,_,_⟩ := (mem_goodIndices m _ b hh).mp hb
  exact ocoord_inj m hm rev (by omega) (by exact ha2.le)
    (by omega) (by exact hb2.le) he

theorem orientedGoodIndices_not_endpoints (m : ℕ) (hm : 2 ≤ m) (h : ℕ) (hh : 1 ≤ h) (rev : Bool) :
    ocoord m hm rev 1∉orientedGoodIndices m hm h rev ∧
    ocoord m hm rev (CycleK m)∉orientedGoodIndices m hm h rev := by
  have hk : 1 ≤ CycleK m := by unfold CycleK; omega
  constructor
  · intro H
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp H
    obtain ⟨h1,h2,_,_⟩ := (mem_goodIndices m h j hh).mp hj
    have E := ocoord_inj m hm rev (by omega : 1 ≤ j) (by exact h2.le) (by omega : 1 ≤ 1) hk he
    omega
  · intro H
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp H
    obtain ⟨h1,h2,_,_⟩ := (mem_goodIndices m h j hh).mp hj
    have E := ocoord_inj m hm rev (by omega : 1 ≤ j) (by exact h2.le) hk (le_refl _) he
    change j<CycleK m at h2
    omega

end LSZTightCycles.ShortCycle
