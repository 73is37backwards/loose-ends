module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRealTape
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCKernel
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset
open scoped BigOperators

/-- A cyclic interval of rank pairs. -/
def fsWindow (W : List (ℕ×ℕ)) (i L : ℕ) : List (ℕ×ℕ) :=
  (List.range L).map (fun a=>fsPair W (i+a))

def fsWindowWord (W : List (ℕ×ℕ)) (i L : ℕ) : List ℕ :=
  (List.range L).map (fun a=>(fsPair W (i+a)).1)

@[simp] theorem fsWindow_length (W : List (ℕ×ℕ)) (i L : ℕ) :
    (fsWindow W i L).length=L := by simp [fsWindow]

@[simp] theorem fsWindowWord_length (W : List (ℕ×ℕ)) (i L : ℕ) :
    (fsWindowWord W i L).length=L := by simp [fsWindowWord]

theorem fsPair_period (W : List (ℕ×ℕ)) (i a : ℕ) :
    fsPair W (i%W.length+a)=fsPair W (i+a) := by
  unfold fsPair
  rw [Nat.mod_add_mod]

theorem fsWindow_period (W : List (ℕ×ℕ)) (i L : ℕ) :
    fsWindow W (i%W.length) L=fsWindow W i L := by
  unfold fsWindow
  simp only [fsPair_period]

theorem fsWindowWord_period (W : List (ℕ×ℕ)) (i L : ℕ) :
    fsWindowWord W (i%W.length) L=fsWindowWord W i L := by
  unfold fsWindowWord
  simp only [fsPair_period]

theorem fsWindowWord_bounds {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (i L : ℕ) :
    ∀ a∈fsWindowWord W i L,1≤a ∧ a≤k := by
  intro a ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  exact ⟨(fsPair_bounds hk hn hW (i+d)).1,(fsPair_bounds hk hn hW (i+d)).2.1⟩

theorem fsWindowWord_nodup {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (i L : ℕ) (hL : L≤k)
    (hdiag : ∀ a<L,fsDiagonal W (i+a)) :
    (fsWindowWord W i L).Nodup := by
  unfold fsWindowWord
  apply List.Nodup.map_on _ List.nodup_range
  intro a ha b hb he
  rw [List.mem_range] at ha hb
  have H (a b : ℕ) (hab : a<b) (hb : b<L) : (fsPair W (i+a)).1≠(fsPair W (i+b)).1 := by
    have H' := fsPair_gap_distinct hk hn hW (i+a) (b-a) (by omega) (by omega)
      (fun t ht ht' => by have h := hdiag (a+t) (by omega); simpa only [Nat.add_assoc] using h)
    have hsum : i+a+(b-a)=i+b := by omega
    rw [hsum] at H'
    have h := hdiag a (by omega)
    unfold fsDiagonal at h
    rwa [←h] at H'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact H a b h hb he
  · exact H b a h ha he.symm

theorem fsWindow_diagonal (W : List (ℕ×ℕ)) (i L : ℕ)
    (hdiag : ∀ a<L,fsDiagonal W (i+a)) :
    fsWindow W i L=(fsWindowWord W i L).map diagPair := by
  unfold fsWindow fsWindowWord
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  have h := hdiag a (List.mem_range.mp ha)
  unfold fsDiagonal at h
  exact Prod.ext rfl h.symm

theorem fsWindow_append (W : List (ℕ×ℕ)) (i a b : ℕ) :
    fsWindow W i (a+b)=fsWindow W i a++fsWindow W (i+a) b := by
  unfold fsWindow
  rw [List.range_add,List.map_append,List.map_map]
  simp only [Function.comp_def,Nat.add_assoc]

theorem fsWordRealized_length {n k : ℕ} {W : List (ℕ×ℕ)} (hW : WordRealized n k W) :
    W.length=n := by obtain ⟨P,_,rfl⟩ := hW; exact tape_length n k P

/-- Candidate windows are generated without inspecting the palette. Filtering
only retains lists with distinct valid coordinates. -/
def fsLongWords {b n k : ℕ} (F : FullTapeFamily b n k) : Finset (List ℕ) :=
  (F.tapes.biUnion (fun W=>(range n).image (fun i=>fsWindowWord W i (fsL b)))).filter
    (fun V=> V.Nodup ∧ (∀ a∈V,1≤a ∧ a≤k))

theorem fsLongWords_card {b n k : ℕ} (F : FullTapeFamily b n k) :
    (fsLongWords F).card≤n*F.tapes.card := by
  classical
  unfold fsLongWords
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  have H := sum_le_sum (s:=F.tapes) (fun W _=>card_image_le (s:=range n) (f:=fun i=>fsWindowWord W i (fsL b)))
  simpa [mul_comm] using H

theorem fsLongWords_spec {b n k : ℕ} (F : FullTapeFamily b n k) {V : List ℕ}
    (hV : V∈fsLongWords F) : V.Nodup ∧ (∀ a∈V,1≤a ∧ a≤k) ∧ V.length=fsL b := by
  obtain ⟨hraw,hnod,hbounds⟩ := mem_filter.mp hV
  obtain ⟨W,hW,hV⟩ := mem_biUnion.mp hraw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hV
  exact ⟨hnod,hbounds,fsWindowWord_length W i _⟩

theorem fsLongWords_mem {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k) (hn : k+2≤n)
    (hL : fsL b≤k) {W : List (ℕ×ℕ)} (hW : W∈F.tapes) (i : ℕ)
    (hdiag : ∀ a<fsL b,fsDiagonal W (i+a)) :
    fsWindowWord W i (fsL b)∈fsLongWords F := by
  have hlen := fsWordRealized_length (F.realized W hW)
  apply mem_filter.mpr
  refine ⟨?_,fsWindowWord_nodup hk hn (F.realized W hW) i _ hL hdiag,
    fsWindowWord_bounds hk hn (F.realized W hW) i _⟩
  apply mem_biUnion.mpr
  refine ⟨W,hW,mem_image.mpr ⟨i%n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩⟩
  rw [←hlen,fsWindowWord_period]

def fsTests {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k) : Finset (List (Fin k)) :=
  gcConditions (fsH b) (fsH b) (gcOrientedWords (ocoord k hk) (fsLongWords F))

theorem fsTests_card {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k)
    (hn : n≤2*k+1) : (fsTests F hk).card≤2^15*k^12 := by
  have H1 := gcConditions_card (fsH b) (fsH b) (gcOrientedWords (ocoord k hk) (fsLongWords F))
  have H2 := gcOrientedWords_card (ocoord k hk) (fsLongWords F)
  have H3 := fsLongWords_card F
  have H4 := F.cardBound
  unfold fsTests
  calc
    _ ≤ 4*(n*F.tapes.card) := by omega
    _ ≤ 4*(n*(2^10*k^10)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n H4)
    _ ≤ 4*((3*k)*(2^10*k^10)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := by
      have H : 1≤k := by omega
      nlinarith [Nat.mul_le_mul_left (k^11) H]

theorem fsOrientedWords_spec {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k)
    {W : List (Fin k)} (hW : W∈gcOrientedWords (ocoord k hk) (fsLongWords F)) :
    W.Nodup ∧ W.length=fsL b := by
  simp only [gcOrientedWords,mem_union,mem_image] at hW
  rcases hW with ⟨V,hV,rfl⟩|⟨V,hV,rfl⟩
  all_goals
    obtain ⟨hN,hB,hL⟩ := fsLongWords_spec F hV
    refine ⟨?_,by simpa only [List.length_map] using hL⟩
    apply List.Nodup.map_on _ hN
    intro a ha b hb he
    exact ocoord_inj k hk _ (hB a ha).1 (hB a ha).2 (hB b hb).1 (hB b hb).2 he

theorem fsTests_spec {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k) :
    ∀ W∈fsTests F hk,W.Nodup ∧ W.length=fsH b := by
  unfold fsTests
  apply gcConditions_spec
  intro W hW
  obtain ⟨hN,hL⟩ := fsOrientedWords_spec F hk hW
  exact gc_dedup_len_nodup hN (by rw [hL]; rfl)

theorem fsRun_connect {b n k : ℕ} (F : FullTapeFamily b n k) (hk : 3≤k) (hn : k+2≤n)
    (hL : fsL b≤k) {C : Type*} [Fintype C] [DecidableEq C] {w : C→ℝ}
    (hw : weightOK w) {T : Finset (Tuple k C)} (rev : Bool)
    {W : List (ℕ×ℕ)} (hW : W∈F.tapes) (i : ℕ)
    (hdiag : ∀ a<fsL b,fsDiagonal W (i+a))
    {x y : Tuple k C} (hx : x∈kernel w T (fsTests F hk)) (hy : y∈kernel w T (fsTests F hk)) :
    MixedReach k hk rev T (fsWindow W i (fsL b)) x y := by
  have hmem := fsLongWords_mem F hk hn hL hW i hdiag
  have hmem' := gcOrientedWords_mem (ocoord k hk) (fsLongWords F) rev hmem
  have hlen : 2*fsH b≤((fsWindowWord W i (fsL b)).map (ocoord k hk rev)).length := by
    rw [List.length_map,fsWindowWord_length]
    rfl
  have H := gcConditions_connect (fsH b) (fsH b) _ hw hmem' hlen hx hy
  rw [fsWindow_diagonal W i _ hdiag]
  exact mixed_diag.mpr H


end LSZTightCycles.GeneralCycle
