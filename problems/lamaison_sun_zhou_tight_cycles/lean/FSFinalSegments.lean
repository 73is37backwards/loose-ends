module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRealTape
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSPairPath
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset
open scoped BigOperators

def fsSeg (W : List (ℕ×ℕ)) (a l : ℕ) : List (ℕ×ℕ) :=
  (List.range' a l).map (fsPair W)

@[simp] theorem fsSeg_length (W : List (ℕ×ℕ)) (a l : ℕ) : (fsSeg W a l).length=l := by
  simp [fsSeg]

@[simp] theorem fsSeg_nil (W : List (ℕ×ℕ)) (a : ℕ) : fsSeg W a 0=[] := rfl

theorem fsSeg_cons (W : List (ℕ×ℕ)) (a l : ℕ) :
    fsSeg W a (l+1)=fsPair W a::fsSeg W (a+1) l := by
  rfl

theorem fsSeg_append (W : List (ℕ×ℕ)) (a l m : ℕ) :
    fsSeg W a (l+m)=fsSeg W a l++fsSeg W (a+l) m := by
  unfold fsSeg
  rw [←List.map_append,List.range'_append_1]

theorem fsSeg_get (W : List (ℕ×ℕ)) (a l i : ℕ) (hi : i < l) :
    (fsSeg W a l)[i]'(by simpa using hi)=fsPair W (a+i) := by
  simp [fsSeg]

theorem fsPair_in (W : List (ℕ×ℕ)) (i : ℕ) (hi : i < W.length) :
    fsPair W i=W[i] := by
  unfold fsPair
  rw [Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi]
  rfl

theorem fsFinalPair_period (W : List (ℕ×ℕ)) (i : ℕ) : fsPair W (i+W.length)=fsPair W i := by
  unfold fsPair
  rw [Nat.add_mod_right]

theorem fsSeg_full (W : List (ℕ×ℕ)) : fsSeg W 0 W.length=W := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [fsSeg_get W 0 W.length j hj',Nat.zero_add,fsPair_in W j hj']

theorem fsSeg_one (W : List (ℕ×ℕ)) (a : ℕ) : fsSeg W a 1=[fsPair W a] := rfl

theorem fsSeg_end (W : List (ℕ×ℕ)) (a l : ℕ) :
    fsEnd (fsPair W a).2 (fsSeg W (a+1) l)=(fsPair W (a+l)).2 := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [fsSeg_cons,fsEnd_cons,ih]
    congr 2
    omega

variable {n k : ℕ} {hk : 3 ≤ k} {hn : k+2 ≤ n}
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {w : C→ℝ} {S Y Z T : Finset (Tuple k C)} {rev : Bool}

theorem fs_coord_ne_last (j : ℕ) (hj : 1 ≤ j) (hjk : j < k) :
    ocoord k hk rev j ≠ ocoord k hk rev k := by
  intro h
  have H := ocoord_inj k hk rev hj hjk.le (by omega : 1 ≤ k) (le_refl k) h
  omega

theorem fs_coord_ne_first (j : ℕ) (hj : 1 < j) (hjk : j ≤ k) :
    ocoord k hk rev j ≠ ocoord k hk rev 1 := by
  intro h
  have H := ocoord_inj k hk rev (by omega : 1 ≤ j) hjk (by omega : 1 ≤ 1) (by omega : 1 ≤ k) h
  omega

/-- Connect any nonempty consecutive actual-tape segment. Nonlast bounds
and distinct successive ranks are checked against the actual cyclic windows,
rather than being assumed for an arbitrary tape. -/
theorem fs_open_seg (hn : k+2 ≤ n) (hw : weightOK w) (hST : S⊆T) (hZT : Z⊆T)
    {W : List (ℕ×ℕ)} (hW : WordRealized n k W) (a l : ℕ)
    (hband : ∀ i, a ≤ i → i ≤ a+l → (fsPair W i).1 < k ∧ (fsPair W i).2 < k)
    (hpair : ∀ i j, i ≠ j → i ≠ ocoord k hk rev k → j ≠ ocoord k hk rev k →
      (9/10:ℝ) < pairMass w (pairProjection S i j))
    (hstart : (4/5:ℝ) < colorMass w (projection Y (ocoord k hk rev (fsPair W a).1)))
    (hfinish : (4/5:ℝ) < colorMass w (projection Z (ocoord k hk rev (fsPair W (a+l)).2))) :
    ∃ x∈Y,∃ y∈Z, MixedReach k hk rev T (fsSeg W a (l+1)) x y := by
  have hb : ∀ j, a ≤ j → j ≤ a+l → (1 ≤ (fsPair W j).1 ∧ (fsPair W j).1 < k) ∧
      (1 ≤ (fsPair W j).2 ∧ (fsPair W j).2 < k) := by
    intro j h1 h2
    have H := fsPair_bounds hk hn hW j
    have H' := hband j h1 h2
    exact ⟨⟨H.1,H'.1⟩,⟨H.2.2.1,H'.2⟩⟩
  have hchain : fsPairChain w S hk rev (fsPair W a).2 (fsSeg W (a+1) l) := by
    apply fsPairChain_of_getElem
    intro j hj
    have hj' : j+1 < l+1 := by simpa using hj
    have hget (z : ℕ) (hz : z < l+1) :
        (fsPair W a::fsSeg W (a+1) l)[z]'(by simpa using hz)=fsPair W (a+z) := by
      simpa only [fsSeg_cons] using fsSeg_get W a (l+1) z hz
    rw [hget j (by omega),hget (j+1) hj']
    have A := (hb (a+j) (by omega) (by omega)).2
    have B := (hb (a+(j+1)) (by omega) (by omega)).1
    apply hpair
    · intro he
      have H := ocoord_inj k hk rev A.1 A.2.le B.1 B.2.le he
      have H' := fsPair_gap_distinct hk hn hW (a+j) 1 (by omega) (by omega)
        (fun z hz h'z => by omega)
      exact H' (by simpa [Nat.add_assoc] using H)
    · exact fs_coord_ne_last _ A.1 A.2
    · exact fs_coord_ne_last _ B.1 B.2
  obtain ⟨x,hx,y,hy,hxy⟩ := fs_open_path hw hST hZT (fsPair W a) (fsSeg W (a+1) l)
    hstart hchain (by rw [fsSeg_end];exact hfinish)
  exact ⟨x,hx,y,hy,by rw [fsSeg_cons];exact hxy⟩

omit [Fintype C] [DecidableEq C] in
theorem fs_hold_seg {W : List (ℕ×ℕ)} (a l : ℕ) {t : Tuple k C} (ht : t∈T)
    (h : ∀ j,a ≤ j→j < a+l→(fsPair W j).1=(fsPair W j).2) :
    MixedReach k hk rev T (fsSeg W a l) t t := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [fsSeg_cons]
    refine ⟨t,ht,?_,ih (a+1) ?_⟩
    · rw [h a (by omega) (by omega)]
    · intro j h1 h2
      exact h j (by omega) (by omega)

end LSZTightCycles.GeneralCycle
