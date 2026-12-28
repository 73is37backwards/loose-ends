module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalPairs
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalSegments
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSDeficit
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset
open scoped BigOperators

theorem fsPair_actual_lt {n k : ℕ} (P : ℕ→ℕ) (i : ℕ) (hi : i<n) :
    fsPair (tape n k P) i=rankPair k P (⟨i,hi⟩ : Fin n) := by
  rw [fsPair_actual (by omega)]
  congr
  exact Nat.mod_eq_of_lt hi

theorem fsSep_split (W : List (ℕ×ℕ)) (k r : ℕ) (hr : 2≤r) (hk : 3≤k) (hW : W.length=k+r) :
    W = [fsPair W 0] ++ fsSeg W 1 (r-1) ++ [fsPair W r] ++ fsSeg W (r+1) (k-1) := by
  conv_lhs => rw [←fsSeg_full W,hW]
  -- Use associativity and split the full length.
  have e : k+r=1+(r-1)+1+(k-1) := by omega
  conv_lhs => rw [e,fsSeg_append,fsSeg_append,fsSeg_append]
  simp only [Nat.zero_add,fsSeg_one]
  rw [show 1+(r-1)=r by omega]

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {k r : ℕ} {hk : 3≤k} {rev : Bool}
variable {w : C→ℝ} {K T : Finset (Tuple k C)} {A : Finset C}

def fsLastFiber (K : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool) (c : C) :=
  K.filter (fun t=> t (ocoord k hk rev k)=c)

theorem fs_final_good (hr : 2≤r) (hrk : r<k) (hw : weightOK w) (hKT : K⊆T)
    (hnot : ¬ Admits (k+r) k hk (by omega) T)
    (hSingle : ∀ c∈A, ∀ i:Fin k,i≠ocoord k hk rev k →
      (99/100:ℝ)<colorMass w (projection (fsLastFiber K hk rev c) i))
    (hPair : ∀ c∈A, ∀ i j:Fin k,i≠j→i≠ocoord k hk rev k→j≠ocoord k hk rev k →
      (99/100:ℝ)<pairMass w (pairProjection (fsLastFiber K hk rev c) i j)) :
    ∀ t∈T,t (ocoord k hk rev k)∈A→∀ i:Fin k,i≠ocoord k hk rev k→t i∉A := by
  intro t ht hy i hi hz
  obtain ⟨j,hj,hjk,he⟩ := ocoord_surj k hk rev i
  have hj' : j<k := by
    by_contra! h
    have H : j=k := by omega
    exact hi (by simpa [H] using he.symm)
  let W := tape (k+r) k (fsSepP k r j)
  have hW : WordRealized (k+r) k W := ⟨_,fsSep_order k r j hr hrk hj hj',rfl⟩
  have hz0 : fsPair W 0=(k,j) := by
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsSep_zero_pair k r j hk hr hrk hj hj'
  have hex : fsPair W r=(k,k) := by
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsSep_exit_pair k r j hk hr hrk hj hj'
  have hmid : ∀ a,1≤a→a<r→(fsPair W a).1=(fsPair W a).2 := by
    intro a ha har
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsSep_middle_pair k r j hk hr hrk hj hj' _ ha har
  have hband (a : ℕ) (ha : r+1≤a) (ha' : a≤r+1+(k-2)) :
      (fsPair W a).1<k ∧ (fsPair W a).2<k := by
    rw [fsPair_actual_lt _ _ (by omega)]
    have H := fsSep_other_pair k r j hk hr hrk hj hj' ⟨a,by omega⟩ (by change r<a; omega)
    exact ⟨H.2.1,H.2.2.2⟩
  let Y := fsLastFiber K hk rev (t (ocoord k hk rev k))
  let Z := fsLastFiber K hk rev (t i)
  have hYT : Y⊆T := fun x hx=>hKT (mem_filter.mp hx).1
  have hZT : Z⊆T := fun x hx=>hKT (mem_filter.mp hx).1
  have hs : (4/5:ℝ)<colorMass w (projection Y (ocoord k hk rev (fsPair W (r+1)).1)) := by
    have H := fsPair_bounds hk (by omega) hW (r+1)
    have H' := hband (r+1) (by omega) (by omega)
    have L := hSingle _ hy _ (fs_coord_ne_last _ H.1 H'.1)
    exact lt_trans (by norm_num) L
  have hf : (4/5:ℝ)<colorMass w (projection Z (ocoord k hk rev (fsPair W (r+1+(k-2))).2)) := by
    have H := fsPair_bounds hk (by omega) hW (r+1+(k-2))
    have H' := hband (r+1+(k-2)) (by omega) (by omega)
    have L := hSingle _ hz _ (fs_coord_ne_last _ H.2.2.1 H'.2)
    exact lt_trans (by norm_num) L
  obtain ⟨u,hu,v,hv,hpath⟩ := fs_open_seg (n:=k+r) (hk:=hk) (rev:=rev) (by omega)
    hw hYT hZT hW (r+1) (k-2) hband
    (fun a b hab ha hb=>lt_trans (by norm_num) (hPair _ hy a b hab ha hb)) hs hf
  have h0 : MixedReach k hk rev T [fsPair W 0] v t := by
    rw [hz0]
    apply mixed_single ht
    rw [he]
    exact (mem_filter.mp hv).2
  have h1 : MixedReach k hk rev T (fsSeg W 1 (r-1)) t t :=
    fs_hold_seg 1 (r-1) ht (fun a ha ha'=>hmid a ha (by omega))
  have h2 : MixedReach k hk rev T [fsPair W r] t u := by
    rw [hex]
    exact mixed_single (hYT hu) (mem_filter.mp hu).2.symm
  have h3 : MixedReach k hk rev T (fsSeg W (r+1) (k-1)) u v := by
    rw [show k-1=(k-2)+1 by omega]
    exact hpath
  apply hnot
  apply admits_of_word (by omega) hW (hZT hv)
  rw [fsSep_split W k r hr hk (tape_length _ _ _)]
  exact mixed_join (mixed_join (mixed_join h0 h1) h2) h3

end LSZTightCycles.GeneralCycle
