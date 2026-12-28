module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalOutside
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset
open scoped BigOperators

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {k r : ℕ} {hk : 3≤k} {rev : Bool}
variable {w : C→ℝ} {K T : Finset (Tuple k C)} {A : Finset C}

theorem fs_outside_a (hk4 : 4≤k) (hr : 2≤r) (hrk : r≤k-2)
    (hw : weightOK w) (hKT : K⊆T)
    (hnot : ¬ Admits (k+r) k hk (by omega) T)
    (hK : ∀ t∈K,t (ocoord k hk rev k)∈A ∧ ∀ i:Fin k,i≠ocoord k hk rev k→t i∉A)
    (hSingle : ∀ c∈A, ∀ i:Fin k,i≠ocoord k hk rev k →
      (99/100:ℝ)<colorMass w (projection (fsLastFiber K hk rev c) i))
    (hPair : ∀ c∈A, ∀ i j:Fin k,i≠j→i≠ocoord k hk rev k→j≠ocoord k hk rev k →
      (99/100:ℝ)<pairMass w (pairProjection (fsLastFiber K hk rev c) i j))
    (hP : 0<fsProductFiber (k:=k) w A) (hA : colorMass w A<1/20)
    (c : C) (hc : c∈A) (t : Tuple k C) (ht : t∈T)
    (hx : t (ocoord k hk rev k)∉A)
    (hy : t (ocoord k hk rev 1)∈A)
    (hxD : t (ocoord k hk rev k)∉fsFirstBad w K (ocoord k hk rev 1) A) : False := by
  let W := tape (k+r) k (fsExteriorAP k r)
  have hW : WordRealized (k+r) k W := ⟨_,fsExteriorA_order k r hr hrk,rfl⟩
  have H0 : fsPair W 0=(1,k) := by
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsExteriorA_zero_pair k r hk4 hr hrk
  have H1 : fsPair W 1=(1,k) := by
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsExteriorA_one_pair k r hk4 hr hrk
  have HE : fsPair W (k+1)=(k,k) := by
    rw [fsPair_actual_lt _ _ (by omega)]
    exact fsExteriorA_exit_pair k r hk4 hr hrk
  have HB (a : ℕ) (ha : 2≤a) (han : a<k+r) (hak : a≠k+1) :
      (fsPair W a).1<k ∧ (fsPair W a).2<k := by
    rw [fsPair_actual_lt _ _ han]
    have H := fsExteriorA_other_pair k r hk4 hr hrk ⟨a,han⟩ (by change a≠0;omega)
      (by change a≠1;omega) (by exact hak)
    exact ⟨H.2.1,H.2.2.2⟩
  have Hleft (a : ℕ) (ha : 2≤a) (ha' : a≤2+(k-2)) :=
    HB a ha (by omega) (by omega)
  let Y := fsLastFiber K hk rev (t (ocoord k hk rev 1))
  let X := K.filter (fun u=>u (ocoord k hk rev 1)=t (ocoord k hk rev k))
  have hYT : Y⊆T := fun u hu=>hKT (mem_filter.mp hu).1
  have hXT : X⊆T := fun u hu=>hKT (mem_filter.mp hu).1
  have hp (d : C) (hd : d∈A) (i j : Fin k) (hij : i≠j) (hi : i≠ocoord k hk rev k)
      (hj : j≠ocoord k hk rev k) :
      (9/10:ℝ)<pairMass w (pairProjection (fsLastFiber K hk rev d) i j) :=
    lt_trans (by norm_num) (hPair d hd i j hij hi hj)
  have hsingle (d : C) (hd : d∈A) (a : ℕ) (ha : 1≤a) (hak : a<k) :
      (4/5:ℝ)<colorMass w (projection (fsLastFiber K hk rev d) (ocoord k hk rev a)) :=
    lt_trans (by norm_num) (hSingle d hd _ (fs_coord_ne_last _ ha hak))
  have hright : ∃ d∈A, ∃ b∈fsLastFiber K hk rev d, ∃ u∈X,
      MixedReach k hk rev T (fsSeg W (k+2) (r-2)) b u := by
    by_cases hr2 : r=2
    · have hmass : (19/20:ℝ)*fsProductFiber (k:=k) w A ≤ fiberMass w (ocoord k hk rev 1)
          (t (ocoord k hk rev k)) K := by
        by_contra! h
        exact hxD ((fsFirstBad_mem w K (ocoord k hk rev 1) A _).2 ⟨hx,h⟩)
      have hne : X.Nonempty := by
        by_contra! h
        have hE : X=∅ := h
        have H := fiber_proj_slice w K (ocoord k hk rev 1) (t (ocoord k hk rev k))
        change fiberMass w (ocoord k hk rev 1) (t (ocoord k hk rev k)) X = _ at H
        rw [hE,fiberMass_empty] at H
        linarith
      obtain ⟨u,hu⟩ := hne
      have huK := (mem_filter.mp hu).1
      refine ⟨u (ocoord k hk rev k),(hK u huK).1,u,mem_filter.mpr ⟨huK,rfl⟩,u,hu,?_⟩
      simp only [hr2,Nat.sub_self,fsSeg_nil]
      rfl
    · have Hright (a : ℕ) (ha : k+2≤a) (ha' : a≤k+2+(r-3)) :=
        HB a (by omega) (by omega) (by omega)
      have bn := fsPair_bounds hk (by omega) hW (k+r-1)
      have nen : 1<(fsPair W (k+r-1)).2 := by
        have H := fsPair_gap_distinct hk (by omega) hW (k+r-1) 1 (by omega) (by omega)
          (fun a ha hab=>by omega)
        have hlen : W.length=k+r := tape_length _ _ _
        rw [show k+r-1+1=0+W.length by omega,fsFinalPair_period,H0] at H
        omega
      have hsX : (4/5:ℝ)<colorMass w (projection X (ocoord k hk rev (fsPair W (k+r-1)).2)) := by
        have L := fs_first_projection_large hw hk K _ _ _ (fsFirst_ne_last hk rev)
          (fs_coord_ne_first _ nen bn.2.2.2) (fs_coord_ne_last _ bn.2.2.1 (Hright (k+r-1) (by omega) (by omega)).2)
          A hK _ hx hxD hP hA
        exact lt_trans (by norm_num) L
      have hST : fsLastFiber K hk rev c⊆T := fun u hu=>hKT (mem_filter.mp hu).1
      obtain ⟨b,hb,u,hu,hR⟩ := fs_open_seg (n:=k+r) (hk:=hk) (rev:=rev) (by omega)
        hw hST hXT hW (k+2) (r-3) Hright (hp c hc)
        (hsingle c hc _ (fsPair_bounds hk (by omega) hW (k+2)).1 (Hright _ (by omega) (by omega)).1)
        (by simpa only [show k+2+(r-3)=k+r-1 by omega] using hsX)
      exact ⟨c,hc,b,hb,u,hu,by simpa only [show r-2=r-3+1 by omega] using hR⟩
  obtain ⟨d,hd,b,hb,u,hu,hR⟩ := hright
  let S := fsLastFiber K hk rev d
  have hST : S⊆T := fun u hu=>hKT (mem_filter.mp hu).1
  obtain ⟨v,hv,a,ha,hL⟩ := fs_open_seg (n:=k+r) (hk:=hk) (rev:=rev) (by omega)
    hw hYT hST hW 2 (k-2) Hleft (hp _ hy)
    (hsingle _ hy _ (fsPair_bounds hk (by omega) hW 2).1 (Hleft _ (by omega) (by omega)).1)
    (hsingle d hd _ (fsPair_bounds hk (by omega) hW (2+(k-2))).2.2.1 (Hleft _ (by omega) (by omega)).2)
  have h0 : MixedReach k hk rev T [fsPair W 0] u t := by
    rw [H0]
    exact mixed_single ht (mem_filter.mp hu).2
  have h1 : MixedReach k hk rev T [fsPair W 1] t v := by
    rw [H1]
    exact mixed_single (hYT hv) (mem_filter.mp hv).2.symm
  have hE : MixedReach k hk rev T [fsPair W (k+1)] a b := by
    rw [HE]
    exact mixed_single (hST hb) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hL' : MixedReach k hk rev T (fsSeg W 2 (k+1-2)) v a := by
    simpa only [show k+1-2=k-2+1 by omega] using hL
  have hR' : MixedReach k hk rev T (fsSeg W (k+1+1) (k+r-(k+1)-1)) b u := by
    simpa only [show k+1+1=k+2 by omega,show k+r-(k+1)-1=r-2 by omega] using hR
  apply hnot
  apply admits_of_word (by omega) hW (hXT hu)
  rw [fsOutside_split W (k+r) (k+1) (by omega) (by omega) (tape_length _ _ _)]
  exact mixed_join (mixed_join (mixed_join (mixed_join h0 h1) hL') hE) hR'

end LSZTightCycles.GeneralCycle
