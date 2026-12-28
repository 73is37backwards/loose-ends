module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRankTape
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCKernel
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCExtreme
@[expose] public section

namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle
variable {n k : ℕ} {hk : 3≤k} {hn : k+2≤n}
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {T K : Finset (Tuple k C)} {rev : Bool}
variable {w : C→ℝ}

def Overlap (k : ℕ) (hk : 3≤k) (rev : Bool) (K : Finset (Tuple k C)) (a b : ℕ) : Prop :=
  ∃ x∈K, ∃ y∈K, x (ocoord k hk rev a)=y (ocoord k hk rev b)

omit [Fintype C] in
theorem overlap_iff_not_disjoint {a b : ℕ} :
    Overlap k hk rev K a b ↔ ¬Disjoint (projection K (ocoord k hk rev a))
      (projection K (ocoord k hk rev b)) := by
  classical
  constructor
  · rintro ⟨x,hx,y,hy,he⟩ h
    exact Finset.disjoint_left.mp h (projection_mem hx _) (he.symm ▸ projection_mem hy _)
  · intro h
    rw [Finset.disjoint_left] at h
    push Not at h
    obtain ⟨c,hc,hc'⟩ := h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hc
    obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hc'
    exact ⟨x,hx,y,hy,he.trans he'.symm⟩

theorem overlap_large (hw : weightOK w) {a b : ℕ}
    (ha : (1/2:ℝ)<colorMass w (projection K (ocoord k hk rev a)))
    (hb : (1/2:ℝ)<colorMass w (projection K (ocoord k hk rev b))) :
    Overlap k hk rev K a b := by
  obtain ⟨c,hc,hc'⟩ := exists_color_of_large_projections hw ha hb
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hc
  obtain ⟨y,hy,he'⟩ := Finset.mem_image.mp hc'
  exact ⟨x,hx,y,hy,he.trans he'.symm⟩

omit [Fintype C] [DecidableEq C] in
theorem close_one (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {a b : ℕ} {W : List ℕ}
    (hreal : WordRealized n k ((a,b)::W.map diagPair))
    (hjoin : JoinOn k hk rev T K W) (hov : Overlap k hk rev K a b) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := hov
  have H := mixed_single (hk:=hk) (rev:=rev) (hKT hy) he
  have H' := mixed_diag.mpr (hjoin y hy x hx)
  exact hnot (admits_of_word hn hreal (hKT hx) (by
    simpa using mixed_join H H'))

omit [Fintype C] [DecidableEq C] in
theorem close_two (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {a b c d : ℕ} {U V : List ℕ}
    (hreal : WordRealized n k ([(a,b)]++U.map diagPair++[(c,d)]++V.map diagPair))
    (hU : JoinOn k hk rev T K U) (hV : JoinOn k hk rev T K V)
    (hov : Overlap k hk rev K a b) (hov' : Overlap k hk rev K c d) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := hov
  obtain ⟨s,hs,t,ht,he'⟩ := hov'
  have H1 := mixed_single (hk:=hk) (rev:=rev) (hKT hy) he
  have H2 := mixed_diag.mpr (hU y hy s hs)
  have H3 := mixed_single (hk:=hk) (rev:=rev) (hKT ht) he'
  have H4 := mixed_diag.mpr (hV t ht x hx)
  exact hnot (admits_of_word hn hreal (hKT hx) (mixed_join (mixed_join (mixed_join H1 H2) H3) H4))

omit [Fintype C] [DecidableEq C] in
theorem close_three (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {a b c d e f : ℕ} {U V W : List ℕ}
    (hreal : WordRealized n k ([(a,b)]++U.map diagPair++[(c,d)]++V.map diagPair++[(e,f)]++W.map diagPair))
    (hU : JoinOn k hk rev T K U) (hV : JoinOn k hk rev T K V) (hW : JoinOn k hk rev T K W)
    (hov : Overlap k hk rev K a b) (hov' : Overlap k hk rev K c d)
    (hov'' : Overlap k hk rev K e f) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := hov
  obtain ⟨s,hs,t,ht,he'⟩ := hov'
  obtain ⟨v,hv,z,hz,he''⟩ := hov''
  have H1 := mixed_single (hk:=hk) (rev:=rev) (hKT hy) he
  have H2 := mixed_diag.mpr (hU y hy s hs)
  have H3 := mixed_single (hk:=hk) (rev:=rev) (hKT ht) he'
  have H4 := mixed_diag.mpr (hV t ht v hv)
  have H5 := mixed_single (hk:=hk) (rev:=rev) (hKT hz) he''
  have H6 := mixed_diag.mpr (hW z hz x hx)
  exact hnot (admits_of_word hn hreal (hKT hx)
    (mixed_join (mixed_join (mixed_join (mixed_join (mixed_join H1 H2) H3) H4) H5) H6))

omit [Fintype C] [DecidableEq C] in
theorem close_four (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {a b c d e f g h : ℕ} {U V W Z : List ℕ}
    (hreal : WordRealized n k ([(a,b)]++U.map diagPair++[(c,d)]++V.map diagPair++
      [(e,f)]++W.map diagPair++[(g,h)]++Z.map diagPair))
    (hU : JoinOn k hk rev T K U) (hV : JoinOn k hk rev T K V)
    (hW : JoinOn k hk rev T K W) (hZ : JoinOn k hk rev T K Z)
    (hov : Overlap k hk rev K a b) (hov' : Overlap k hk rev K c d)
    (hov'' : Overlap k hk rev K e f) (hov''' : Overlap k hk rev K g h) : False := by
  obtain ⟨x,hx,y,hy,he⟩ := hov
  obtain ⟨s,hs,t,ht,he'⟩ := hov'
  obtain ⟨v,hv,z,hz,he''⟩ := hov''
  obtain ⟨u,hu,r,hr,he'''⟩ := hov'''
  have H1 := mixed_single (hk:=hk) (rev:=rev) (hKT hy) he
  have H2 := mixed_diag.mpr (hU y hy s hs)
  have H3 := mixed_single (hk:=hk) (rev:=rev) (hKT ht) he'
  have H4 := mixed_diag.mpr (hV t ht v hv)
  have H5 := mixed_single (hk:=hk) (rev:=rev) (hKT hz) he''
  have H6 := mixed_diag.mpr (hW z hz u hu)
  have H7 := mixed_single (hk:=hk) (rev:=rev) (hKT hr) he'''
  have H8 := mixed_diag.mpr (hZ r hr x hx)
  exact hnot (admits_of_word hn hreal (hKT hx)
    (mixed_join (mixed_join (mixed_join (mixed_join (mixed_join (mixed_join
      (mixed_join H1 H2) H3) H4) H5) H6) H7) H8))

omit [Fintype C] [DecidableEq C] in
theorem close_intermediate (hnot : ¬Admits n k hk hn T)
    {j : ℕ} {U V : List ℕ}
    (hreal : WordRealized n k ([(1,j)]++U.map diagPair++[(k,j)]++V.map diagPair))
    (hkmem : k∈V) {u v t : Tuple k C} (hu : u∈T) (hv : v∈T) (ht : t∈T)
    (hmatch : v (ocoord k hk rev 1)=u (ocoord k hk rev j))
    (hz : u (ocoord k hk rev k)=t (ocoord k hk rev j))
    (hy : t (ocoord k hk rev k)=v (ocoord k hk rev k)) : False := by
  have H1 := mixed_single (hk:=hk) (rev:=rev) hu hmatch
  have H2 : MixedReach k hk rev T (U.map diagPair) u u := mixed_hold hu
  have H3 := mixed_single (hk:=hk) (rev:=rev) ht hz
  have H4 := mixed_switch_diag hkmem ht hv hy
  exact hnot (admits_of_word hn hreal hv (mixed_join (mixed_join (mixed_join H1 H2) H3) H4))

omit [Fintype C] [DecidableEq C] in
theorem close_prefix (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {j : ℕ} {U V : List ℕ}
    (hreal : WordRealized n k ([(1,k)]++U.map diagPair++[(j,j)]++V.map diagPair))
    (hjoin : JoinOn k hk rev T K U)
    {u v t : Tuple k C} (ht : t∈T) (hu : u∈K) (hv : v∈K)
    (hz : t (ocoord k hk rev 1)=u (ocoord k hk rev k))
    (hy : v (ocoord k hk rev j)=t (ocoord k hk rev j)) : False := by
  have H1 := mixed_single (hk:=hk) (rev:=rev) (hKT hu) hz
  have H2 := mixed_diag.mpr (hjoin u hu v hv)
  have H3 := mixed_single (hk:=hk) (rev:=rev) ht hy
  have H4 : MixedReach k hk rev T (V.map diagPair) t t := mixed_hold ht
  exact hnot (admits_of_word hn hreal ht (mixed_join (mixed_join (mixed_join H1 H2) H3) H4))

omit [Fintype C] [DecidableEq C] in
theorem close_suffix (hKT : K⊆T) (hnot : ¬Admits n k hk hn T)
    {j : ℕ} {U V : List ℕ}
    (hreal : WordRealized n k ([(1,k)]++U.map diagPair++[(j,j)]++V.map diagPair))
    (hjoin : JoinOn k hk rev T K V)
    {u v t : Tuple k C} (ht : t∈T) (hu : u∈K) (hv : v∈K)
    (hz : u (ocoord k hk rev 1)=t (ocoord k hk rev k))
    (hy : t (ocoord k hk rev j)=v (ocoord k hk rev j)) : False := by
  have H1 := mixed_single (hk:=hk) (rev:=rev) ht hz
  have H2 : MixedReach k hk rev T (U.map diagPair) t t := mixed_hold ht
  have H3 := mixed_single (hk:=hk) (rev:=rev) (hKT hv) hy
  have H4 := mixed_diag.mpr (hjoin v hv u hu)
  exact hnot (admits_of_word hn hreal (hKT hu) (mixed_join (mixed_join (mixed_join H1 H2) H3) H4))

omit [Fintype C] [DecidableEq C] in
theorem close_special_three (hnot : ¬Admits n k hk hn T)
    {U V W : List ℕ}
    (hreal : WordRealized n k ([(k,2)]++U.map diagPair++[(1,k)]++V.map diagPair++
      [(k-1,1)]++W.map diagPair))
    {u v t : Tuple k C} (ht : t∈T) (hu : u∈T) (hv : v∈T)
    (h1 : u (ocoord k hk rev k)=t (ocoord k hk rev 2))
    (h2 : t (ocoord k hk rev 1)=v (ocoord k hk rev k))
    (h3 : v (ocoord k hk rev (k-1))=u (ocoord k hk rev 1)) : False := by
  have H1 := mixed_single (hk:=hk) (rev:=rev) ht h1
  have H2 : MixedReach k hk rev T (U.map diagPair) t t := mixed_hold ht
  have H3 := mixed_single (hk:=hk) (rev:=rev) hv h2
  have H4 : MixedReach k hk rev T (V.map diagPair) v v := mixed_hold hv
  have H5 := mixed_single (hk:=hk) (rev:=rev) hu h3
  have H6 : MixedReach k hk rev T (W.map diagPair) u u := mixed_hold hu
  exact hnot (admits_of_word hn hreal hu
    (mixed_join (mixed_join (mixed_join (mixed_join (mixed_join H1 H2) H3) H4) H5) H6))

end LSZTightCycles.GeneralCycle
