module
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCWordArguments
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCSeparation
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCArithmetic
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCFiber
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCDeficit
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCArgument
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCEuler
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle
open scoped BigOperators
set_option maxHeartbeats 6000000

/-- Finite rank-word certificate for the coprime minimum lengths.
All fields are proved by the explicit arithmetic rank constructions. -/
structure CoprimeTapeData (n k h : ℕ) where
  B : Finset (List ℕ)
  good : Finset ℕ
  Bcard : B.card≤2*k
  Bspec : ∀ W∈B, (∀ a∈W,1≤a ∧ a≤k) ∧ (∀ a,W.count a≤2) ∧ 4*h≤W.length
  goodcard : 21*k≤25*good.card
  goodbounds : ∀ j∈good,2≤j ∧ j<k
  endpoint : ∃ W∈B, WordRealized n k ((1,k)::W.map diagPair)
  firstException : ∃ U∈B, ∃ V : List ℕ,
    WordRealized n k ([(1,k)]++U.map diagPair++[(k,k)]++V.map diagPair)
  exteriorX : ∃ U V : List ℕ, V∈B ∧
    WordRealized n k ([(1,k)]++U.map diagPair++[(1,1)]++V.map diagPair)
  exteriorMatch : ∃ U V : List ℕ, (U∈B ∨ V∈B) ∧
    WordRealized n k ([(1,k)]++U.map diagPair++[(2,2)]++V.map diagPair)
  general : ∀ j,2≤j → j<k → ∃ U V : List ℕ,
    WordRealized n k ([(1,j)]++U.map diagPair++[(k,j)]++V.map diagPair) ∧ k∈V ∧
    (j∈good → U∈B ∧ V∈B)
  special : ∃ U V W : List ℕ, WordRealized n k ([(k,2)]++U.map diagPair++[(1,k)]++V.map diagPair++
    [(k-1,1)]++W.map diagPair)

variable {C : Type*} [Fintype C] [DecidableEq C]

def ccConditions {n k : ℕ} (hk : 3≤k) (data : CoprimeTapeData n k (ccH k)) :=
    gcConditions (ccH k) (2*ccH k) (gcOrientedWords (ocoord k hk) data.B)

theorem cc_conditions_card {n k : ℕ} (hk : 3≤k) (data : CoprimeTapeData n k (ccH k)) :
    (ccConditions hk data).card≤8*k := by
  have H := gcConditions_card (ccH k) (2*ccH k) (gcOrientedWords (ocoord k hk) data.B)
  have H' := gcOrientedWords_card (ocoord k hk) data.B
  have HB := data.Bcard
  unfold ccConditions
  omega

theorem cc_conditions_spec {n k : ℕ} (hk : 3≤k) (data : CoprimeTapeData n k (ccH k)) :
    ∀ W∈ccConditions hk data,W.Nodup ∧ W.length=ccH k := by
  apply gcConditions_spec
  intro W hW
  have aux : ∀ rev : Bool, ∀ U∈data.B,
      ccH k ≤ ((U.map (ocoord k hk rev)).take (2*ccH k)).dedup.length ∧
        ccH k ≤ ((U.map (ocoord k hk rev)).reverse.take (2*ccH k)).dedup.length := by
    intro rev U hU
    obtain ⟨hb,hc,hl⟩ := data.Bspec U hU
    apply gc_dedup_len_two
    · exact gc_count_map_of_injOn U _ (fun a ha b hb' he =>
        ocoord_inj k hk rev (hb a ha).1 (hb a ha).2 (hb b hb').1 (hb b hb').2 he) hc
    · simpa only [List.length_map] using hl
  simp only [gcOrientedWords,Finset.mem_union,Finset.mem_image] at hW
  rcases hW with ⟨U,hU,rfl⟩|⟨U,hU,rfl⟩
  · exact aux false U hU
  · exact aux true U hU

theorem cc_join {n k : ℕ} (hk : 3≤k) (data : CoprimeTapeData n k (ccH k))
    {w : C→ℝ} {T : Finset (Tuple k C)} (hw : weightOK w) (rev : Bool)
    {W : List ℕ} (hW : W∈data.B) : JoinOn k hk rev T (kernel w T (ccConditions hk data)) W := by
  intro x hx y hy
  exact gcConditions_connect (ccH k) (2*ccH k) (gcOrientedWords (ocoord k hk) data.B)
    hw (gcOrientedWords_mem _ _ rev hW) (by
      simp only [List.length_map]
      have := (data.Bspec W hW).2.2
      omega) hx hy

theorem cc_upper_oriented {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (hkbig : 1321≤k)
    (data : CoprimeTapeData n k (ccH k)) (rev : Bool)
    (T : Finset (Tuple k C)) (hnot : ¬Admits n k hk hn T)
    (w : C→ℝ) (hw : weightOK w)
    (hmax : ∀ v, weightOK v → mass v T ≤ mass w T)
    (hpositive : ∀ t∈T, ∀ i, 0<w (t i))
    (ha_le_x : colorMass w (projection (kernel w T (ccConditions hk data)) (ocoord k hk rev k)) ≤
      colorMass w (projection (kernel w T (ccConditions hk data)) (ocoord k hk rev 1))) :
    mass w T ≤ tcDelta k := by
  classical
  by_contra! hp
  let K := kernel w T (ccConditions hk data)
  let first := ocoord k hk rev 1
  let second := ocoord k hk rev 2
  let last := ocoord k hk rev k
  let I := data.good.image (ocoord k hk rev)
  let A := projection K last
  let X := projection K first
  let D := Finset.univ \ (A∪X)
  let E := (Finset.univ \ A) \ projection K second
  have hK : K⊆T := kernel_subset w T _
  have hne : first ≠ last := by
    intro he
    have H := ocoord_inj k hk rev (by omega : 1≤1) (by omega : 1≤k)
      (by omega : 1≤k) (le_refl k) he
    omega
  have hsne : second≠last := by
    intro he
    have H := ocoord_inj k hk rev (by omega : 1≤2) (by omega : 2≤k)
      (by omega : 1≤k) (le_refl k) he
    omega
  have hfirst : first∉I := by
    intro he
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp he
    have H := data.goodbounds j hj
    have E := ocoord_inj k hk rev (by omega : 1≤j) H.2.le (by omega : 1≤1) (by omega : 1≤k) hje
    omega
  have hlast : last∉I := by
    intro he
    obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp he
    have H := data.goodbounds j hj
    have E := ocoord_inj k hk rev (by omega : 1≤j) H.2.le (by omega : 1≤k) (le_refl k) hje
    omega
  have hcard : 21*k≤25*I.card := by
    have H : I.card=data.good.card := by
      unfold I
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      have ha' := data.goodbounds a ha
      have hb' := data.goodbounds b hb
      exact ocoord_inj k hk rev (by omega) ha'.2.le (by omega) hb'.2.le he
    rw [H]
    exact data.goodcard
  have join (W : List ℕ) (hW : W∈data.B) : JoinOn k hk rev T K W :=
    cc_join hk data hw rev hW
  obtain ⟨W,hW,hreal⟩ := data.endpoint
  have hAX : Disjoint A X := by
    by_contra h
    have hOv : Overlap k hk rev K 1 k :=
      overlap_iff_not_disjoint.mpr (fun h' => h h'.symm)
    exact close_one hK hnot hreal (join W hW) hOv
  have hlocal : ∀ i∈I, Disjoint (projection K i) X ∨ Disjoint (projection K i) A := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hjb := data.goodbounds j hj
    obtain ⟨U,V,hreal,_,hUV⟩ := data.general j hjb.1 hjb.2
    by_contra! H
    exact close_two hK hnot hreal (join U (hUV hj).1) (join V (hUV hj).2)
      (overlap_iff_not_disjoint.mpr (fun h => H.1 h.symm))
      (overlap_iff_not_disjoint.mpr (fun h => H.2 h.symm))
  have hthreshold : (2/3:ℝ)^ccR k < mass w T/2 :=
    (cc_complement k hkbig).trans_lt (cc_core_mass k hkbig _ hp).1
  have hloss : ∀ i c, fiberMass w i c (T\K)≤ccEps k := by
    intro i c
    have HH := kernel_fiber_loss (r:=ccR k) (words:=ccConditions hk data) hw
      (fun W hW => ⟨(cc_conditions_spec hk data W hW).1, by
        rw [(cc_conditions_spec hk data W hW).2]; rfl⟩)
      (by have := (cc_params k hkbig).1; omega) hthreshold i c
    apply HH.trans
    unfold ccEps ccEta
    have hcardReal : ((ccConditions hk data).card:ℝ)≤8*(k:ℝ) := by
      exact_mod_cast cc_conditions_card hk data
    gcongr
  have hmLoss := mass_loss_of_fiber hw (T\K) last (ccEps k) (hloss last)
  rw [mass_sdiff w hK] at hmLoss
  have hcore := (cc_core_mass k hkbig _ hp).2
  have hq : (73/200:ℝ)<(k:ℝ)*mass w K := by
    have H := mul_le_mul_of_nonneg_left hmLoss (Nat.cast_nonneg k)
    nlinarith
  obtain ⟨hsep,hqcap⟩ := core_separation_general hw (by omega : 0<k)
    K first last I hne hfirst hlast hcard hAX ha_le_x hlocal hq
  have htau := cc_t_from_q k I.card hcard (colorMass w A) (mass w K)
    (colorMass_nonneg hw A) (colorMass_le_one hw A) hq hqcap
  have hEuler : ∀ c∈A, ∑ i, fiberMass w i c T=(k:ℝ)*mass w T := by
    intro c hc
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hc
    have H := hpositive u (hK hu) last
    rw [he] at H
    exact euler_fiberSum hw hmax H
  have hproj := cc_core_fiber_projection hw hkbig T K hK first last I hne hfirst hlast
    hcard hAX hsep hloss hcore htau.1.le hEuler
  have hGood : ∀ t∈T, t last∈A → ∀ i, i≠last → t i∉A := by
    intro t ht hty i hi hti
    obtain ⟨j,hj1,hj2,hje⟩ := ocoord_surj k hk rev i
    have hjk : j<k := by
      by_contra! hc
      have he : j=k := by omega
      exact hi (by simpa [he,last] using hje.symm)
    obtain ⟨v,hv,hy⟩ := Finset.mem_image.mp hty
    obtain ⟨u,hu,hz⟩ := Finset.mem_image.mp hti
    by_cases hj : j=1
    · have hfi : first=i := by simpa [first,hj] using hje
      have hzf : t first=u last := by rw [hfi]; exact hz.symm
      obtain ⟨U,hU,V,hreal⟩ := data.firstException
      exact close_prefix hK hnot hreal (join U hU) ht hu hv hzf hy
    · have hjvalid : 2≤j := by omega
      obtain ⟨U,V,hreal,hkmem,_⟩ := data.general j hjvalid hjk
      have hzproj := hproj (t i) hti i hi
      have hyproj := hproj (t last) hty first hne
      obtain ⟨c,hc1,hc2⟩ := exists_color_of_large_projections hw hzproj hyproj
      obtain ⟨u',hu',he1⟩ := Finset.mem_image.mp hc1
      obtain ⟨v',hv',he2⟩ := Finset.mem_image.mp hc2
      have huK := (Finset.mem_filter.mp hu').1
      have hvK := (Finset.mem_filter.mp hv').1
      have hz' := (Finset.mem_filter.mp hu').2
      have hy' := (Finset.mem_filter.mp hv').2
      have hmatch : v' first=u' (ocoord k hk rev j) := by simpa [hje] using he2.trans he1.symm
      exact close_intermediate hnot hreal hkmem (hK huK) (hK hvK) ht hmatch
        (by simpa [hje] using hz') hy'.symm
  have hBad : ∀ t∈T, t last∉A → t first∈D ∨ t last∈D ∨ t second∈E := by
    intro t ht hnA
    by_contra! H
    have hx : t last∈X := by
      by_contra hnX
      exact H.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hnA hnX⟩)
    have hfirstIn : t first∈A ∨ t first∈X := by
      by_contra! h
      exact H.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_union.mp he).elim h.1 h.2⟩)
    obtain ⟨u,hu,he1⟩ := Finset.mem_image.mp hx
    rcases hfirstIn with hA|hX
    · have h2 : t second∈A ∨ t second∈projection K second := by
        by_contra! h
        exact H.2.2 (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h.1⟩,h.2⟩)
      obtain ⟨v,hv,he2⟩ := Finset.mem_image.mp hA
      rcases h2 with h2A|h2C
      · obtain ⟨U,V,W,hreal⟩ := data.special
        have hprev : ocoord k hk rev (k-1)≠last := by
          intro he
          have HH := ocoord_inj k hk rev (by omega : 1≤k-1) (by omega : k-1≤k)
            (by omega : 1≤k) (le_refl k) he
          omega
        have hzproj := hproj (t second) h2A first hne
        have hyproj := hproj (t first) hA (ocoord k hk rev (k-1)) hprev
        obtain ⟨c,hc1,hc2⟩ := exists_color_of_large_projections hw hzproj hyproj
        obtain ⟨u',hu',he3⟩ := Finset.mem_image.mp hc1
        obtain ⟨v',hv',he4⟩ := Finset.mem_image.mp hc2
        exact close_special_three hnot hreal ht (hK (Finset.mem_filter.mp hu').1)
          (hK (Finset.mem_filter.mp hv').1) (Finset.mem_filter.mp hu').2
          (Finset.mem_filter.mp hv').2.symm (he4.trans he3.symm)
      · obtain ⟨z,hz,he3⟩ := Finset.mem_image.mp h2C
        obtain ⟨U,V,hUV,hreal⟩ := data.exteriorMatch
        rcases hUV with hU|hV
        · exact close_prefix hK hnot hreal (join U hU) ht hv hz he2.symm he3
        · exact close_suffix hK hnot hreal (join V hV) ht hu hz he1 he3.symm
    · obtain ⟨v,hv,he2⟩ := Finset.mem_image.mp hX
      obtain ⟨U,V,hV,hreal⟩ := data.exteriorX
      exact close_suffix hK hnot hreal (join V hV) ht hu hv he1 he2.symm
  have hDA : Disjoint D A := by
    apply Finset.disjoint_left.mpr
    intro c hc ha
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ ha)
  have hEA : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro c hc ha
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hc).1).2 ha
  have hKgood : ∀ t∈K, t first∉D ∧ t second∉E ∧ t last∈A := by
    intro t ht
    refine ⟨?_,?_,projection_mem ht last⟩
    · intro he
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (projection_mem ht first))
    · intro he
      exact (Finset.mem_sdiff.mp he).2 (projection_mem ht second)
  exact (not_le_of_gt hp) (cc_deficit_delta_upper hw hkbig T K first second last
    hne hsne A D E hDA hEA hKgood hloss hGood hBad htau.1 htau.2)

omit [Fintype C] [DecidableEq C] in
theorem gc_admits_mono {n k : ℕ} (hk : 3≤k) (hn : k+2≤n)
    {T S : Finset (Tuple k C)} (h : T⊆S) : Admits n k hk hn T → Admits n k hk hn S := by
  rintro ⟨P,hP,φ,t,ht,hφ⟩
  exact ⟨P,hP,φ,t,fun i=>h (ht i),hφ⟩

theorem cc_palette_upper_fromData {n k : ℕ} (hk : 3≤k) (hn : k+2≤n) (hkbig : 1321≤k)
    (data : CoprimeTapeData n k (ccH k)) [Nonempty C] (T : Finset (Tuple k C))
    (hnot : ¬Admits n k hk hn T) (w : C→ℝ) (hw : weightOK w) : mass w T ≤ tcDelta k := by
  classical
  obtain ⟨w₀,hw₀,hmax⟩ := exists_maximizer T
  let T₀ := positiveTuples w₀ T
  have hnot₀ : ¬Admits n k hk hn T₀ := fun h =>
    hnot (gc_admits_mono hk hn (positiveTuples_subset w₀ T) h)
  have hmax₀ := positiveTuples_max hw₀ hmax
  let K := kernel w₀ T₀ (ccConditions hk data)
  let first := ocoord k hk false 1
  let last := ocoord k hk false k
  have hbound : mass w₀ T₀ ≤ tcDelta k := by
    by_cases h : colorMass w₀ (projection K last)≤colorMass w₀ (projection K first)
    · exact cc_upper_oriented hk hn hkbig data false T₀ hnot₀ w₀ hw₀ hmax₀
        (fun t ht i=>positiveTuples_positive ht i) h
    · apply cc_upper_oriented hk hn hkbig data true T₀ hnot₀ w₀ hw₀ hmax₀
        (fun t ht i=>positiveTuples_positive ht i)
      have h1 : ocoord k hk true 1=last := by
        change coord k hk (k+1-1)=coord k hk k
        congr 1
      have h2 : ocoord k hk true k=first := by
        change coord k hk (k+1-k)=coord k hk 1
        congr 1; omega
      rw [h1,h2]
      exact le_of_not_ge h
  have hmEq : mass w₀ T₀=mass w₀ T := mass_positiveTuples hw₀ T
  apply (hmax w hw).trans
  rw [←hmEq]
  exact hbound

end LSZTightCycles.GeneralCycle
