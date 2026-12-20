module

public import problems.edge_ordered_diamond_family.lean.linear_upper

@[expose] public section

namespace OrderedDiamondFamily
open scoped Sym2
open EdgeOrderedDiamond (Graph Valid Extends insertEdge edgeFinset)
open Finset

abbrev EveryHub := Bool × Bool
abbrev EveryVertex (m : ℕ) := EveryHub ⊕ Fin m
abbrev ehub {m : ℕ} (a : EveryHub) : EveryVertex m := Sum.inl a
abbrev eleaf {m : ℕ} (i : Fin m) : EveryVertex m := Sum.inr i

abbrev group {m : ℕ} (i : Fin m) : ℕ := i.val / 2
abbrev slot {m : ℕ} (i : Fin m) : ℕ := i.val % 2

private def hubWeight {m : ℕ} (p : FigurePattern) (a : EveryHub) (i : Fin m) : ℕ :=
  match a.1, a.2, p with
  | false, false, _ => 20 * group i + 4 * slot i
  | false, true, _ => 20 * group i + 4 * (1 - slot i) + 1
  | true, false, _ => 100 * (m + 4) + 20 * group i + slot i
  | true, true, .d4 => 140 * (m + 4) + 20 * group i + (1 - slot i)
  | true, true, .d5 => 140 * (m + 4) - 20 * group i + slot i
  | true, true, _ => 100 * (m + 4) + 20 * group i + 8 + slot i

private def matchWeight (p : FigurePattern) (m g : ℕ) : ℕ :=
  match p with
  | .d4 => 20 * g + 10
  | .d5 => 20 * g + 2
  | _ => 20 * (m + 4) + g

private abbrev cut (m : ℕ) : ℕ := 100 * (m + 4)

local macro "index_omega" : tactic => `(tactic| first | omega | (simp only [group, slot, cut] at *; omega))

private abbrev EveryEdge (m : ℕ) := (EveryHub × Fin m) ⊕ Fin (m/2)

private def twin0 {m : ℕ} (i : Fin (m/2)) : Fin m := ⟨2*i.val, by have := i.isLt; index_omega⟩
private def twin1 {m : ℕ} (i : Fin (m/2)) : Fin m := ⟨2*i.val+1, by have := i.isLt; index_omega⟩

private def everyEdgeMap (m : ℕ) : EveryEdge m → Sym2 (EveryVertex m)
  | .inl (a,i) => s(ehub a,eleaf i)
  | .inr i => s(eleaf (twin0 i),eleaf (twin1 i))

private def edgeWeight (p : FigurePattern) (m : ℕ) : EveryEdge m → ℕ
  | .inl (a,i) => hubWeight p a i
  | .inr i => matchWeight p m i.val

private theorem twin_mem {m : ℕ} {i j : Fin m} (h : group i = group j) (hne : i ≠ j) :
    ∃ k : Fin (m/2), (i = twin0 k ∧ j = twin1 k) ∨ (i = twin1 k ∧ j = twin0 k) := by
  have hi := i.isLt
  have hj := j.isLt
  have hv : i.val ≠ j.val := fun he => hne (Fin.ext he)
  have hdiv : i.val / 2 = j.val / 2 := h
  have hk : i.val / 2 < m / 2 := by omega
  refine ⟨⟨i.val / 2,hk⟩,?_⟩
  simp only [Fin.ext_iff, twin0, twin1]
  omega

private theorem everyEdgeMap_inj (m : ℕ) : Function.Injective (everyEdgeMap m) := by
  intro x y he
  cases x <;> cases y
  · rename_i p q
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    have hh := Sym2.eq_iff.1 he
    simpa [ehub,eleaf,everyEdgeMap] using hh
  · rename_i p i
    obtain ⟨a,j⟩ := p
    have hh := Sym2.eq_iff.1 he
    simp [ehub,eleaf] at hh
  · rename_i p i
    obtain ⟨a,j⟩ := i
    have hh := Sym2.eq_iff.1 he
    simp [ehub,eleaf] at hh
  · rename_i i j
    have hh := Sym2.eq_iff.1 he
    simp only [Sum.inr.injEq, Fin.ext_iff, twin0, twin1, eleaf] at hh
    exact congrArg Sum.inr (Fin.ext (by index_omega))

private theorem edgeWeight_inj (p : FigurePattern) (m : ℕ) :
    Function.Injective (edgeWeight p m) := by
  intro e f he
  cases e <;> cases f
  · rename_i p1 p2
    obtain ⟨⟨a,b⟩,i⟩ := p1
    obtain ⟨⟨c,d⟩,j⟩ := p2
    have hi := i.isLt
    have hj := j.isLt
    have h : (a = c ∧ b = d) ∧ i.val = j.val := by
      cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
        simp only [edgeWeight,hubWeight] at he <;>
        first | (refine ⟨⟨rfl,rfl⟩,?_⟩; index_omega) | index_omega
    exact congrArg Sum.inl (Prod.ext (Prod.ext h.1.1 h.1.2) (Fin.ext h.2))
  · rename_i p1 j
    obtain ⟨⟨a,b⟩,i⟩ := p1
    have hi := i.isLt
    have hj := j.isLt
    cases p <;> cases a <;> cases b <;> simp only [edgeWeight,hubWeight,matchWeight] at he <;> index_omega
  · rename_i i p2
    obtain ⟨⟨a,b⟩,j⟩ := p2
    have hi := i.isLt
    have hj := j.isLt
    cases p <;> cases a <;> cases b <;> simp only [edgeWeight,hubWeight,matchWeight] at he <;> index_omega
  · rename_i i j
    apply congrArg Sum.inr
    apply Fin.ext
    cases p <;> simp only [edgeWeight,matchWeight] at he <;> index_omega

private noncomputable def everyBase (p : FigurePattern) (m : ℕ) : Graph (EveryVertex m) := by
  classical
  exact fun e =>
    if h : ∃ f, everyEdgeMap m f = e then some (edgeWeight p m (Classical.choose h) : ℚ)
    else none

private theorem everyBase_enc {p : FigurePattern} {m : ℕ} (f : EveryEdge m) :
    everyBase p m (everyEdgeMap m f) = some (edgeWeight p m f : ℚ) := by
  classical
  have h : ∃ g, everyEdgeMap m g = everyEdgeMap m f := ⟨f,rfl⟩
  have hh : Classical.choose h = f := everyEdgeMap_inj m (Classical.choose_spec h)
  simp [everyBase,h,hh]

private theorem everyBase_abs {p : FigurePattern} {m : ℕ} {e : Sym2 (EveryVertex m)}
    (h : ¬∃ f, everyEdgeMap m f = e) : everyBase p m e = none := by
  classical
  simp [everyBase,h]

private theorem everyBase_present {p : FigurePattern} {m : ℕ} {e : Sym2 (EveryVertex m)}
    (h : everyBase p m e ≠ none) : ∃ f, everyEdgeMap m f = e := by
  classical
  by_contra ht
  exact h (everyBase_abs ht)

@[simp] private theorem everyBase_hl {p : FigurePattern} {m : ℕ} (a : EveryHub) (i : Fin m) :
    everyBase p m s(ehub a, eleaf i) = some (hubWeight p a i : ℚ) :=
  everyBase_enc (.inl (a,i))

@[simp] private theorem everyBase_lh {p : FigurePattern} {m : ℕ} (i : Fin m) (a : EveryHub) :
    everyBase p m s(eleaf i, ehub a) = some (hubWeight p a i : ℚ) := by
  rw [Sym2.eq_swap,everyBase_hl]

@[simp] private theorem everyBase_hh {p : FigurePattern} {m : ℕ} (a b : EveryHub) :
    everyBase p m s(ehub a, ehub b) = none := by
  apply everyBase_abs
  rintro ⟨f,h⟩
  cases f <;> simp [everyEdgeMap] at h

private theorem everyBase_pair {p : FigurePattern} {m : ℕ} {i j : Fin m}
    (h : everyBase p m s(eleaf i,eleaf j) ≠ none) : group i = group j ∧ i ≠ j := by
  obtain ⟨f,hf⟩ := everyBase_present h
  cases f with
  | inl a => obtain ⟨_,_⟩ := a; simp [everyEdgeMap] at hf
  | inr k =>
    have hh := Sym2.eq_iff.1 hf
    simp only [Sum.inr.injEq, Fin.ext_iff, twin0, twin1] at hh
    refine ⟨by index_omega,?_⟩
    intro he
    have := congrArg Fin.val he
    index_omega

private theorem everyBase_match {p : FigurePattern} {m : ℕ} {i j : Fin m}
    (h : group i = group j) (hne : i ≠ j) :
    everyBase p m s(eleaf i,eleaf j) = some (matchWeight p m (group i) : ℚ) := by
  obtain ⟨k,hk⟩ := twin_mem h hne
  have h0 : group (twin0 k) = k.val := by simp [group,twin0]
  have h1 : group (twin1 k) = k.val := by change (2*k.val+1)/2=k.val; index_omega
  rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [h0]
    exact everyBase_enc (.inr k)
  · rw [h1,Sym2.eq_swap]
    exact everyBase_enc (.inr k)

private theorem everyBase_valid (p : FigurePattern) (m : ℕ) : Valid (everyBase p m) := by
  constructor
  · intro x
    cases x with
    | inl a => exact everyBase_hh a a
    | inr i =>
      by_contra hn
      exact (everyBase_pair hn).2 rfl
  · intro e f z he hf
    obtain ⟨u,hu⟩ := everyBase_present (p:=p) (e:=e) (by simp [he])
    obtain ⟨v,hv⟩ := everyBase_present (p:=p) (e:=f) (by simp [hf])
    rw [← hu,everyBase_enc] at he
    rw [← hv,everyBase_enc] at hf
    have hcast : (edgeWeight p m u : ℚ) = (edgeWeight p m v : ℚ) :=
      (Option.some.inj he).trans (Option.some.inj hf).symm
    have heq : u = v := edgeWeight_inj p m (by exact_mod_cast hcast)
    rw [← hu, ← hv, heq]

private theorem noThreeTwins {m : ℕ} {i j k : Fin m}
    (hij : group i = group j) (hik : group i = group k)
    (hne1 : i ≠ j) (hne2 : i ≠ k) (hne3 : j ≠ k) : False := by
  have h1 : i.val ≠ j.val := fun h => hne1 (Fin.ext h)
  have h2 : i.val ≠ k.val := fun h => hne2 (Fin.ext h)
  have h3 : j.val ≠ k.val := fun h => hne3 (Fin.ext h)
  index_omega

private theorem low_not_match_min {p : FigurePattern} {m : ℕ} {i j : Fin m}
    (h : group i = group j) (hn : i ≠ j) (a : Bool) :
    ¬ (matchWeight p m (group i) < hubWeight p (false,a) i ∧
       matchWeight p m (group i) < hubWeight p (false,a) j) := by
  have hv : i.val ≠ j.val := fun he => hn (Fin.ext he)
  have hi := i.isLt
  have hj := j.isLt
  cases p <;> cases a <;> simp only [hubWeight,matchWeight] <;> index_omega

private theorem high_not_matched {p : FigurePattern} (hp : p.nonreversed) {m : ℕ}
    {i j : Fin m} (h : group i = group j) (hn : i ≠ j) (a : Bool) :
    ¬ Wings p (hubWeight p (true,a) i) (hubWeight p (true,!a) i)
      (hubWeight p (true,!a) j) (hubWeight p (true,a) j) := by
  have hv : i.val ≠ j.val := fun he => hn (Fin.ext he)
  have hi := i.isLt
  have hj := j.isLt
  cases a <;> rcases hp with rfl | rfl | rfl <;>
    simp only [Wings, hubWeight, Bool.not_false, Bool.not_true, not_and] <;>
    intro h1 h2 h3 <;> norm_cast at h1 h2 h3 <;> index_omega

private theorem everyBase_free {p : FigurePattern} (hp : p.nonreversed) (m : ℕ) :
    Free p (everyBase p m) := by
  refine ⟨fun C => ?_⟩
  have hmin := C.smallest
  have hmaw := C.center_lt_aw
  have hmbv := C.center_lt_bv
  have hmbw := C.center_lt_bw
  obtain ⟨a,b,v,w,hab,hav,haw,hbv,hbw,hvw,r,s,t,u,q,eab,eav,eaw,ebw,ebv,hlt,hwings⟩ := C
  simp only at hmin hmaw hmbv hmbw
  have noHL (a : EveryHub) (b : Fin m) (v w : EveryVertex m)
      (hne1 : eleaf b ≠ v) (hne2 : eleaf b ≠ w) (hne3 : v ≠ w)
      (e1 : everyBase p m s(ehub a,v) ≠ none) (e2 : everyBase p m s(ehub a,w) ≠ none)
      (e3 : everyBase p m s(eleaf b,v) ≠ none) (e4 : everyBase p m s(eleaf b,w) ≠ none) :
      False := by
    cases v with
    | inl c => exact e1 (everyBase_hh a c)
    | inr j =>
      cases w with
      | inl c => exact e2 (everyBase_hh a c)
      | inr k =>
        exact noThreeTwins (everyBase_pair e3).1 (everyBase_pair e4).1
          (fun h => hne1 (congrArg eleaf h)) (fun h => hne2 (congrArg eleaf h))
          (fun h => hne3 (congrArg eleaf h))
  cases a with
  | inl a =>
    cases b with
    | inl b => simp at eab
    | inr b =>
      exact noHL a b v w hbv hbw hvw (by simp [eav]) (by simp [eaw])
        (by simp [ebv]) (by simp [ebw])
  | inr i =>
    cases b with
    | inl b =>
      exact noHL b i v w hav haw hvw (by simp [ebv]) (by simp [ebw])
        (by simp [eav]) (by simp [eaw])
    | inr j =>
      obtain ⟨hg,hne⟩ := everyBase_pair (p:=p) (i:=i) (j:=j) (by simp [eab])
      cases v with
      | inr k =>
        have hg1 := (everyBase_pair (p:=p) (i:=i) (j:=k) (by simp [eav])).1
        exact noThreeTwins hg hg1 hne (fun h => hav (congrArg eleaf h)) (fun h => hbv (congrArg eleaf h))
      | inl v =>
        cases w with
        | inr k =>
          have hg1 := (everyBase_pair (p:=p) (i:=i) (j:=k) (by simp [eaw])).1
          exact noThreeTwins hg hg1 hne (fun h => haw (congrArg eleaf h)) (fun h => hbw (congrArg eleaf h))
        | inl w =>
          rw [everyBase_match hg hne] at eab
          simp only [everyBase_lh,Option.some.injEq] at eav eaw ebv ebw
          have hr := Option.some.inj eab
          rw [← hr, ← eav] at hmin
          rw [← hr, ← eaw] at hmaw
          rw [← hr, ← ebv] at hmbv
          rw [← hr, ← ebw] at hmbw
          rw [← eav,← eaw,← ebw,← ebv] at hwings
          obtain ⟨a,b⟩ := v; obtain ⟨c,d⟩ := w
          cases a
          · exact low_not_match_min hg hne b ⟨by exact_mod_cast hmin, by exact_mod_cast hmbv⟩
          cases c
          · exact low_not_match_min hg hne d ⟨by exact_mod_cast hmaw, by exact_mod_cast hmbw⟩
          have hbd : b ≠ d := by
            intro he
            exact hvw (by simp [he])
          have hd : d = !b := by cases b <;> cases d <;> simp_all
          subst d
          exact high_not_matched hp hg hne b hwings


private theorem high_ge_cut {p : FigurePattern} {m : ℕ} (a : Bool) (i : Fin m) :
    cut m ≤ hubWeight p (true,a) i := by
  have hi := i.isLt
  cases p <;> cases a <;> simp only [hubWeight] <;> index_omega

private theorem low_lt_cut {p : FigurePattern} {m : ℕ} (a : Bool) (i : Fin m) :
    hubWeight p (false,a) i < cut m := by
  have hi := i.isLt
  cases a <;> simp only [hubWeight] <;> index_omega

private theorem match_lt_cut {p : FigurePattern} {m : ℕ} (i : Fin m) :
    matchWeight p m (group i) < cut m := by
  have hi := i.isLt
  cases p <;> simp only [matchWeight] <;> index_omega

private theorem high_wings {p : FigurePattern} (hp : p.nonreversed) {m : ℕ} {i j : Fin m}
    (h : group i < group j) :
    Wings p (hubWeight p (true,false) i) (hubWeight p (true,true) i)
      (hubWeight p (true,true) j) (hubWeight p (true,false) j) := by
  have hi := i.isLt
  have hj := j.isLt
  rcases hp with rfl | rfl | rfl <;> simp only [Wings] <;>
    refine ⟨?_,?_,?_⟩ <;> exact Nat.cast_lt.mpr (by simp only [hubWeight]; index_omega)

private theorem cross_absent {p : FigurePattern} {m : ℕ} {i j : Fin m}
    (h : group i < group j) : everyBase p m s(eleaf i,eleaf j) = none := by
  by_contra ht
  exact h.ne ((everyBase_pair ht).1)

private theorem witness_high {p : FigurePattern} (hp : p.nonreversed) {m : ℕ} {i j : Fin m}
    (h : group i < group j) {z : ℚ} (hz : z < cut m) :
    Nonempty (Copy p (insertEdge (everyBase p m) s(eleaf i,eleaf j) z)) := by
  have hn : i ≠ j := fun he => h.ne (congrArg (fun x : Fin m => group x) he)
  have keep := EdgeOrderedDiamond.extends_insert (cross_absent (p:=p) h) z
  exact ⟨{ a := eleaf i, b := eleaf j, v := ehub (true,false), w := ehub (true,true)
           ab := fun he => hn (Sum.inr.inj he)
           av := by simp
           aw := by simp
           bv := by simp
           bw := by simp
           vw := by simp
           labAB := z, labAV := hubWeight p (true,false) i,
           labAW := hubWeight p (true,true) i, labBW := hubWeight p (true,true) j,
           labBV := hubWeight p (true,false) j
           hAB := by simp [insertEdge]
           hAV := keep (everyBase_lh i _)
           hAW := keep (everyBase_lh i _)
           hBW := keep (everyBase_lh j _)
           hBV := keep (everyBase_lh j _)
           smallest := lt_of_lt_of_le hz (by exact_mod_cast high_ge_cut (p:=p) false i)
           wingOrder := high_wings hp h }⟩

private theorem earlier_mate {m : ℕ} {i j : Fin m} (h : group i < group j) :
    ∃ k : Fin m, group i = group k ∧ slot i ≠ slot k ∧ i ≠ k ∧ k ≠ j := by
  have hi := i.isLt
  have hj := j.isLt
  let k : Fin m := ⟨2 * group i + (1 - slot i), by index_omega⟩
  have hkg : group i = group k := by change _ = (2 * group i + (1 - slot i)) / 2; index_omega
  have hks : slot i ≠ slot k := by change _ ≠ (2 * group i + (1 - slot i)) % 2; index_omega
  refine ⟨k,hkg,hks,?_,?_⟩
  · intro he
    exact hks (congrArg (fun x : Fin m => slot x) he)
  · intro he
    exact h.ne (hkg.trans (congrArg (fun x : Fin m => group x) he))

private abbrev lowRow {m : ℕ} (i : Fin m) : EveryHub := (false, decide (slot i = 1))

private theorem low_ascending {p : FigurePattern} {m : ℕ} {i j k : Fin m}
    (h : group i < group j) (hq : group i = group k) (hs : slot i ≠ slot k) :
    hubWeight p (lowRow i) i < hubWeight p (lowRow i) k ∧
    hubWeight p (lowRow i) k < hubWeight p (lowRow i) j := by
  by_cases he : slot i = 1 <;> simp [he,hubWeight] <;> index_omega

private theorem low_special {p : FigurePattern} {m : ℕ} {i j k : Fin m}
    (h : group i < group j) (hq : group i = group k) (hs : slot i ≠ slot k) :
    match p with
    | .d3 => hubWeight p (lowRow i) j < matchWeight p m (group i)
    | .d4 => hubWeight p (lowRow i) k < matchWeight p m (group i) ∧
             matchWeight p m (group i) < hubWeight p (lowRow i) j
    | .d5 => hubWeight p (lowRow i) i < matchWeight p m (group i) ∧
             matchWeight p m (group i) < hubWeight p (lowRow i) k
    | _ => True := by
  have hj := j.isLt
  by_cases he : slot i = 1 <;> cases p <;>
    simp [he,hubWeight,matchWeight] <;> index_omega

private theorem witness_low {p : FigurePattern} (hp : p.nonreversed) {m : ℕ} {i j : Fin m}
    (h : group i < group j) {z : ℚ} (hz : (cut m : ℚ) ≤ z) :
    Nonempty (Copy p (insertEdge (everyBase p m) s(eleaf i,eleaf j) z)) := by
  obtain ⟨k,hkg,hks,hik,hkj⟩ := earlier_mate h
  have hinj : i ≠ j := fun he => h.ne (congrArg (fun x : Fin m => group x) he)
  have keep := EdgeOrderedDiamond.extends_insert (cross_absent (p:=p) h) z
  obtain ⟨h1,h2⟩ := low_ascending (p:=p) h hkg hks
  have h3 := low_special (p:=p) h hkg hks
  have hmz : (matchWeight p m (group i) : ℚ) < z :=
    lt_of_lt_of_le (by exact_mod_cast match_lt_cut (p:=p) i) hz
  have hyz : (hubWeight p (lowRow i) j : ℚ) < z :=
    lt_of_lt_of_le (by exact_mod_cast low_lt_cut (p:=p) (lowRow i).2 j) hz
  rcases hp with rp | rp | rp
  · subst p
    have hh3 : hubWeight FigurePattern.d3 (lowRow i) j < matchWeight FigurePattern.d3 m (group i) := h3
    exact ⟨{ a := ehub (lowRow i), b := eleaf i, v := eleaf k, w := eleaf j
             ab := by simp
             av := by simp
             aw := by simp
             bv := fun he => hik (Sum.inr.inj he)
             bw := fun he => hinj (Sum.inr.inj he)
             vw := fun he => hkj (Sum.inr.inj he)
             labAB := hubWeight .d3 (lowRow i) i, labAV := hubWeight .d3 (lowRow i) k
             labAW := hubWeight .d3 (lowRow i) j, labBW := z
             labBV := matchWeight .d3 m (group i)
             hAB := keep (everyBase_hl _ i)
             hAV := keep (everyBase_hl _ k)
             hAW := keep (everyBase_hl _ j)
             hBW := by simp [insertEdge]
             hBV := keep (everyBase_match hkg hik)
             smallest := by exact_mod_cast h1
             wingOrder := ⟨by exact_mod_cast h2, by exact_mod_cast hh3, hmz⟩ }⟩
  · subst p
    have hh3 : hubWeight FigurePattern.d4 (lowRow i) k < matchWeight FigurePattern.d4 m (group i) ∧
        matchWeight FigurePattern.d4 m (group i) < hubWeight FigurePattern.d4 (lowRow i) j := h3
    exact ⟨{ a := ehub (lowRow i), b := eleaf i, v := eleaf k, w := eleaf j
             ab := by simp
             av := by simp
             aw := by simp
             bv := fun he => hik (Sum.inr.inj he)
             bw := fun he => hinj (Sum.inr.inj he)
             vw := fun he => hkj (Sum.inr.inj he)
             labAB := hubWeight .d4 (lowRow i) i, labAV := hubWeight .d4 (lowRow i) k
             labAW := hubWeight .d4 (lowRow i) j, labBW := z
             labBV := matchWeight .d4 m (group i)
             hAB := keep (everyBase_hl _ i)
             hAV := keep (everyBase_hl _ k)
             hAW := keep (everyBase_hl _ j)
             hBW := by simp [insertEdge]
             hBV := keep (everyBase_match hkg hik)
             smallest := by exact_mod_cast h1
             wingOrder := ⟨by exact_mod_cast hh3.1, by exact_mod_cast hh3.2, hyz⟩ }⟩
  · subst p
    have hh3 : hubWeight FigurePattern.d5 (lowRow i) i < matchWeight FigurePattern.d5 m (group i) ∧
        matchWeight FigurePattern.d5 m (group i) < hubWeight FigurePattern.d5 (lowRow i) k := h3
    exact ⟨{ a := eleaf i, b := ehub (lowRow i), v := eleaf k, w := eleaf j
             ab := by simp
             av := fun he => hik (Sum.inr.inj he)
             aw := fun he => hinj (Sum.inr.inj he)
             bv := by simp
             bw := by simp
             vw := fun he => hkj (Sum.inr.inj he)
             labAB := hubWeight .d5 (lowRow i) i, labAV := matchWeight .d5 m (group i)
             labAW := z, labBW := hubWeight .d5 (lowRow i) j
             labBV := hubWeight .d5 (lowRow i) k
             hAB := keep (everyBase_lh i _)
             hAV := keep (everyBase_match hkg hik)
             hAW := by simp [insertEdge]
             hBW := keep (everyBase_hl _ j)
             hBV := keep (everyBase_hl _ k)
             smallest := by exact_mod_cast hh3.1
             wingOrder := ⟨by exact_mod_cast hh3.2, by exact_mod_cast h2, hyz⟩ }⟩

private theorem witness_pair {p : FigurePattern} (hp : p.nonreversed) {m : ℕ} {i j : Fin m}
    (h : group i ≠ group j) (z : ℚ) :
    Nonempty (Copy p (insertEdge (everyBase p m) s(eleaf i,eleaf j) z)) := by
  suffices hh : ∀ i j : Fin m, group i < group j →
      Nonempty (Copy p (insertEdge (everyBase p m) s(eleaf i,eleaf j) z)) by
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hh i j h'
    · rw [Sym2.eq_swap]; exact hh j i h'
  intro i j h
  by_cases hz : (cut m : ℚ) ≤ z
  · exact witness_low hp h hz
  · exact witness_high hp h (lt_of_not_ge hz)

private theorem bounded_extension {p : FigurePattern} {m : ℕ} (G : Graph (EveryVertex m))
    (h : ∀ x y : Fin m, G s(eleaf x,eleaf y) = everyBase p m s(eleaf x,eleaf y)) :
    (edgeFinset G).card ≤ 4 * (m + 4) + m/2 := by
  let E := (EveryHub × EveryVertex m) ⊕ Fin (m/2)
  let f : E → Sym2 (EveryVertex m) :=
    Sum.elim (fun x => s(ehub x.1,x.2)) (fun i => everyEdgeMap m (.inr i))
  have hs : edgeFinset G ⊆ univ.image f := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      cases a with
      | inl a => exact mem_image.2 ⟨.inl (a,b),mem_univ _,rfl⟩
      | inr i =>
        cases b with
        | inl b => exact mem_image.2 ⟨.inl (b,eleaf i),mem_univ _,Sym2.eq_swap⟩
        | inr j =>
          have he' : G s(eleaf i,eleaf j) ≠ none := EdgeOrderedDiamond.mem_edgeFinset.1 he
          rw [h] at he'
          obtain ⟨k,hk⟩ := everyBase_present he'
          cases k with
          | inl a => obtain ⟨_,_⟩ := a; simp [everyEdgeMap] at hk
          | inr k => exact mem_image.2 ⟨.inr k,mem_univ _,hk⟩
  calc
    (edgeFinset G).card ≤ (univ.image f).card := card_le_card hs
    _ ≤ (univ : Finset E).card := card_image_le
    _ = _ := by simp [E,EveryHub,EveryVertex,Nat.add_comm]

/-- Every-position upper bound for D3–D5. Unlike the min-position result, no
exact constant is claimed. Four hubs suffice, followed by maximal completion. -/
theorem linear_every_upper {p : FigurePattern} (hp : p.nonreversed) (m : ℕ) :
    ∃ G : Graph (EveryVertex m), Free p G ∧ EverySemi p G ∧
      (edgeFinset G).card ≤ 4 * (m+4) + m/2 := by
  classical
  let Good (G : Graph (EveryVertex m)) :=
    Valid G ∧ Free p G ∧ Extends (everyBase p m) G ∧
      ∀ x y : Fin m, G s(eleaf x,eleaf y) = everyBase p m s(eleaf x,eleaf y)
  let S := (range (4*(m+4)+m/2+1)).filter fun n =>
    ∃ G : Graph (EveryVertex m), Good G ∧ (edgeFinset G).card = n
  have hm (G : Graph (EveryVertex m)) (hg : Good G) : (edgeFinset G).card ∈ S :=
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (bounded_extension G hg.2.2.2)),⟨G,hg,rfl⟩⟩
  have h0 : Good (everyBase p m) :=
    ⟨everyBase_valid p m,everyBase_free hp m,(by intro e w h; exact h),fun _ _ => rfl⟩
  have hn : S.Nonempty := ⟨_,hm _ h0⟩
  obtain ⟨G,hg,hC⟩ := (mem_filter.1 (max'_mem S hn)).2
  obtain ⟨hv,hf,he,hi⟩ := hg
  refine ⟨G,hf,⟨hv,?_⟩,bounded_extension G hi⟩
  intro a b hab hmab z hz
  suffices hh : Nonempty (Copy p (insertEdge G s(a,b) z)) by
    obtain ⟨C⟩ := hh
    exact ⟨C, uses_of_free hf C⟩
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      let G' := insertEdge G s(ehub a,ehub b) z
      by_contra! hnc
      have hf' : Free p G' := hnc
      have hv' : Valid G' := EdgeOrderedDiamond.valid_insert hv hab hz
      have he' : Extends (everyBase p m) G' := by
        intro e w hew
        exact EdgeOrderedDiamond.extends_insert hmab z (he hew)
      have hi' (x y : Fin m) : G' s(eleaf x,eleaf y) = everyBase p m s(eleaf x,eleaf y) := by
        have hne : s(eleaf x,eleaf y) ≠ s(ehub a,ehub b) := by simp
        simp [G',insertEdge,hne,hi]
      have hgood : Good G' := ⟨hv',hf',he',hi'⟩
      have hmax := le_max' S _ (hm G' hgood)
      have hinc : (edgeFinset G').card = (edgeFinset G).card+1 :=
        EdgeOrderedDiamond.card_insert hmab z
      index_omega
    | inr y => have hh := he (everyBase_hl a y); rw [hmab] at hh; contradiction
  | inr x =>
    cases b with
    | inl b => have hh := he (everyBase_lh x b); rw [hmab] at hh; contradiction
    | inr y =>
      have hxy : x ≠ y := fun hxy => hab (congrArg eleaf hxy)
      have hgroup : group x ≠ group y := by
        intro heq
        have hh := he (everyBase_match heq hxy)
        rw [hmab] at hh
        contradiction
      obtain ⟨C⟩ := witness_pair hp hgroup z
      exact ⟨C.mono (EdgeOrderedDiamond.insert_mono he _ _)⟩

end OrderedDiamondFamily


