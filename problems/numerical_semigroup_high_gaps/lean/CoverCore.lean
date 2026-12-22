module


public import problems.numerical_semigroup_high_gaps.lean.FlipCore

@[expose] public section

namespace HighGap

def Component (S T : Nat → Prop) : Prop :=
  ∃ f, MaxMissing T f ∧ Sub S T

def Private {k : Nat} (G : List Nat) (T : Fin k → Nat → Prop) (i : Fin k) (g : Nat) : Prop :=
  g ∈ G ∧ ¬ T i g ∧ ∀ j, ¬ T j g → j=i

def Family (S : Nat → Prop) (G : List Nat) (k : Nat) (T : Fin k → Nat → Prop) : Prop :=
  (∀ i, Component S (T i)) ∧
  (∀ g, g∈G → ∃ i, ¬ T i g) ∧
  (∀ i, ∃ g, Private G T i g)

def Replace {k : Nat} (T : Fin k → Nat → Prop) (i : Fin k) (U : Nat → Prop)
    (j : Fin k) : Nat → Prop := if j=i then U else T j

noncomputable def Incidence {k : Nat} (G : List Nat) (T : Fin k → Nat → Prop) : Nat := by
  classical
  exact (((List.finRange k).flatMap (fun i => G.map (fun g => (i,g)))).filter
    (fun p => decide (¬ T p.1 p.2))).length

theorem incidence_strict {k : Nat} {G : List Nat} {T R : Fin k → Nat → Prop}
    (hsub : ∀ i g, g∈G → ¬ R i g → ¬ T i g)
    (hs : ∃ i g, g∈G ∧ ¬ T i g ∧ R i g) :
    Incidence G R < Incidence G T := by
  classical
  unfold Incidence
  apply filter_len_lt
  · intro p hp hR
    have hg : p.2∈G := by
      obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨g,hg,he⟩ := List.mem_map.mp hm
      have hh := congrArg Prod.snd he
      simpa [←hh] using hg
    exact decide_eq_true (hsub _ _ hg (of_decide_eq_true hR))
  · obtain ⟨i,g,hg,ht,hr⟩ := hs
    refine ⟨(i,g),?_,by simp [hr],by simp [ht]⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨g,hg,rfl⟩⟩

theorem replacement_mask {k : Nat} {G : List Nat} {T : Fin k → Nat → Prop}
    {i : Fin k} {U : Nat → Prop}
    (hsub : ∀ g, g∈G → ¬ U g → ¬ T i g) :
    ∀ j g, g∈G → ¬ Replace T i U j g → ¬ T j g := by
  intro j g hg h
  by_cases he : j=i
  · subst j
    exact hsub _ hg (by simpa [Replace] using h)
  · simpa [Replace,he] using h

theorem replace_cover {S : Nat → Prop} {k : Nat} {G : List Nat}
    {T : Fin k → Nat → Prop} {i : Fin k} {U : Nat → Prop}
    (hT : Family S G k T) (hU : Component S U)
    (hsub : ∀ g, g∈G → ¬ U g → ¬ T i g)
    (hkeep : ∃ p, Private G T i p ∧ ¬ U p)
    (hshared : ∀ g, g∈G → ¬ T i g → U g → ∃ j, j≠i ∧ ¬ T j g) :
    Family S G k (Replace T i U) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases he : j=i
    · subst j
      simpa [Replace] using hU
    · simpa [Replace,he] using hT.1 j
  · intro g hg
    obtain ⟨j,hj⟩ := hT.2.1 g hg
    by_cases he : j=i
    · subst j
      by_cases hUg : U g
      · obtain ⟨j,hji,hjt⟩ := hshared g hg hj hUg
        exact ⟨j,by simpa [Replace,hji] using hjt⟩
      · exact ⟨i,by simpa [Replace] using hUg⟩
    · exact ⟨j,by simpa [Replace,he] using hj⟩
  · intro j
    by_cases he : j=i
    · subst j
      obtain ⟨p,hp,hUp⟩ := hkeep
      exact ⟨p,hp.1,by simpa [Replace] using hUp,fun l hl => hp.2.2 _ (replacement_mask hsub _ _ hp.1 hl)⟩
    · obtain ⟨p,hp⟩ := hT.2.2 j
      exact ⟨p,hp.1,by simpa [Replace,he] using hp.2.1,fun l hl=>hp.2.2 _ (replacement_mask hsub _ _ hp.1 hl)⟩

theorem missing_two {S : Nat → Prop} {G : List Nat} {k : Nat}
    {T : Fin k → Nat → Prop} (hT : Family S G k T)
    (hn : G.Nodup) (hk : k<G.length) :
    ∃ i a b, a∈G ∧ b∈G ∧ a≠b ∧ ¬ T i a ∧ ¬ T i b := by
  classical
  let p : Fin k → Nat := fun i => Classical.choose (hT.2.2 i)
  have hp : ∀ i, Private G T i (p i) := fun i => Classical.choose_spec (hT.2.2 i)
  apply Classical.byContradiction
  intro h
  have hsub : G ⊆ List.ofFn p := by
    intro g hg
    obtain ⟨i,hi⟩ := hT.2.1 g hg
    have he : p i = g := by
      by_cases he : p i=g
      · exact he
      · exact False.elim (h ⟨i,p i,g,(hp i).1,hg,he,(hp i).2.1,hi⟩)
    exact List.mem_ofFn.mpr ⟨i,he⟩
  have hle := hn.length_le_of_subset hsub
  rw [List.length_ofFn] at hle
  omega

theorem extend_fin {k : Nat} {T : Fin k → Nat → Prop} {i : Fin k}
    {G : List Nat} {S U V : Nat → Prop} {z : Nat}
    (hT : Family S G k T) (hU : Component S U) (hV : Component S V)
    (hz : Private G T i z)
    (hkeep : ∃ p, Private G T i p ∧ p≠z)
    (herase : ∀ g, g∈G → ((¬ U g) ↔ (¬ T i g ∧ g≠z)))
    (hsingle : ∀ g, g∈G → ((¬ V g) ↔ g=z)) :
    ∃ R : Fin (k+1) → Nat → Prop, Family S G (k+1) R := by
  let R : Fin (k+1) → Nat → Prop := Fin.lastCases V (Replace T i U)
  have old : ∀ j, R j.castSucc=Replace T i U j := by intro j; simp [R]
  have new : R (Fin.last k)=V := by simp [R]
  have hsub := replacement_mask (i:=i) (T:=T) (U:=U) (G:=G) (fun g hg h=>((herase g hg).1 h).1)
  have hlast : ∀ j : Fin k, j.castSucc ≠ Fin.last k := by
    intro j he
    have hv := congrArg Fin.val he
    simp at hv
    omega
  refine ⟨R,?_,?_,?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun l=>?_) j
    · simpa [new] using hV
    · rw [old]
      by_cases he : l=i
      · subst l; simpa [Replace] using hU
      · simpa [Replace,he] using hT.1 l
  · intro g hg
    by_cases he : g=z
    · exact ⟨Fin.last k,by rw [new]; exact (hsingle g hg).2 he⟩
    · obtain ⟨j,hjt⟩ := hT.2.1 g hg
      refine ⟨j.castSucc,?_⟩
      rw [old]
      by_cases hej : j=i
      · subst j
        simpa [Replace] using (herase g hg).2 ⟨hjt,he⟩
      · simpa [Replace,hej] using hjt
  · intro j
    refine Fin.lastCases ?_ (fun l=>?_) j
    · refine ⟨z,hz.1,?_,?_⟩
      · rw [new]; exact (hsingle z hz.1).2 rfl
      · intro t ht
        revert ht
        refine Fin.lastCases ?_ (fun a=>?_) t
        · intro _; rfl
        · rw [old]
          intro ha
          have he := hz.2.2 _ (hsub _ _ hz.1 ha)
          subst a
          have hh : ¬ U z := by simpa [Replace] using ha
          exact False.elim (((herase z hz.1).1 hh).2 rfl)
    · have hpriv : ∃ p, Private G T l p ∧ p≠z := by
        by_cases he : l=i
        · subst l; exact hkeep
        · obtain ⟨p,hp⟩ := hT.2.2 l
          refine ⟨p,hp,?_⟩
          intro h
          subst p
          exact he (hz.2.2 _ hp.2.1)
      obtain ⟨p,hp,hpz⟩ := hpriv
      refine ⟨p,hp.1,?_,?_⟩
      · rw [old]
        by_cases he : l=i
        · subst l
          simpa [Replace] using (herase p hp.1).2 ⟨hp.2.1,hpz⟩
        · simpa [Replace,he] using hp.2.1
      · intro t ht
        revert ht
        refine Fin.lastCases ?_ (fun a=>?_) t
        · rw [new]
          intro ha
          exact False.elim (hpz ((hsingle p hp.1).1 ha))
        · rw [old]
          intro ha
          have he := hp.2.2 _ (hsub _ _ hp.1 ha)
          rw [he]

noncomputable def GapList (S : Nat → Prop) (F : Nat) : List Nat := by
  classical
  exact (List.range (F+1)).filter (fun g=> decide (Special S g))

theorem gaplist_mem {S : Nat → Prop} {F g : Nat} (hS : Frobenius S F) :
    g ∈ GapList S F ↔ Special S g := by
  classical
  unfold GapList
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    have gh : g≤F := by
      by_cases hg : F<g
      · exact False.elim (h.1 (hS.2.2.2 _ hg))
      · omega
    exact ⟨List.mem_range.mpr (by omega),decide_eq_true h⟩

theorem gaplist_nodup (S : Nat → Prop) (F : Nat) : (GapList S F).Nodup := by
  classical
  unfold GapList
  exact List.filter_sublist.nodup List.nodup_range

theorem increase {S : Nat → Prop} {F k : Nat}
    (hS : Frobenius S F)
    (high : ∀ g, Special S g → F<2*g)
    (hk : k<(GapList S F).length)
    (he : ∃ T : Fin k → Nat → Prop, Family S (GapList S F) k T) :
    ∃ T : Fin (k+1) → Nat → Prop, Family S (GapList S F) (k+1) T := by
  classical
  let G := GapList S F
  let P := fun n => ∃ T : Fin k → Nat → Prop, Family S G k T ∧ Incidence G T=n
  obtain ⟨T0,hT0⟩ := he
  obtain ⟨n,⟨T,hT,hn⟩,hmin⟩ := min_exists P ⟨Incidence G T0,T0,hT0,rfl⟩
  have hno : ∀ R : Fin k → Nat → Prop, Family S G k R → ¬ Incidence G R < Incidence G T := by
    intro R hR h
    exact hmin _ (by omega) ⟨R,hR,rfl⟩
  obtain ⟨i,a,b,ha,hb,hab,hai,hbi⟩ := missing_two hT (gaplist_nodup S F) hk
  obtain ⟨p,hp⟩ := hT.2.2 i
  have hkeep : ∃ q, Private G T i q ∧ q≠p := by
    apply Classical.byContradiction
    intro hnoq
    have hpS : Special S p := (gaplist_mem hS).1 hp.1
    obtain ⟨U,hUI,hUS,hUm⟩ := singleton_mask hS high hpS
    have hm : ∀ g, g∈G → ((¬ U g) ↔ g=p) := fun g hg => hUm g ((gaplist_mem hS).1 hg)
    have hsub : ∀ g, g∈G → ¬ U g → ¬ T i g := by
      intro g hg hUg
      have hh := (hm g hg).1 hUg
      subst g
      exact hp.2.1
    have hshared : ∀ g, g∈G → ¬ T i g → U g → ∃ j, j≠i ∧ ¬ T j g := by
      intro g hg hTg hUg
      apply Classical.byContradiction
      intro hnoother
      have hp' : Private G T i g := by
        refine ⟨hg,hTg,?_⟩
        intro j hj
        by_cases he : j=i
        · exact he
        · exact False.elim (hnoother ⟨j,he,hj⟩)
      have hne : g≠p := by
        intro he
        exact ((hm g hg).2 he) hUg
      exact hnoq ⟨g,hp',hne⟩
    have hR := replace_cover hT ⟨p,hUI,hUS⟩ hsub ⟨p,hp,(hm p hp.1).2 rfl⟩ hshared
    have hdel : ∃ g, g∈G ∧ ¬ T i g ∧ U g := by
      by_cases h : a=p
      · have hbne : b≠p := by omega
        exact ⟨b,hb,hbi,Classical.byContradiction (fun hh=> hbne ((hm b hb).1 hh))⟩
      · exact ⟨a,ha,hai,Classical.byContradiction (fun hh=>h ((hm a ha).1 hh))⟩
    obtain ⟨g,hg,hgt,hgu⟩ := hdel
    have hi : Replace T i U i g := by simpa [Replace] using hgu
    exact hno _ hR (incidence_strict (replacement_mask hsub) ⟨i,g,hg,hgt,hi⟩)
  obtain ⟨q,hq,hqp⟩ := hkeep
  obtain ⟨f,hI,hST⟩ := hT.1 i
  have hfF : f≤F := by
    by_cases h : F<f
    · exact False.elim (hI.1.2.2.1 (hST _ (hS.2.2.2 _ h)))
    · omega
  have hproper : ∃ g, Special S g ∧ ¬ T i g ∧ g<f := by
    have hple : p≤f := by
      by_cases h : f<p
      · exact False.elim (hp.2.1 (hI.1.2.2.2 _ h))
      · omega
    have hqle : q≤f := by
      by_cases h : f<q
      · exact False.elim (hq.2.1 (hI.1.2.2.2 _ h))
      · omega
    by_cases h : p<f
    · exact ⟨p,(gaplist_mem hS).1 hp.1,hp.2.1,h⟩
    · exact ⟨q,(gaplist_mem hS).1 hq.1,hq.2.1,by omega⟩
  obtain ⟨g,hg,hgt,hgf⟩ := hproper
  obtain ⟨U,z,hUI,hUS,hzS,hzt,herase⟩ := erase_one hS hfF hI hST high hg hgt hgf
  have hz : z∈G := (gaplist_mem hS).2 hzS
  have hm : ∀ w, w∈G → ((¬ U w) ↔ (¬ T i w ∧ w≠z)) := fun w hw => herase w ((gaplist_mem hS).1 hw)
  have hsub : ∀ w, w∈G → ¬ U w → ¬ T i w := fun w hw h => ((hm w hw).1 h).1
  have hkeepz : ∃ w, Private G T i w ∧ w≠z := by
    by_cases h : p=z
    · exact ⟨q,hq,by omega⟩
    · exact ⟨p,hp,h⟩
  have hzu : U z := Classical.byContradiction (fun h => ((hm z hz).1 h).2 rfl)
  have hprivz : Private G T i z := by
    refine ⟨hz,hzt,?_⟩
    intro j hj
    by_cases he : j=i
    · exact he
    · obtain ⟨w,hw,hwz⟩ := hkeepz
      have hshared : ∀ v, v∈G → ¬ T i v → U v → ∃ l, l≠i ∧ ¬ T l v := by
        intro v hv hvt hvu
        have hvz : v=z := by
          by_cases h : v=z
          · exact h
          · exact False.elim (((hm v hv).2 ⟨hvt,h⟩) hvu)
        subst v
        exact ⟨j,he,hj⟩
      have hR := replace_cover hT ⟨f,hUI,hUS⟩ hsub ⟨w,hw,(hm w hw.1).2 ⟨hw.2.1,hwz⟩⟩ hshared
      have hRz : Replace T i U i z := by simpa [Replace] using hzu
      exact False.elim (hno _ hR (incidence_strict (replacement_mask hsub) ⟨i,z,hz,hzt,hRz⟩))
  obtain ⟨V,hVI,hVS,hVm⟩ := singleton_mask hS high hzS
  exact extend_fin hT ⟨f,hUI,hUS⟩ ⟨z,hVI,hVS⟩ hprivz hkeepz hm (fun w hw=>hVm w ((gaplist_mem hS).1 hw))

theorem interval {S : Nat → Prop} {F k l : Nat}
    (hS : Frobenius S F) (high : ∀ g, Special S g → F<2*g)
    (hl : k≤l) (hb : l≤(GapList S F).length)
    (he : ∃ T : Fin k → Nat → Prop, Family S (GapList S F) k T) :
    ∃ T : Fin l → Nat → Prop, Family S (GapList S F) l T := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
    by_cases h : l=k
    · subst l; exact he
    · have hp : l-1<l := by omega
      have hh := ih (l-1) hp (by omega) (by omega)
      have hi := increase hS high (k:=l-1) (by omega) hh
      have heq : l-1+1=l := by omega
      exact heq ▸ hi

end HighGap
