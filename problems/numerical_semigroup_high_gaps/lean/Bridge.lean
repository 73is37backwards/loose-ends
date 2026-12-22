module


public import problems.numerical_semigroup_high_gaps.lean.CoverCore

@[expose] public section

namespace HighGap

def Numerical (S : Nat → Prop) : Prop :=
  AddMon S ∧ ∃ N, ∀ n, N<n → S n

def Irred (S : Nat → Prop) : Prop :=
  Numerical S ∧ ∀ U V : Nat → Prop, Numerical U → Numerical V →
    Sub S U → Sub S V → (∀ n, S n ↔ U n ∧ V n) → Sub U S ∨ Sub V S

theorem frob_num {T : Nat → Prop} {f : Nat} (h : Frobenius T f) :
    Numerical T := ⟨h.1,f,h.2.2.2⟩

theorem max_irred {T : Nat → Prop} {f : Nat} (h : MaxMissing T f) :
    Irred T := by
  refine ⟨frob_num h.1,?_⟩
  intro U V hU hV hTU hTV hEq
  by_cases hu : U f
  · have hv : ¬ V f := fun hv => h.1.2.2.1 ((hEq _).2 ⟨hu,hv⟩)
    exact Or.inr (h.2 V ⟨hV.1,h.1.2.1,hv,fun n hn=>hTV n (h.1.2.2.2 _ hn)⟩ hTV)
  · exact Or.inl (h.2 U ⟨hU.1,h.1.2.1,hu,fun n hn=>hTU n (h.1.2.2.2 _ hn)⟩ hTU)

theorem irred_max {T : Nat → Prop} {f : Nat}
    (h : Irred T) (hF : Frobenius T f) : MaxMissing T f := by
  refine ⟨hF,?_⟩
  intro U hU hTU
  let V : Nat → Prop := fun n => T n ∨ n=f
  have hV : Numerical V := by
    refine ⟨⟨Or.inl hF.1.1,?_⟩,f,fun n hn=>Or.inl (hF.2.2.2 _ hn)⟩
    intro a b ha hb
    rcases ha with ha|ha
    · rcases hb with hb|hb
      · exact Or.inl (hF.1.2 ha hb)
      · subst b
        by_cases h0 : a=0
        · exact Or.inr (by omega)
        · exact Or.inl (hF.2.2.2 _ (by omega))
    · subst a
      rcases hb with hb|hb
      · by_cases h0 : b=0
        · exact Or.inr (by omega)
        · exact Or.inl (hF.2.2.2 _ (by omega))
      · subst b
        exact Or.inl (hF.2.2.2 _ (by have hp:=hF.2.1; omega))
  have heq : ∀ n, T n ↔ U n ∧ V n := by
    intro n
    constructor
    · intro hn; exact ⟨hTU _ hn,Or.inl hn⟩
    · intro ⟨hu,hv⟩
      rcases hv with hv|he
      · exact hv
      · subst n
        exact False.elim (hU.2.2.1 hu)
  rcases h.2 U V (frob_num hU) hV hTU (fun _ hn=>Or.inl hn) heq with hs|hs
  · exact hs
  · exact False.elim (hF.2.2.1 (hs f (Or.inr rfl)))

theorem frob_exists {T : Nat → Prop} (hT : Numerical T) (hg : ∃ n, ¬ T n) :
    ∃ f, Frobenius T f := by
  obtain ⟨N,hN⟩ := hT.2
  obtain ⟨n,hn⟩ := hg
  have hle : n≤N := by
    by_cases h : N<n
    · exact False.elim (hn (hN _ h))
    · omega
  obtain ⟨a,ha,hamin⟩ := min_exists (fun a => a≤N ∧ ¬ T (N-a)) ⟨N-n,by omega,by rwa [show N-(N-n)=n by omega]⟩
  refine ⟨N-a,hT.1,?_,ha.2,?_⟩
  · by_cases h : N-a=0
    · exact False.elim (ha.2 (h.symm ▸ hT.1.1))
    · omega
  · intro t ht
    by_cases h : N<t
    · exact hN _ h
    · apply Classical.byContradiction
      intro hnot
      exact hamin (N-t) (by omega) ⟨by omega,by rwa [show N-(N-t)=t by omega]⟩

theorem component_equiv {S T : Nat → Prop} (hproper : ∃ n, ¬ T n) :
    Component S T ↔ (Irred T ∧ Sub S T) := by
  constructor
  · intro ⟨f,hI,hST⟩
    exact ⟨max_irred hI,hST⟩
  · intro ⟨hI,hST⟩
    obtain ⟨f,hF⟩ := frob_exists hI.1 hproper
    exact ⟨f,irred_max hI hF,hST⟩

theorem special_in_over {S R : Nat → Prop} {F : Nat}
    (hS : Frobenius S F) (hR : AddMon R) (hsub : Sub S R)
    (hgt : ∃ n, R n ∧ ¬ S n) :
    ∃ g, Special S g ∧ R g := by
  obtain ⟨n,hn,hsn⟩ := hgt
  have hle : n≤F := by
    by_cases h : F<n
    · exact False.elim (hsn (hS.2.2.2 _ h))
    · omega
  obtain ⟨a,⟨ha,har,has⟩,hamin⟩ :=
    min_exists (fun a=>a≤F ∧ R (F-a) ∧ ¬ S (F-a))
      ⟨F-n,by omega,by rwa [show F-(F-n)=n by omega],by rwa [show F-(F-n)=n by omega]⟩
  have hbig : ∀ t, F-a<t → R t → S t := by
    intro t ht hrt
    by_cases h : F<t
    · exact hS.2.2.2 _ h
    · apply Classical.byContradiction
      intro hst
      exact hamin (F-t) (by omega) ⟨by omega,by rwa [show F-(F-t)=t by omega],by rwa [show F-(F-t)=t by omega]⟩
  have hpos : 0<F-a := by
    by_cases h : F-a=0
    · exact False.elim (has (h.symm ▸ hS.1.1))
    · omega
  refine ⟨F-a,⟨has,⟨Or.inl hS.1.1,?_⟩⟩,har⟩
  intro x y hx hy
  rcases hx with hx|hx
  · rcases hy with hy|hy
    · exact Or.inl (hS.1.2 hx hy)
    · subst y
      by_cases h0 : x=0
      · exact Or.inr (by omega)
      · exact Or.inl (hbig _ (by omega) (hR.2 (hsub _ hx) har))
  · subst x
    rcases hy with hy|hy
    · by_cases h0 : y=0
      · exact Or.inr (by omega)
      · exact Or.inl (hbig _ (by omega) (hR.2 har (hsub _ hy)))
    · subst y
      exact Or.inl (hbig _ (by omega) (hR.2 har har))

def Decomposition (S : Nat → Prop) (k : Nat) (T : Fin k → Nat → Prop) : Prop :=
  (∀ i, Irred (T i)) ∧ (∀ n, S n ↔ ∀ i, T i n) ∧
  (∀ i, ∃ n, ¬ S n ∧ ∀ j, j≠i → T j n)

theorem family_decomposition {S : Nat → Prop} {F k : Nat}
    {T : Fin k → Nat → Prop} (hS : Frobenius S F) :
    Family S (GapList S F) k T ↔ Decomposition S k T := by
  constructor
  · intro h
    have hc : ∀ i, Irred (T i) ∧ Sub S (T i) := by
      intro i
      obtain ⟨f,hI,hsub⟩ := h.1 i
      exact ⟨max_irred hI,hsub⟩
    refine ⟨fun i=>(hc i).1,?_,?_⟩
    · intro n
      constructor
      · intro hn i
        exact (hc i).2 _ hn
      · intro hn
        apply Classical.byContradiction
        intro hns
        let R := fun n => ∀ i, T i n
        have hR : AddMon R := ⟨fun i => (hc i).1.1.1.1,fun ha hb i => (hc i).1.1.1.2 (ha i) (hb i)⟩
        obtain ⟨g,hg,hRg⟩ := special_in_over hS hR (fun n hn i => (hc i).2 _ hn) ⟨n,hn,hns⟩
        obtain ⟨i,hi⟩ := h.2.1 _ ((gaplist_mem hS).2 hg)
        exact hi (hRg i)
    · intro i
      obtain ⟨g,hg⟩ := h.2.2 i
      refine ⟨g,((gaplist_mem hS).1 hg.1).1,?_⟩
      intro j hne
      exact Classical.byContradiction (fun h => hne (hg.2.2 _ h))
  · intro h
    have hST : ∀ i, Sub S (T i) := fun i n hn => (h.2.1 _).1 hn i
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨n,hns,hn⟩ := h.2.2 i
      have hnt : ¬ T i n := by
        intro ht
        apply hns
        apply (h.2.1 _).2
        intro j
        by_cases he : j=i
        · subst j; exact ht
        · exact hn j he
      exact (component_equiv ⟨n,hnt⟩).2 ⟨h.1 i,hST i⟩
    · intro g hg
      exact Classical.byContradiction (fun hno => ((gaplist_mem hS).1 hg).1 ((h.2.1 _).2 (fun i=>Classical.byContradiction (fun hi=>hno ⟨i,hi⟩))))
    · intro i
      obtain ⟨n,hns,hn⟩ := h.2.2 i
      let R := fun n => ∀ j, j≠i → T j n
      have hR : AddMon R := ⟨fun j _ => (h.1 j).1.1.1,fun ha hb j hne => (h.1 j).1.1.2 (ha j hne) (hb j hne)⟩
      obtain ⟨g,hg,hRg⟩ := special_in_over hS hR (fun n hn j _=>hST j n hn) ⟨n,hn,hns⟩
      refine ⟨g,(gaplist_mem hS).2 hg,?_,?_⟩
      · intro hi
        apply hg.1
        apply (h.2.1 _).2
        intro j
        by_cases he : j=i
        · subst j; exact hi
        · exact hRg j he
      · intro j hj
        by_cases he : j=i
        · exact he
        · exact False.elim (hj (hRg j he))

theorem length_upper {S : Nat → Prop} {F k : Nat} {T : Fin k → Nat → Prop}
    (hS : Frobenius S F) (h : Decomposition S k T) :
    k ≤ (GapList S F).length := by
  classical
  have hf := (family_decomposition hS).2 h
  let p : Fin k → Nat := fun i=>Classical.choose (hf.2.2 i)
  have hp : ∀ i, Private (GapList S F) T i (p i) := fun i=>Classical.choose_spec (hf.2.2 i)
  have hinj : ∀ i j, p i=p j → i=j := by
    intro i j he
    have hi := (hp j).2.2 i
    exact hi (by rw [←he]; exact (hp i).2.1)
  have hnodup : ((List.finRange k).map p).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange k)).imp (fun hne he=>hne (hinj _ _ he))
  have hsub : (List.finRange k).map p ⊆ GapList S F := by
    intro g hg
    obtain ⟨i,hi,he⟩ := List.mem_map.mp hg
    subst g
    exact (hp i).1
  have hh := hnodup.length_le_of_subset hsub
  simpa using hh

theorem decomposition_interval {S : Nat → Prop} {F k l : Nat}
    (hS : Frobenius S F) (high : ∀ g, Special S g → F<2*g)
    (hl : k≤l) (hb : l≤(GapList S F).length)
    (he : ∃ T : Fin k → Nat → Prop, Decomposition S k T) :
    ∃ T : Fin l → Nat → Prop, Decomposition S l T := by
  obtain ⟨T,hT⟩ := he
  obtain ⟨R,hR⟩ := interval hS high hl hb ⟨T,(family_decomposition hS).2 hT⟩
  exact ⟨R,(family_decomposition hS).1 hR⟩

theorem list_get_inj {L : List Nat} (h : L.Nodup) (i j : Fin L.length)
    (he : L.get i=L.get j) : i=j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons a L ih =>
    have hn := List.nodup_cons.mp h
    revert he
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro _; rfl
      · intro he
        have hmem := L.get_mem j
        simp at he
        exact False.elim (hn.1 (he ▸ hmem))
    · refine Fin.cases ?_ (fun j=>?_) j
      · intro he
        have hmem := L.get_mem i
        simp at he
        exact False.elim (hn.1 (he ▸ hmem))
      · intro he
        have hh : L.get i=L.get j := by simpa using he
        rw [ih hn.2 i j hh]

theorem maximum_attained {S : Nat → Prop} {F : Nat}
    (hS : Frobenius S F) (high : ∀ g, Special S g → F<2*g) :
    ∃ T : Fin (GapList S F).length → Nat → Prop,
      Decomposition S (GapList S F).length T := by
  classical
  let G := GapList S F
  have choices : ∀ i : Fin G.length, ∃ U, MaxMissing U (G.get i) ∧ Sub S U ∧
      ∀ w, Special S w → ((¬ U w) ↔ w=G.get i) := by
    intro i
    apply singleton_mask hS high
    exact (gaplist_mem hS).1 (G.get_mem i)
  let T : Fin G.length → Nat → Prop := fun i=>Classical.choose (choices i)
  have hc : ∀ i, MaxMissing (T i) (G.get i) ∧ Sub S (T i) ∧
      ∀ w, Special S w → ((¬ T i w) ↔ w=G.get i) := fun i=>Classical.choose_spec (choices i)
  refine ⟨T,(family_decomposition hS).1 ?_⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    exact ⟨G.get i,(hc i).1,(hc i).2.1⟩
  · intro g hg
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hg
    exact ⟨i,((hc i).2.2 _ ((gaplist_mem hS).1 hg)).2 hi.symm⟩
  · intro i
    have hg := G.get_mem i
    have hs := (gaplist_mem hS).1 hg
    refine ⟨G.get i,hg,((hc i).2.2 _ hs).2 rfl,?_⟩
    intro j hj
    exact list_get_inj (gaplist_nodup S F) j i (((hc j).2.2 _ hs).1 hj).symm

def Length (S : Nat → Prop) (n : Nat) : Prop :=
  ∃ T : Fin n → Nat → Prop, Decomposition S n T

theorem exact_interval {S : Nat → Prop} {F : Nat}
    (hS : Frobenius S F) (high : ∀ g, Special S g → F<2*g) :
    ∃ r, ∀ n, Length S n ↔ (r≤n ∧ n≤(GapList S F).length) := by
  obtain ⟨r,hr,hmin⟩ := min_exists (Length S) ⟨_,maximum_attained hS high⟩
  refine ⟨r,?_⟩
  intro n
  constructor
  · intro hn
    obtain ⟨T,hT⟩ := hn
    refine ⟨?_, length_upper hS hT⟩
    by_cases h : n<r
    · exact False.elim (hmin _ h ⟨T,hT⟩)
    · omega
  · intro ⟨hl,hb⟩
    exact decomposition_interval hS high hl hb hr

def Ordinary (m : Nat) (n : Nat) : Prop := n=0 ∨ m≤n

theorem ordinary_frob {m : Nat} (hm : 2≤m) :
    Frobenius (Ordinary m) (m-1) := by
  refine ⟨⟨Or.inl rfl,?_⟩,by omega,?_,?_⟩
  · intro a b ha hb
    rcases ha with ha|ha
    · subst a; simpa using hb
    · exact Or.inr (by omega)
  · intro h
    rcases h with h|h <;> omega
  · intro n hn
    exact Or.inr (by omega)

theorem ordinary_special {m g : Nat} (_hm : 2≤m) :
    Special (Ordinary m) g ↔ (0<g ∧ g<m ∧ m≤2*g) := by
  constructor
  · intro h
    have hgpos : 0<g := by
      by_cases h0 : g=0
      · exact False.elim (h.1 (Or.inl h0))
      · omega
    have hglt : g<m := by
      by_cases hn : m≤g
      · exact False.elim (h.1 (Or.inr hn))
      · omega
    have h2 : Ordinary m (g+g) ∨ g+g=g := h.2.2 (Or.inr rfl : Ordinary m g ∨ g=g) (Or.inr rfl)
    rcases h2 with (he|hle)|he <;> exact ⟨hgpos,hglt,by omega⟩
  · intro ⟨hgpos,hglt,hg2⟩
    refine ⟨?_,⟨Or.inl (Or.inl rfl),?_⟩⟩
    · intro h
      rcases h with he|hle <;> omega
    · intro a b ha hb
      rcases ha with (ha|ha)|ha
      · subst a; simpa using hb
      · exact Or.inl (Or.inr (by omega))
      · subst a
        rcases hb with (hb|hb)|hb
        · exact Or.inr (by omega)
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inl (Or.inr (by omega))

theorem ordinary_interval {m : Nat} (hm : 2≤m) :
    ∃ r, ∀ n, Length (Ordinary m) n ↔ (r≤n ∧ n≤(GapList (Ordinary m) (m-1)).length) := by
  apply exact_interval (ordinary_frob hm)
  intro g hg
  have h := (ordinary_special hm).1 hg
  omega

theorem range_high_count (l n : Nat) :
    ((List.range n).filter (fun g=> decide (l≤g))).length = n-l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : l≤n
    · simp [h]; omega
    · simp [h]; omega

theorem ordinary_gap_count {m : Nat} (hm : 2≤m) :
    (GapList (Ordinary m) (m-1)).length = m/2 := by
  classical
  unfold GapList
  have he : m-1+1=m := by omega
  rw [he]
  have hfilter : ((List.range m).filter (fun g=>decide (Special (Ordinary m) g))) =
      ((List.range m).filter (fun g=>decide ((m+1)/2≤g))) := by
    apply List.filter_congr
    intro g hg
    have hglt := List.mem_range.mp hg
    have hs : Special (Ordinary m) g ↔ (m+1)/2≤g := by
      rw [ordinary_special hm]
      omega
    simp [hs]
  rw [hfilter, range_high_count]
  omega

theorem ordinary_exact_interval {m : Nat} (hm : 2≤m) :
    ∃ r, ∀ n, Length (Ordinary m) n ↔ (r≤n ∧ n≤m/2) := by
  simpa [ordinary_gap_count hm] using ordinary_interval hm


end HighGap
