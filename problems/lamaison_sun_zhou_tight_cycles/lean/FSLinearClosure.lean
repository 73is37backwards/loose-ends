module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSPairPath
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset
variable {k L : ℕ} {hk : 3≤k} {rev : Bool}
variable {C : Type*} [Fintype C] [DecidableEq C]
variable {w : C→ℝ} {T K : Finset (Tuple k C)}

omit [Fintype C] [DecidableEq C] in
theorem fs_insert_diagonal (W : List (ℕ×ℕ)) {u v : Tuple k C}
    (hu : u∈T)
    (h : MixedReach k hk rev T (W.filter (fun p=>p.1≠p.2)) u v) :
    MixedReach k hk rev T W u v := by
  induction W generalizing u with
  | nil => exact h
  | cons p W ih =>
    rcases p with ⟨a,b⟩
    by_cases hab : a=b
    · subst b
      have h' : MixedReach k hk rev T (W.filter (fun p=>p.1≠p.2)) u v := by
        simpa only [List.filter_cons,decide_not,decide_true, Bool.not_true, Bool.false_eq_true, ite_false] using h
      exact ⟨u,hu,rfl,ih hu h'⟩
    · have h' : MixedReach k hk rev T ((a,b)::W.filter (fun p=>p.1≠p.2)) u v := by
        simpa [hab] using h
      obtain ⟨s,hs,he,hrest⟩ := h'
      exact ⟨s,hs,he,ih hs hrest⟩

def fsAllDiagonal (D : List (ℕ×ℕ)) : Prop := ∀ p∈D,p.1=p.2

theorem fsStripFirst {W R : List (ℕ×ℕ)} {p : ℕ×ℕ}
    (h : W.filter (fun q=>q.1≠q.2)=p::R) :
    ∃ D V, W=D++p::V ∧ fsAllDiagonal D ∧ V.filter (fun q=>q.1≠q.2)=R := by
  induction W with
  | nil => simp at h
  | cons q W ih =>
    by_cases hq : q.1=q.2
    · have h' : W.filter (fun q=>q.1≠q.2)=p::R := by simpa [hq] using h
      obtain ⟨D,V,hW,hD,hV⟩ := ih h'
      refine ⟨q::D,V,by simp [hW],?_,hV⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hq
      · exact hD a ha
    · have H : q=p ∧ W.filter (fun q=>q.1≠q.2)=R := by simpa [hq] using h
      obtain ⟨rfl,hR⟩ := H
      exact ⟨[],W,rfl,by simp [fsAllDiagonal],hR⟩

/-- Two consecutive unequal arrows in the filtered list originate at positions
with only diagonal arrows between them. -/
theorem fsAdjacentDecomp {W A B : List (ℕ×ℕ)} {p q : ℕ×ℕ}
    (h : W.filter (fun a=>a.1≠a.2)=A++p::q::B) :
    ∃ U D V,W=U++p::D++q::V ∧ fsAllDiagonal D := by
  induction A generalizing W with
  | nil =>
    obtain ⟨U,R,hW,_,hR⟩ := fsStripFirst h
    obtain ⟨D,V,hR',hD,_⟩ := fsStripFirst hR
    exact ⟨U,D,V,by rw [hW,hR']; simp [List.append_assoc],hD⟩
  | cons a A ih =>
    obtain ⟨D,R,hW,_,hR⟩ := fsStripFirst h
    obtain ⟨U,E,V,hR',hE⟩ := ih hR
    exact ⟨D++[a]++U,E,V,by rw [hW,hR']; simp [List.append_assoc],hE⟩

theorem fsFilteredPairMem {V : List (ℕ×ℕ)} {p : ℕ×ℕ}
    (h : p∈V.filter (fun p=>p.1≠p.2)) : p∈V ∧ p.1≠p.2 := by
  have H := List.mem_filter.mp h
  exact ⟨H.1,of_decide_eq_true H.2⟩

theorem fsEnd_last (p : ℕ×ℕ) (W : List (ℕ×ℕ)) :
    fsEnd p.2 W=((p::W)[W.length]'(by simp)).2 := by
  induction W generalizing p with
  | nil => rfl
  | cons q W ih =>
    rw [fsEnd_cons,ih]
    simp

omit [Fintype C] [DecidableEq C] in
theorem fs_hold_diagonal {x : Tuple k C} (hx : x∈T) (D : List (ℕ×ℕ))
    (hD : fsAllDiagonal D) : MixedReach k hk rev T D x x := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    exact ⟨x,hx,by rw [hD p (by simp)],ih (fun q hq=>hD q (by simp [hq]))⟩

omit [Fintype C] in
def fsLinearMatch (K : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool) (V : List (ℕ×ℕ)) : Prop :=
  ∀ p∈V,p.1≠p.2 → ∃ x∈K,∃ y∈K,x (ocoord k hk rev p.1)=y (ocoord k hk rev p.2)

omit [Fintype C] in
def fsLinearPair (w : C→ℝ) (K : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool)
    (L : ℕ) (V : List (ℕ×ℕ)) : Prop :=
  ∀ A D B : List (ℕ×ℕ), ∀ p q : ℕ×ℕ,
    V=A++p::D++q::B → p.1≠p.2 → q.1≠q.2 → fsAllDiagonal D → D.length<L →
    (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev p.1)) ∧
    (9/10:ℝ)<pairMass w (pairProjection K (ocoord k hk rev p.2) (ocoord k hk rev q.1)) ∧
    (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev q.2))

omit [Fintype C] [DecidableEq C] in
def fsLinearJoin (T K : Finset (Tuple k C)) (hk : 3≤k) (rev : Bool)
    (L : ℕ) (V : List (ℕ×ℕ)) : Prop :=
  ∀ A D B : List (ℕ×ℕ),V=A++D++B → L≤D.length → fsAllDiagonal D →
    ∀ x∈K,∀ y∈K,MixedReach k hk rev T D x y

/-- If no interior long connector exists, all successive unequal arrows lie
in one chunk; realize the chunk by dense pair propagation and put back holds. -/
theorem fs_linear_chunk (hw : weightOK w) (hKT : K⊆T) (hK : K.Nonempty)
    (V : List (ℕ×ℕ)) (hm : fsLinearMatch K hk rev V) (hp : fsLinearPair w K hk rev L V)
    (hsplit : ¬∃ A D B : List (ℕ×ℕ),V=A++D++B ∧ A≠[] ∧ B≠[] ∧ L≤D.length ∧ fsAllDiagonal D) :
    ∃ x∈K,∃ y∈K,MixedReach k hk rev T V x y := by
  let U := V.filter (fun p=>p.1≠p.2)
  have hadj (i : ℕ) (hi : i+1<U.length) :
      let p := U[i]'(by omega)
      let q := U[i+1]'hi
      (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev p.1)) ∧
      (9/10:ℝ)<pairMass w (pairProjection K (ocoord k hk rev p.2) (ocoord k hk rev q.1)) ∧
      (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev q.2)) := by
    let p := U[i]'(by omega)
    let q := U[i+1]'hi
    have H : U=U.take i++p::q::U.drop (i+2) := by
      have h1 := List.drop_eq_getElem_cons (l:=U) (i:=i) (by omega)
      have h2 := List.drop_eq_getElem_cons (l:=U) (i:=i+1) hi
      rw [h2] at h1
      calc
        U = U.take i++U.drop i := (List.take_append_drop i U).symm
        _ = _ := by rw [h1]
    obtain ⟨A,D,B,hV,hD⟩ := fsAdjacentDecomp H
    have hshort : D.length<L := by
      by_contra! h
      exact hsplit ⟨A++[p],D,q::B,by rw [hV]; simp [List.append_assoc],by simp,by simp,h,hD⟩
    have hm1 := (fsFilteredPairMem (show p∈U from List.getElem_mem (by omega))).2
    have hm2 := (fsFilteredPairMem (show q∈U from List.getElem_mem hi)).2
    exact hp A D B p q hV hm1 hm2 hD hshort
  have hpath (U' : List (ℕ×ℕ)) (hU' : U=U') :
      ∃ x∈K,∃ y∈K,MixedReach k hk rev T U' x y := by
    cases U' with
    | nil =>
      obtain ⟨x,hx⟩ := hK
      exact ⟨x,hx,x,hx,rfl⟩
    | cons p R =>
      cases R with
      | nil =>
        have hp' : p∈U := by rw [hU']; simp
        obtain ⟨hpV,hpne⟩ := fsFilteredPairMem hp'
        obtain ⟨x,hx,y,hy,he⟩ := hm p hpV hpne
        exact ⟨x,hx,y,hy,mixed_single (hKT hy) he⟩
      | cons q R =>
        have hAdj' (i : ℕ) (hi : i+1<(p::q::R).length) :
            let a := (p::q::R)[i]'(by omega)
            let b := (p::q::R)[i+1]'hi
            (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev a.1)) ∧
            (9/10:ℝ)<pairMass w (pairProjection K (ocoord k hk rev a.2) (ocoord k hk rev b.1)) ∧
            (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev b.2)) := by
          have H := hadj i (by rwa [hU'])
          simpa only [hU'] using H
        have hstart := (hAdj' 0 (by simp)).1
        have hchain : fsPairChain w K hk rev p.2 (q::R) :=
          fsPairChain_of_getElem p (q::R) (fun i hi=>(hAdj' i hi).2.1)
        have hfinish : (4/5:ℝ)<colorMass w (projection K (ocoord k hk rev (fsEnd p.2 (q::R)))) := by
          rw [fsEnd_last]
          exact (hAdj' R.length (by simp)).2.2
        exact fs_open_path hw hKT hKT p (q::R) hstart hchain hfinish
  obtain ⟨x,hx,y,hy,hxy⟩ := hpath U rfl
  exact ⟨x,hx,y,hy,fs_insert_diagonal V (hKT hx) hxy⟩

/-- Arbitrary finite linear word closure by dense chunks and long diagonal
connectors. The hypotheses are expressed as exact list subinterval properties. -/
theorem fs_linear_path (hw : weightOK w) (hKT : K⊆T) (hK : K.Nonempty)
    (V : List (ℕ×ℕ)) (hm : fsLinearMatch K hk rev V) (hp : fsLinearPair w K hk rev L V)
    (hj : fsLinearJoin T K hk rev L V) :
    ∃ x∈K,∃ y∈K,MixedReach k hk rev T V x y := by
  have main (m : ℕ) : ∀ V : List (ℕ×ℕ), V.length=m →
      fsLinearMatch K hk rev V → fsLinearPair w K hk rev L V → fsLinearJoin T K hk rev L V →
      ∃ x∈K,∃ y∈K,MixedReach k hk rev T V x y := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro V hlen hm hp hj
      by_cases hsplit : ∃ A D B : List (ℕ×ℕ),V=A++D++B ∧ A≠[] ∧ B≠[] ∧ L≤D.length ∧ fsAllDiagonal D
      · obtain ⟨A,D,B,hV,hA,hB,hD,hdiag⟩ := hsplit
        have hlA : A.length < m := by
          have hB' := List.length_pos_iff.mpr hB
          rw [hV,List.length_append,List.length_append] at hlen
          omega
        have hlB : B.length < m := by
          have hA' := List.length_pos_iff.mpr hA
          rw [hV,List.length_append,List.length_append] at hlen
          omega
        have hmA : fsLinearMatch K hk rev A := by intro p h; exact hm p (by rw [hV]; simp [h])
        have hmB : fsLinearMatch K hk rev B := by intro p h; exact hm p (by rw [hV]; simp [h])
        have hpA : fsLinearPair w K hk rev L A := by
          intro a d b p q h
          apply hp a d (b++D++B) p q
          rw [hV,h]
          simp [List.append_assoc]
        have hpB : fsLinearPair w K hk rev L B := by
          intro a d b p q h
          apply hp (A++D++a) d b p q
          rw [hV,h]
          simp [List.append_assoc]
        have hjA : fsLinearJoin T K hk rev L A := by
          intro a d b h
          apply hj a d (b++D++B)
          rw [hV,h]
          simp [List.append_assoc]
        have hjB : fsLinearJoin T K hk rev L B := by
          intro a d b h
          apply hj (A++D++a) d b
          rw [hV,h]
          simp [List.append_assoc]
        obtain ⟨x,hx,y,hy,hxy⟩ := ih A.length hlA A rfl hmA hpA hjA
        obtain ⟨u,hu,v,hv,huv⟩ := ih B.length hlB B rfl hmB hpB hjB
        have hyu := hj A D B hV hD hdiag y hy u hu
        exact ⟨x,hx,v,hv,hV.symm ▸ mixed_join (mixed_join hxy hyu) huv⟩
      · exact fs_linear_chunk hw hKT hK V hm hp hsplit
  exact main V.length V rfl hm hp hj


end LSZTightCycles.GeneralCycle
