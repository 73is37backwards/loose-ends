module
public import problems.dense_cyclic_sums.lean.CoreCandidateFamilies
public import problems.dense_cyclic_sums.lean.MarkedCatalogue
public import problems.dense_cyclic_sums.lean.LocalFormCount

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The two kinds of local signed forms in the simultaneous catalogue. -/
abbrev SourceForm (X Y Z : Finset G) := CoreActiveForm X Y Z ⊕ CoreBaseForm X Y Z

/-- No external identity is needed in this signed catalogue: copies with
identical labels have the same valid signed form and are lifted separately. -/
def sourceFormKey {X Y Z : Finset G} : SourceForm X Y Z → LocalFormKey G G
  | Sum.inl A => (A.mode,none,(A.a,A.b,A.c),fun _ => none)
  | Sum.inr A => (0,none,(A.a,A.b,A.c),![some (A.u0,0),some (A.v0,0),some (A.w0,0)])

omit [Fintype G] [DecidableEq G] in
theorem sourceFormKey_injective {X Y Z : Finset G} :
    Function.Injective (sourceFormKey : SourceForm X Y Z → LocalFormKey G G) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      apply congrArg Sum.inl
      apply CoreActiveForm.key_injective
      simpa only [CoreActiveForm.key,sourceFormKey] using
        congrArg (fun k : LocalFormKey G G => (k.1,k.2.2.1)) h
    | inr b =>
      have H := congrArg (fun k : LocalFormKey G G => k.2.2.2 0) h
      simp [sourceFormKey] at H
  | inr a =>
    cases b with
    | inl b =>
      have H := congrArg (fun k : LocalFormKey G G => k.2.2.2 0) h
      simp [sourceFormKey] at H
    | inr b =>
      apply congrArg Sum.inr
      apply CoreBaseForm.key_injective
      have H := congrArg (fun k : LocalFormKey G G => k.2.2.1) h
      have H0 := congrArg (fun k : LocalFormKey G G => k.2.2.2 0) h
      have H1 := congrArg (fun k : LocalFormKey G G => k.2.2.2 1) h
      have H2 := congrArg (fun k : LocalFormKey G G => k.2.2.2 2) h
      simp [sourceFormKey] at H H0 H1 H2
      simp [CoreBaseForm.key,H,H0,H1,H2]

omit [DecidableEq G] in
theorem sourceForm_card {X Y Z : Finset G} : Fintype.card (SourceForm X Y Z) ≤ 128*(Fintype.card G)^10 :=
  localForm_catalogue_card_le sourceFormKey sourceFormKey_injective Fintype.card_pos le_rfl

/-- Concrete raw catalogue. Both branches retain all data for the alternative
perfect matching, not only the matching used during partner enlargement. -/
structure RawSourceCatalogue (X Y Z : Finset G) (F : Finset (CoreEdge G)) (q : ℕ) where
  active : ∀ A : CoreActiveForm X Y Z, Fin q→CoreActiveCandidate F A
  base : ∀ A : CoreBaseForm X Y Z, Fin q→CoreBaseCandidate F A

def RawSourceCatalogue.occupied {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) : SourceForm X Y Z→Fin q→AbsPiece G G
  | Sum.inl A,i => (C.active A i).occupied
  | Sum.inr A,i => (C.base A i).helper

def RawSourceCatalogue.avoid {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (_C : RawSourceCatalogue X Y Z F q) : SourceForm X Y Z→Fin q→AbsPiece G G
  | Sum.inl A,_ => A.external
  | Sum.inr A,_ => A.olds

omit [Fintype G] in
theorem RawSourceCatalogue.hasPerfect {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) (f : SourceForm X Y Z) (i : Fin q) :
    CoreHasPerfect X Y Z F (C.occupied f i) := by
  cases f with
  | inl A => exact (C.active A i).perfect
  | inr A => exact (C.base A i).perfect

def RawSourceCatalogue.matching {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) (f : SourceForm X Y Z) (i : Fin q) : Finset (CoreEdge G) :=
  (C.hasPerfect f i).choose

omit [Fintype G] in
theorem RawSourceCatalogue.matching_perfect {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) (f : SourceForm X Y Z) (i : Fin q) :
    CorePerfect X Y Z F (C.occupied f i) (C.matching f i) := (C.hasPerfect f i).choose_spec

omit [Fintype G] [AddCommGroup G] in
theorem tagged_size_le {P : AbsPiece G G} {N : ℕ} (h : PieceSizeLE P N) : (signedPieceVerts P).card≤3*N := by
  rw [signedPieceVerts_card]
  obtain ⟨hx,hy,hz⟩ := h
  omega

omit [Fintype G] in
theorem RawSourceCatalogue.occupied_card {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) (f : SourceForm X Y Z) (i : Fin q) :
    (signedPieceVerts (C.occupied f i)).card≤54 := by
  cases f with
  | inl A => exact tagged_size_le (C.active A i).occupied_size
  | inr A => exact (tagged_size_le (C.base A i).helperSize).trans (by decide)

omit [Fintype G] in
theorem RawSourceCatalogue.avoid_card {X Y Z : Finset G} {F : Finset (CoreEdge G)} {q : ℕ}
    (C : RawSourceCatalogue X Y Z F q) (f : SourceForm X Y Z) (i : Fin q) :
    (signedPieceVerts (C.avoid f i)).card≤9 := by
  cases f with
  | inl A => exact (tagged_size_le (signedExternal_size A.mode A.a A.b A.c)).trans (by decide)
  | inr A => exact tagged_size_le (signedOlds_size 0 A.a A.b A.c A.u0 A.v0 A.w0)

/-- Construct the entire raw catalogue from the actual core density and
bad-degree conditions. The budget covers the union of previous choices. -/
theorem exists_raw_catalogue {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (B : AbsPiece G G) (D L q : ℕ) {ε : ℝ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z) (hD : CoreDegreeBound F D)
    (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE B L) (hL : (L:ℝ)+18*q+16≤ε*(Fintype.card G:ℝ)/100) :
    ∃ C : RawSourceCatalogue X Y Z F q,
      (∀ f i, (C.occupied f i).disj B) ∧
      ∀ f i j, i≠j→(C.occupied f i).disj (C.occupied f j) := by
  classical
  have ha (A : CoreActiveForm X Y Z) := active_candidates (F:=F) A B D L q hε hεsmall hn h hD hDsmall hB hL
  have hb (A : CoreBaseForm X Y Z) := base_candidates (F:=F) A B D L q hε hεsmall hn h hD hDsmall hB (by linarith)
  choose a haB had using ha
  choose b hbB hbd using hb
  refine ⟨⟨a,b⟩,?_,?_⟩
  · intro f i
    cases f with
    | inl A => exact haB A i
    | inr A => exact hbB A i
  · intro f i j hne
    cases f with
    | inl A => exact had A i j hne
    | inr A => exact hbd A i j hne

end DenseCyclicSums
