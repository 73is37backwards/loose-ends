module
public import problems.dense_cyclic_sums.lean.CoreCandidates
public import problems.dense_cyclic_sums.lean.DisjointGreedy

@[expose] public section
noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Valid forms are a finite subtype of their actual label parameters. -/
def CoreActiveForm.key {X Y Z : Finset G} (A : CoreActiveForm X Y Z) : Fin 4×G×G×G :=
  (A.mode,A.a,A.b,A.c)

omit [Fintype G] [DecidableEq G] in
theorem CoreActiveForm.key_injective {X Y Z : Finset G} :
    Function.Injective (CoreActiveForm.key : CoreActiveForm X Y Z → Fin 4×G×G×G) := by
  intro A B h
  rcases A with ⟨m,a,b,c,ha,hx,hy,hz⟩
  rcases B with ⟨m',a',b',c',ha',hx',hy',hz'⟩
  simp [CoreActiveForm.key] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

noncomputable instance {X Y Z : Finset G} : Fintype (CoreActiveForm X Y Z) :=
  Fintype.ofInjective CoreActiveForm.key CoreActiveForm.key_injective

noncomputable instance {X Y Z : Finset G} : DecidableEq (CoreActiveForm X Y Z) :=
  Classical.decEq _

def CoreBaseForm.key {X Y Z : Finset G} (A : CoreBaseForm X Y Z) : G×G×G×G×G×G :=
  (A.a,A.b,A.c,A.u0,A.v0,A.w0)

omit [Fintype G] [DecidableEq G] in
theorem CoreBaseForm.key_injective {X Y Z : Finset G} :
    Function.Injective (CoreBaseForm.key : CoreBaseForm X Y Z → G×G×G×G×G×G) := by
  intro A B h
  rcases A with ⟨a,b,c,u,v,w,ha,hx,hy,hz,hxy,hxz,hyz⟩
  rcases B with ⟨a',b',c',u',v',w',ha',hx',hy',hz',hxy',hxz',hyz'⟩
  simp [CoreBaseForm.key] at h
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

noncomputable instance {X Y Z : Finset G} : Fintype (CoreBaseForm X Y Z) :=
  Fintype.ofInjective CoreBaseForm.key CoreBaseForm.key_injective

noncomputable instance {X Y Z : Finset G} : DecidableEq (CoreBaseForm X Y Z) :=
  Classical.decEq _

omit [DecidableEq G] in
/-- The active catalogue counts only a mode and three formal labels;
there is no multiplication by the number of copies of an equal label. -/
theorem coreActiveForm_card_le (X Y Z : Finset G) :
    Fintype.card (CoreActiveForm X Y Z) ≤ 4*(Fintype.card G)^3 := by
  calc
    _ ≤ Fintype.card (Fin 4×G×G×G) := Fintype.card_le_of_injective _ CoreActiveForm.key_injective
    _ = _ := by simp [Fintype.card_prod]; ring

omit [DecidableEq G] in
/-- The base catalogue has six residue parameters. -/
theorem coreBaseForm_card_le (X Y Z : Finset G) :
    Fintype.card (CoreBaseForm X Y Z) ≤ (Fintype.card G)^6 := by
  calc
    _ ≤ Fintype.card (G×G×G×G×G×G) := Fintype.card_le_of_injective _ CoreBaseForm.key_injective
    _ = _ := by simp [Fintype.card_prod]; ring

omit [AddCommGroup G] [Fintype G] in
theorem pieceUnion_size {T : Type*} [DecidableEq T] (K : Finset T) (P : T→AbsPiece G G)
    (N : ℕ) (h : ∀ i∈K, PieceSizeLE (P i) N) : PieceSizeLE (pieceUnion K P) (K.card*N) := by
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ∑ i∈K,(P i).x.card := Finset.card_biUnion_le
      _ ≤ ∑ _i∈K,N := Finset.sum_le_sum (fun i hi => (h i hi).1)
      _ = _ := by simp
  · calc
      _ ≤ ∑ i∈K,(P i).y.card := Finset.card_biUnion_le
      _ ≤ ∑ _i∈K,N := Finset.sum_le_sum (fun i hi => (h i hi).2.1)
      _ = _ := by simp
  · calc
      _ ≤ ∑ i∈K,(P i).z.card := Finset.card_biUnion_le
      _ ≤ ∑ _i∈K,N := Finset.sum_le_sum (fun i hi => (h i hi).2.2)
      _ = _ := by simp

omit [AddCommGroup G] [Fintype G] in
theorem pieceUnion_sub {T : Type*} [DecidableEq T] (K : Finset T) (P : T→AbsPiece G G)
    {i : T} (hi : i∈K) : (P i).sub (pieceUnion K P) :=
  ⟨fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩,
   fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩,
   fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩

omit [AddCommGroup G] [Fintype G] in
/-- Greedy construction of many pairwise disjoint concrete candidate
pieces, indexed directly by Fin m. Each new choice avoids the union
of the already chosen physical pieces. -/
theorem many_core_pieces {Q : Type*} (P : Q→AbsPiece G G) (B : AbsPiece G G) (L N m : ℕ)
    (hB : PieceSizeLE B L) (hsize : ∀ q, PieceSizeLE (P q) N)
    (hchoose : ∀ W, PieceSizeLE W (L+N*m) → ∃ q, (P q).disj W) :
    ∃ f : Fin m→Q, (∀ i, (P (f i)).disj B) ∧
      (∀ i j, i≠j→(P (f i)).disj (P (f j))) := by
  have H : ∀ j≤m, ∃ f : Fin j→Q, (∀ i, (P (f i)).disj B) ∧
      (∀ i k, i≠k→(P (f i)).disj (P (f k))) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
    | succ j ih =>
      intro hj
      obtain ⟨f,hfB,hf⟩ := ih (by omega)
      let U := pieceUnion (Finset.univ : Finset (Fin j)) (P∘f)
      have hU : PieceSizeLE U (j*N) := by
        simpa [U] using
          pieceUnion_size (Finset.univ : Finset (Fin j)) (P∘f) N (fun i _=>hsize (f i))
      have hW : PieceSizeLE (B.cup U) (L+N*m) := by
        apply PieceSizeLE.mono (pieceSizeLE_cup hB hU)
        rw [Nat.mul_comm j N]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left N (by omega)) L
      obtain ⟨q,hq⟩ := hchoose (B.cup U) hW
      obtain ⟨hqB,hqU⟩ := AbsPiece.disj_cup_right.mp hq
      have hqi (i : Fin j) : (P q).disj (P (f i)) :=
        AbsPiece.disj_sub_right hqU (pieceUnion_sub Finset.univ (P∘f) (Finset.mem_univ i))
      refine ⟨Fin.snoc f q,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun k=>?_) i
        · simpa using hqB
        · simpa using hfB k
      · intro i k
        refine Fin.lastCases ?_ (fun a=>?_) i
        · refine Fin.lastCases ?_ (fun b=>?_) k
          · simp
          · intro _
            simpa using hqi b
        · refine Fin.lastCases ?_ (fun b=>?_) k
          · intro _
            simpa using AbsPiece.disj_symm (hqi a)
          · intro hab
            have hne : a≠b := by intro h; apply hab; rw [h]
            simpa using hf a b hne
  exact H m le_rfl

/-- Arbitrarily many (up to a fixed linear bound) disjoint active gadgets
for each valid active form, with exact finite support budget. -/
theorem active_candidates {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (A : CoreActiveForm X Y Z) (B : AbsPiece G G) (D L m : ℕ) {ε : ℝ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : CoreDegreeBound F D) (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE B L) (hL : (L:ℝ)+18*m+16≤ε*(Fintype.card G:ℝ)/100) :
    ∃ f : Fin m→CoreActiveCandidate F A, (∀ i, (f i).occupied.disj B) ∧
      (∀ i j, i≠j→(f i).occupied.disj (f j).occupied) := by
  apply many_core_pieces CoreActiveCandidate.occupied B L 18 m hB CoreActiveCandidate.occupied_size
  intro W hW
  exact active_candidate_available A W D (L+18*m) hε hεsmall hn h hD hDsmall hW (by push_cast; linarith)

theorem base_candidates {X Y Z : Finset G} {F : Finset (CoreEdge G)}
    (A : CoreBaseForm X Y Z) (B : AbsPiece G G) (D L m : ℕ) {ε : ℝ}
    (hε : 0<ε) (hεsmall : ε≤1/100) (hn : 100≤ε*(Fintype.card G:ℝ))
    (h : NearfullCoreCards ε X Y Z)
    (hD : CoreDegreeBound F D) (hDsmall : (D:ℝ)≤ε*(Fintype.card G:ℝ)/100)
    (hB : PieceSizeLE B L) (hL : (L:ℝ)+15*m+15≤ε*(Fintype.card G:ℝ)/100) :
    ∃ f : Fin m→CoreBaseCandidate F A, (∀ i, (f i).helper.disj B) ∧
      (∀ i j, i≠j→(f i).helper.disj (f j).helper) := by
  apply many_core_pieces CoreBaseCandidate.helper B L 15 m hB CoreBaseCandidate.helperSize
  intro W hW
  exact base_candidate_available A W D (L+15*m) hε hεsmall hn h hD hDsmall hW (by push_cast; linarith)

end DenseCyclicSums
