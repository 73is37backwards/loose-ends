module

public import problems.fo_sparse_graph_minima.lean.graphs
public import Mathlib.Data.List.OfFn

/-! Literal graph saturation for a finite forbidden family, as an instance of first-order sparse periodicity. -/

@[expose] public section

namespace FiniteFO

def Denotes {V : Type*} (R : V → V → Prop) :
    {k : ℕ} → Formula k → (Fin k → V) → Prop
  | _, .equ i j, a => a i = a j
  | _, .edge i j, a => R (a i) (a j)
  | _, .neg F, a => ¬ Denotes R F a
  | _, .and F K, a => Denotes R F a ∧ Denotes R K a
  | _, .ex F, a => ∃ v, Denotes R F (Fin.cases v a)

def Formula.or {k : ℕ} (f g : Formula k) : Formula k := .neg (.and (.neg f) (.neg g))
def Formula.imp {k : ℕ} (f g : Formula k) : Formula k := .or (.neg f) g
def Formula.all {k : ℕ} (f : Formula (k+1)) : Formula k := .neg (.ex (.neg f))
def Formula.top (k : ℕ) : Formula k := .all (.equ 0 0)
def Formula.bottom (k : ℕ) : Formula k := .neg (.top k)

def Formula.allList {k : ℕ} : List (Formula k) → Formula k
  | [] => .top k
  | f::l => .and f (.allList l)

def Formula.anyList {k : ℕ} : List (Formula k) → Formula k
  | [] => .bottom k
  | f::l => .or f (.anyList l)

theorem denotes_or {V : Type*} {k} (R : V → V → Prop) (a : Fin k → V) (f g : Formula k) :
    Denotes R (.or f g) a ↔ Denotes R f a ∨ Denotes R g a := by
  classical
  by_cases hf : Denotes R f a <;> by_cases hg : Denotes R g a <;> simp [Formula.or,Denotes,hf,hg]

theorem denotes_imp {V : Type*} {k} (R : V → V → Prop) (a : Fin k → V) (f g : Formula k) :
    Denotes R (.imp f g) a ↔ (Denotes R f a → Denotes R g a) := by
  classical simp [Formula.imp,denotes_or,Denotes,imp_iff_not_or]

theorem denotes_all {V : Type*} {k} (R : V → V → Prop) (a : Fin k → V) (f : Formula (k+1)) :
    Denotes R (.all f) a ↔ ∀ v, Denotes R f (Fin.cases v a) := by
  classical simp [Formula.all,Denotes]

theorem denotes_allList {V : Type*} {k} (R : V → V → Prop) (a : Fin k → V) (fs : List (Formula k)) :
    Denotes R (.allList fs) a ↔ ∀ f ∈ fs, Denotes R f a := by
  induction fs with
  | nil => simp [Formula.allList,Formula.top,denotes_all,Denotes]
  | cons f fs ih => simp [Formula.allList,Denotes,ih]

theorem denotes_anyList {V : Type*} {k} (R : V → V → Prop) (a : Fin k → V) (fs : List (Formula k)) :
    Denotes R (.anyList fs) a ↔ ∃ f ∈ fs, Denotes R f a := by
  induction fs with
  | nil => simp [Formula.anyList,Formula.bottom,Formula.top,denotes_all,Denotes]
  | cons f fs ih => simp [Formula.anyList,denotes_or,ih]

def shift (k t : ℕ) (i : Fin k) : Fin (k+t) := ⟨t+i.1,by omega⟩
def fresh (k t : ℕ) (i : Fin t) : Fin (k+t) := ⟨i.1,by omega⟩

def Formula.exMany {k : ℕ} : (t : ℕ) → Formula (k+t) → Formula k
  | 0,f => f
  | t+1,f => Formula.exMany t (.ex f)

theorem denotes_exMany {V : Type*} {k : ℕ} (R : V → V → Prop) (a : Fin k → V)
    (t : ℕ) (f : Formula (k+t)) :
    Denotes R (.exMany t f) a ↔
      ∃ b : Fin (k+t) → V, (∀ i, b (shift k t i)=a i) ∧ Denotes R f b := by
  induction t with
  | zero =>
    change Denotes R f a ↔ _
    have hs (i : Fin k) : shift k 0 i=i := by apply Fin.ext; simp [shift]
    constructor
    · intro hf
      exact ⟨a,fun i => congrArg a (hs i),hf⟩
    · rintro ⟨b,hb,hf⟩
      have hh : b=a := by funext i; simpa only [hs] using hb i
      simpa only [hh] using hf
  | succ t ih =>
    change Denotes R (.exMany t (.ex f)) a ↔ _
    rw [ih]
    change (∃ (b : Fin (k+t) → V), (∀ i, b (shift k t i)=a i) ∧
      ∃ v, Denotes R f (Fin.cases v b)) ↔ _
    have hshift (i : Fin k) : shift k (t+1) i=(shift k t i).succ := by
      apply Fin.ext; change _ + _ = _ + 1; omega
    constructor
    · rintro ⟨b,hb,v,hv⟩
      exact ⟨Fin.cases v b,fun i => by rw [hshift]; exact hb i,hv⟩
    · rintro ⟨b,hb,hf⟩
      let g : Fin (k+t) → V := fun i => b i.succ
      refine ⟨g,fun i => by simpa only [hshift] using hb i,b 0,?_⟩
      have he : Fin.cases (b 0) g=b := by funext i; exact Fin.cases rfl (fun _ => rfl) i
      rw [he]; exact hf

structure Pattern where
  size : ℕ
  adj : Fin size → Fin size → Bool

def CopyOf {V : Type*} (R : V → V → Prop) (H : Pattern) : Prop :=
  ∃ f : Fin H.size → V, Function.Injective f ∧ ∀ i j, H.adj i j=true → R (f i) (f j)

def RPlus {V : Type*} (R : V → V → Prop) {k : ℕ} (a : Fin k → V)
    (alt : Option (Fin k × Fin k)) (x y : V) : Prop :=
  R x y ∨ match alt with
    | none => False
    | some (u,v) => (x=a u ∧ y=a v) ∨ (x=a v ∧ y=a u)

def Formula.edgePlus {k t : ℕ} (alt : Option (Fin k × Fin k)) (x y : Fin (k+t)) : Formula (k+t) :=
  match alt with
  | none => .edge x y
  | some (u,v) => .or (.edge x y) (.or
      (.and (.equ x (shift k t u)) (.equ y (shift k t v)))
      (.and (.equ x (shift k t v)) (.equ y (shift k t u))))

theorem denotes_edgePlus {V : Type*} {k t : ℕ} (R : V → V → Prop)
    (a : Fin k → V) (b : Fin (k+t) → V) (hb : ∀ i, b (shift k t i)=a i)
    (alt : Option (Fin k × Fin k)) (i j : Fin (k+t)) :
    Denotes R (Formula.edgePlus alt i j) b ↔ RPlus R a alt (b i) (b j) := by
  cases alt with
  | none => simp [Formula.edgePlus,RPlus,Denotes]
  | some P =>
    obtain ⟨u,v⟩ := P
    simp [Formula.edgePlus,RPlus,denotes_or,Denotes,hb]

def Pattern.pairClause {k : ℕ} (H : Pattern) (alt : Option (Fin k × Fin k))
    (p : Fin H.size × Fin H.size) : Formula (k+H.size) :=
  let x := fresh k H.size p.1
  let y := fresh k H.size p.2
  .and (if p.1=p.2 then .top _ else .neg (.equ x y))
    (if H.adj p.1 p.2 then Formula.edgePlus alt x y else .top _)

def Pattern.copyFormula {k : ℕ} (H : Pattern) (alt : Option (Fin k × Fin k)) : Formula k :=
  .exMany H.size (.allList (((List.finRange H.size).product (List.finRange H.size)).map (H.pairClause alt)))

theorem denotes_top {V : Type*} {k : ℕ} (R : V → V → Prop) (b : Fin k → V) :
    Denotes R (.top k) b := by simp [Formula.top,denotes_all,Denotes]

theorem denotes_copy {V : Type*} {k : ℕ} (R : V → V → Prop)
    (a : Fin k → V) (H : Pattern) (alt : Option (Fin k × Fin k)) :
    Denotes R (H.copyFormula alt) a ↔ CopyOf (RPlus R a alt) H := by
  classical
  rw [Pattern.copyFormula,denotes_exMany]
  have hbody (b : Fin (k+H.size) → V) (hb : ∀ i, b (shift k H.size i)=a i) :
      Denotes R (.allList (((List.finRange H.size).product (List.finRange H.size)).map (H.pairClause alt))) b ↔
      Function.Injective (fun i => b (fresh k H.size i)) ∧
        ∀ i j, H.adj i j=true → RPlus R a alt (b (fresh k H.size i)) (b (fresh k H.size j)) := by
    rw [denotes_allList]
    simp only [List.mem_map]
    constructor
    · intro hp
      have hP (i j : Fin H.size) := hp (H.pairClause alt (i,j)) ⟨(i,j),by simp,rfl⟩
      constructor
      · intro i j he
        by_contra hne
        have hI := (hP i j).1
        exact (by simpa [Pattern.pairClause,hne,Denotes] using hI :
           ¬ b (fresh k H.size i)=b (fresh k H.size j)) he
      · intro i j hij
        have hI := (hP i j).2
        apply (denotes_edgePlus R a b hb alt _ _).mp
        simpa [Pattern.pairClause,hij,Denotes] using hI
    · rintro ⟨hinj,hadj⟩ f ⟨⟨i,j⟩,_,rfl⟩
      constructor
      · by_cases he : i=j
        · simpa [Pattern.pairClause,he] using denotes_top R b
        · simpa [Pattern.pairClause,he,Denotes] using (fun h => he (hinj h) :
            ¬ b (fresh k H.size i)=b (fresh k H.size j))
      · by_cases he : H.adj i j=true
        · simpa [Pattern.pairClause,he] using (denotes_edgePlus R a b hb alt _ _).mpr (hadj i j he)
        · simpa [Pattern.pairClause,he] using denotes_top R b
  constructor
  · rintro ⟨b,hb,hF⟩
    obtain ⟨hi,hj⟩ := (hbody b hb).mp hF
    exact ⟨fun i => b (fresh k H.size i),hi,hj⟩
  · rintro ⟨f,hf,he⟩
    let b (i : Fin (k+H.size)) : V :=
      if h : i.1 < H.size then f ⟨i.1,h⟩ else a ⟨i.1-H.size,by omega⟩
    have hfirst (i : Fin H.size) : b (fresh k H.size i)=f i := by
      simp only [b,fresh,dite_eq_left i.2]
    have hlast (i : Fin k) : b (shift k H.size i)=a i := by
      have hh : ¬ H.size+i.1<H.size := by omega
      simp [b,shift,hh]
    refine ⟨b,hlast,(hbody b hlast).mpr ⟨?_,?_⟩⟩
    · intro i j hij; change b (fresh k H.size i)=b (fresh k H.size j) at hij
      rw [hfirst,hfirst] at hij; exact hf hij
    · intro i j hij; rw [hfirst,hfirst]; exact he i j hij

def EmptyAssignment {V : Type*} : Fin 0 → V := fun i => Fin.elim0 i

def FamilySaturated {V : Type*} (R : V → V → Prop) (F : List Pattern) : Prop :=
  (∀ H ∈ F, ¬CopyOf R H) ∧
  ∀ u v, u≠v → ¬R u v →
    ∃ H ∈ F, CopyOf (fun x y => R x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) H

def satSentence (F : List Pattern) : Formula 0 :=
  .and (.allList (F.map fun H => .neg (H.copyFormula none)))
    (.all (.all (.imp (.and (.neg (.equ 1 0)) (.neg (.edge 1 0)))
      (.anyList (F.map fun H => H.copyFormula (some (1,0)))))))

theorem denotes_saturation {V : Type*} (R : V → V → Prop) (F : List Pattern) :
    Denotes R (satSentence F) EmptyAssignment ↔ FamilySaturated R F := by
  classical
  have h0 : RPlus R (EmptyAssignment : Fin 0 → V) none = R := by
    funext x y
    simp [RPlus]
  have hfirst (u v : V) :
      Fin.cases v (fun i => Fin.cases u EmptyAssignment i) (1 : Fin 2)=u := rfl
  have hh (u v : V) :
      RPlus R (fun i : Fin 2 => Fin.cases v (fun i => Fin.cases u EmptyAssignment i) i) (some (1,0)) =
        (fun x y => R x y ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u)) := rfl
  simp [satSentence,FamilySaturated,Denotes,denotes_allList,denotes_anyList,denotes_all,denotes_imp,
    denotes_copy, List.mem_map, h0, hfirst,hh]

end FiniteFO

namespace FiniteFO

structure Region (V : Type*) where
  size : ℕ
  embed : Fin size ↪ V

def Apart {V : Type*} (R : V → V → Prop) (C D : Region V) : Prop :=
  ∀ x y, C.embed x ≠ D.embed y ∧ ¬R (C.embed x) (D.embed y) ∧ ¬R (D.embed y) (C.embed x)

theorem Apart.symm {V : Type*} {R : V → V → Prop} {C D : Region V} (h : Apart R C D) : Apart R D C :=
  fun x y => ⟨(h y x).1.symm,(h y x).2.2,(h y x).2.1⟩

noncomputable def annotated {V : Type*} {k : ℕ} (R : V → V → Prop)
    (a : Fin k → V) (C : Region V) : Component k := by
  classical
  exact ⟨C.size,fun x y => decide (R (C.embed x) (C.embed y)),
    fun j x => decide (C.embed x = a j)⟩

theorem annotated_pick {V : Type*} {k : ℕ} (R : V → V → Prop)
    (a : Fin k → V) (C : Region V) (x : Fin C.size) :
    annotated R (Fin.cases (C.embed x) a) C = (annotated R a C).extend (some x) := by
  classical
  unfold annotated Component.extend
  congr 1
  funext j y
  refine Fin.cases ?_ (fun _ => rfl) j
  change decide (C.embed y = C.embed x) = decide (some x = some y)
  by_cases he : x=y
  · subst y; simp
  · have hh : C.embed y ≠ C.embed x := fun h => he (C.embed.injective h).symm
    simp [he,hh]

theorem annotated_other {V : Type*} {k : ℕ} (R : V → V → Prop)
    (a : Fin k → V) (C D : Region V) (x : Fin C.size) (h : Apart R C D) :
    annotated R (Fin.cases (C.embed x) a) D = (annotated R a D).extend none := by
  classical
  unfold annotated Component.extend
  congr 1
  funext j y
  refine Fin.cases ?_ (fun _ => rfl) j
  change decide (D.embed y = C.embed x) = decide (none = some y)
  have he := (h x y).1.symm
  simp [he]

private theorem pairwise_or {α : Type*} {P : α → α → Prop} {xs : List α}
    (h : xs.Pairwise P) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    P a b ∨ P b a := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hax | hAt
    · rcases List.mem_cons.mp hb with hbx | hBt
      · exact (hne (hax.trans hbx.symm)).elim
      · exact .inl (hax.symm ▸ hx b hBt)
    · rcases List.mem_cons.mp hb with hbx | hBt
      · exact .inr (hbx.symm ▸ hx a hAt)
      · exact ih hxs hAt hBt

private theorem map_split_at {α β : Type*} {f : α → β} {G : List α} {L R : List β} {b : β}
    (h : G.map f=L++b::R) :
    ∃ (A B : List α) (a : α), G=A++a::B ∧ A.map f=L ∧ f a=b ∧ B.map f=R := by
  induction L generalizing G with
  | nil =>
    cases G with
    | nil => simp at h
    | cons a B =>
      have hh := List.cons.inj (show f a::B.map f=b::R from h)
      exact ⟨[],B,a,rfl,rfl,hh.1,hh.2⟩
  | cons l L ih =>
    cases G with
    | nil => simp at h
    | cons x G =>
      have hh := List.cons.inj (show f x::G.map f=l::(L++b::R) from h)
      obtain ⟨A,B,a,hG,hA,hab,hB⟩ := ih hh.2
      exact ⟨x::A,B,a,by simp [hG],by simp [hA,hh.1],hab,hB⟩

theorem component_semantics {V : Type*} {k : ℕ} (R : V → V → Prop) (F : Formula k)
    (a : Fin k → V) (G : List (Region V)) (hpart : G.Pairwise (Apart R))
    (hcover : ∀ v : V, ∃ C ∈ G, ∃ x : Fin C.size, C.embed x=v) :
    Evaluates F (G.map (annotated R a)) ↔ Denotes R F a := by
  classical
  induction F with
  | equ i j =>
    constructor
    · rintro ⟨C,hC,x,hi,hj⟩
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      exact (of_decide_eq_true hi).symm.trans (of_decide_eq_true hj)
    · intro he
      obtain ⟨D,hD,x,hx⟩ := hcover (a i)
      exact ⟨annotated R a D,List.mem_map.mpr ⟨D,hD,rfl⟩,x,decide_eq_true hx,
        decide_eq_true (hx.trans he)⟩
  | edge i j =>
    constructor
    · rintro ⟨C,hC,x,y,hi,hj,hed⟩
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hC
      have hR : R (D.embed x) (D.embed y) := of_decide_eq_true hed
      rwa [of_decide_eq_true hi,of_decide_eq_true hj] at hR
    · intro hed
      obtain ⟨D,hD,x,hx⟩ := hcover (a i)
      obtain ⟨E,hE,y,hy⟩ := hcover (a j)
      have hd : D=E := by
        by_contra hne
        have hR : R (D.embed x) (E.embed y) := by rwa [hx,hy]
        rcases pairwise_or hpart hD hE hne with hh | hh
        · exact (hh x y).2.1 hR
        · exact (hh y x).2.2 hR
      subst E
      refine ⟨annotated R a D,List.mem_map.mpr ⟨D,hD,rfl⟩,x,y,decide_eq_true hx,decide_eq_true hy,
        decide_eq_true ?_⟩
      rwa [hx,hy]
  | neg F ih =>
    exact not_congr (ih a)
  | and F K ihF ihK =>
    exact and_congr (ihF a) (ihK a)
  | ex F ih =>
    have piece (L R' : List (Region V)) (C : Region V) (hG : G=L++C::R') (x : Fin C.size) :
        (G.map (annotated R (Fin.cases (C.embed x) a))) =
          ((L.map (annotated R a)).map (fun D => D.extend none)) ++
          (annotated R a C).extend (some x)::((R'.map (annotated R a)).map (fun D => D.extend none)) := by
      have hpair := hG ▸ hpart
      have hl (D : Region V) (hD : D ∈ L) : Apart R C D :=
        Apart.symm ((List.pairwise_append.mp hpair).2.2 D hD C List.mem_cons_self)
      have hr (D : Region V) (hD : D ∈ R') : Apart R C D :=
        (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 D hD
      have map_eq (W : List (Region V)) (h : ∀ D ∈ W, Apart R C D) :
          W.map (annotated R (Fin.cases (C.embed x) a)) =
          (W.map (annotated R a)).map (fun D => D.extend none) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro D hD
        exact annotated_other R a C D x (h D hD)
      simp only [hG,List.map_append,List.map_cons,annotated_pick,map_eq L hl,map_eq R' hr]
    constructor
    · rintro ⟨C₀,C₁,D,x,hG,hEval⟩
      obtain ⟨A,B,C,hG',hA,hC,hB⟩ := map_split_at hG
      subst D; subst C₀; subst C₁
      change ∃ v, Denotes R F (Fin.cases v a)
      refine ⟨C.embed x,(ih _).mp ?_⟩
      rw [piece A B C hG' x]
      exact hEval
    · rintro ⟨v,hv⟩
      obtain ⟨C,hC,x,hx⟩ := hcover v
      obtain ⟨L,R',hG⟩ := List.append_of_mem hC
      refine ⟨L.map (annotated R a),R'.map (annotated R a),annotated R a C,x,?_ ,?_⟩
      · rw [hG,List.map_append,List.map_cons]
      · rw [← piece L R' C hG x,hx]
        exact (ih _).mpr hv

end FiniteFO

namespace FiniteFO

open SparseProfiles

abbrev UnionVertex (G : List ConnectedGraph) := Σ i : Fin G.length, Fin (G.get i).size

def UnionAdj (G : List ConnectedGraph) (x y : UnionVertex G) : Prop :=
  ∃ h : x.1=y.1, (G.get x.1).adj x.2 (cast (congrArg (fun i => Fin (G.get i).size) h.symm) y.2)=true

def regionAt (G : List ConnectedGraph) (i : Fin G.length) : Region (UnionVertex G) :=
  ⟨(G.get i).size,⟨fun x => ⟨i,x⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩⟩

@[simp] theorem union_same {G : List ConnectedGraph} (i : Fin G.length) (x y : Fin (G.get i).size) :
    UnionAdj G ⟨i,x⟩ ⟨i,y⟩ ↔ (G.get i).adj x y=true := by
  constructor
  · rintro ⟨_,h'⟩
    exact h'
  · intro h
    exact ⟨rfl,h⟩

theorem union_apart {G : List ConnectedGraph} {i j : Fin G.length} (h : i ≠ j) :
    Apart (UnionAdj G) (regionAt G i) (regionAt G j) := by
  intro x y
  refine ⟨?_,?_,?_⟩
  · intro hh
    exact h (congrArg Sigma.fst hh)
  · rintro ⟨hh,_⟩
    exact h hh
  · rintro ⟨hh,_⟩
    exact h hh.symm

theorem annotated_union (G : List ConnectedGraph) (i : Fin G.length) :
    annotated (UnionAdj G) EmptyAssignment (regionAt G i) = (G.get i).component := by
  classical
  unfold annotated ConnectedGraph.component
  congr 1
  · funext x y
    change decide (UnionAdj G ⟨i,x⟩ ⟨i,y⟩) = (G.get i).adj x y
    rw [show UnionAdj G ⟨i,x⟩ ⟨i,y⟩ = ((G.get i).adj x y=true) from propext (union_same i x y)]
    exact Bool.decide_eq_true
  · funext j
    exact Fin.elim0 j

theorem evaluate_union_iff (G : List ConnectedGraph) (F : Formula 0) :
    Evaluates F (G.map ConnectedGraph.component) ↔ Denotes (UnionAdj G) F EmptyAssignment := by
  classical
  let regions := List.ofFn (regionAt G)
  have hpart : regions.Pairwise (Apart (UnionAdj G)) := by
    apply List.pairwise_ofFn.mpr
    intro i j h
    exact union_apart h.ne
  have hcover (v : UnionVertex G) : ∃ C ∈ regions, ∃ x : Fin C.size, C.embed x=v := by
    obtain ⟨i,x⟩ := v
    exact ⟨regionAt G i,List.mem_ofFn.mpr ⟨i,rfl⟩,x,rfl⟩
  have he : regions.map (annotated (UnionAdj G) EmptyAssignment) = G.map ConnectedGraph.component := by
    unfold regions
    rw [List.map_ofFn]
    have hf : (fun i => annotated (UnionAdj G) EmptyAssignment (regionAt G i)) =
        (fun i => (G.get i).component) := funext (annotated_union G)
    rw [show (annotated (UnionAdj G) EmptyAssignment ∘ regionAt G) =
      (fun i => (G.get i).component) from hf]
    rw [show (fun i : Fin G.length => (G.get i).component) = ConnectedGraph.component ∘ G.get from rfl,
      ← List.map_ofFn, List.ofFn_get]
  rw [← he]
  exact component_semantics _ F _ _ hpart hcover

theorem union_saturates (G : List ConnectedGraph) (F : List Pattern) :
    Evaluates (satSentence F) (G.map ConnectedGraph.component) ↔ FamilySaturated (UnionAdj G) F :=
  (evaluate_union_iff G _).trans (denotes_saturation _ _)

theorem ordinary_FO_sparse_periodicity (F : Formula 0) :
    ∃ (M N B : ℕ), 0 < M ∧ ∀ c : Fin M,
      let v := ConnectedGraph.size
      let e := ConnectedGraph.edges
      let A := fun L : List ConnectedGraph => Denotes (UnionAdj L) F EmptyAssignment
      (∀ L, A L → N ≤ vCount v L → vCount v L % M=c.1 → vCount v L≤vCount e L+B) ∨
      ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N, n % M=c.1 →
        ∃ L, A L ∧ vCount v L=n ∧
          (r:ℤ)*(vCount e L : ℤ)-((r:ℤ)-1)*n=z ∧ vCount e L+B<n ∧
          ∀ L', A L' → vCount v L'=n → vCount e L≤vCount e L' := by
  simpa only [evaluate_union_iff] using graph_sparse_periodicity F

theorem finite_family_saturation_periodicity (F : List Pattern) :
    ∃ (M N B : ℕ), 0 < M ∧ ∀ c : Fin M,
      let v := ConnectedGraph.size
      let e := ConnectedGraph.edges
      let A := fun L : List ConnectedGraph => FamilySaturated (UnionAdj L) F
      (∀ L, A L → N ≤ vCount v L → vCount v L % M=c.1 → vCount v L≤vCount e L+B) ∨
      ∃ (r : ℕ) (z : ℤ), 0 < r ∧ ∀ n ≥ N, n % M=c.1 →
        ∃ L, A L ∧ vCount v L=n ∧
          (r:ℤ)*(vCount e L : ℤ)-((r:ℤ)-1)*n=z ∧ vCount e L+B<n ∧
          ∀ L', A L' → vCount v L'=n → vCount e L≤vCount e L' := by
  simpa only [union_saturates] using graph_sparse_periodicity (satSentence F)

end FiniteFO
