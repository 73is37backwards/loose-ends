module

public import problems.fo_sparse_graph_minima.lean.profiles

/-! Finite first-order formulas and recursive observational colours for disjoint components. -/

@[expose] public section

open scoped BigOperators

namespace FiniteFO

structure Component (k : ℕ) where
  size : ℕ
  adj : Fin size → Fin size → Bool
  mark : Fin k → Fin size → Bool

def Component.extend {k : ℕ} (C : Component k) (v : Option (Fin C.size)) : Component (k+1) :=
  ⟨C.size,C.adj, Fin.cases (fun x => decide (v = some x)) C.mark⟩

abbrev Atom (k : ℕ) := (Fin k → Fin k → Bool) × (Fin k → Fin k → Bool)

noncomputable def atom {k : ℕ} (C : Component k) : Atom k := by
  classical
  exact (fun i j => decide (∃ x : Fin C.size, C.mark i x = true ∧ C.mark j x = true),
    fun i j => decide (∃ x y : Fin C.size, C.mark i x = true ∧ C.mark j y = true ∧ C.adj x y = true))

def Obs : ℕ → ℕ → Type
  | 0,k => Atom k
  | q+1,k => Atom k × Obs q (k+1) × Finset (Obs q (k+1))

noncomputable def obsDecEq : ∀ q k, DecidableEq (Obs q k)
  | 0,k => inferInstanceAs (DecidableEq (Atom k))
  | q+1,k => by
      letI := obsDecEq q (k+1)
      exact inferInstanceAs (DecidableEq (Atom k × Obs q (k+1) × Finset (Obs q (k+1))))

noncomputable instance (q k : ℕ) : DecidableEq (Obs q k) := obsDecEq q k

@[instance_reducible] noncomputable def obsFinite : ∀ q k, Fintype (Obs q k)
  | 0,k => inferInstanceAs (Fintype (Atom k))
  | q+1,k => by
      letI := obsFinite q (k+1)
      exact inferInstanceAs (Fintype (Atom k × Obs q (k+1) × Finset (Obs q (k+1))))

noncomputable instance (q k : ℕ) : Fintype (Obs q k) := obsFinite q k

noncomputable def colour : (q : ℕ) → {k : ℕ} → Component k → Obs q k
  | 0,_,C => atom C
  | q+1,_,C => (atom C, colour q (C.extend none),
      Finset.univ.image fun x : Fin C.size => colour q (C.extend (some x)))

def obsAtom : (q k : ℕ) → Obs q k → Atom k
  | 0,_,o => o
  | _+1,_,o => o.1

def obsEmpty {q k : ℕ} (o : Obs (q+1) k) : Obs q (k+1) := o.2.1
def obsChoices {q k : ℕ} (o : Obs (q+1) k) : Finset (Obs q (k+1)) := o.2.2

@[simp] theorem obsAtom_colour (q : ℕ) {k : ℕ} (C : Component k) :
    obsAtom q k (colour q C) = atom C := by cases q <;> rfl

@[simp] theorem obsEmpty_colour (q : ℕ) {k : ℕ} (C : Component k) :
    obsEmpty (colour (q+1) C) = colour q (C.extend none) := rfl

@[simp] theorem mem_obsChoices_colour (q : ℕ) {k : ℕ} (C : Component k) (o : Obs q (k+1)) :
    o ∈ obsChoices (colour (q+1) C) ↔ ∃ x : Fin C.size, colour q (C.extend (some x))=o := by
  classical
  change _ ∈ Finset.univ.image (fun x : Fin C.size => colour q (C.extend (some x))) ↔ _
  simp

inductive Formula : ℕ → Type
  | equ {k} (i j : Fin k) : Formula k
  | edge {k} (i j : Fin k) : Formula k
  | neg {k} : Formula k → Formula k
  | and {k} : Formula k → Formula k → Formula k
  | ex {k} : Formula (k+1) → Formula k

def Formula.rank : {k : ℕ} → Formula k → ℕ
  | _, .equ .. => 0
  | _, .edge .. => 0
  | _, .neg F => F.rank
  | _, .and F G => max F.rank G.rank
  | _, .ex F => F.rank+1

def Evaluates : {k : ℕ} → Formula k → List (Component k) → Prop
  | _, .equ i j, G => ∃ C ∈ G, ∃ x : Fin C.size, C.mark i x = true ∧ C.mark j x = true
  | _, .edge i j, G => ∃ C ∈ G, ∃ x y : Fin C.size,
      C.mark i x = true ∧ C.mark j y = true ∧ C.adj x y = true
  | _, .neg F, G => ¬ Evaluates F G
  | _, .and F H, G => Evaluates F G ∧ Evaluates H G
  | k, .ex F, G => ∃ (L R : List (Component k)) (C : Component k) (x : Fin C.size),
      G = L ++ C::R ∧ Evaluates F ((L.map (fun D => D.extend none)) ++
        C.extend (some x)::(R.map (fun D => D.extend none)))

end FiniteFO

namespace FiniteFO

open SparseProfiles

def Agrees {k : ℕ} (q : ℕ) (G H : List (Component k)) :=
  ∀ c, profile (q+1) (colour q) G c = profile (q+1) (colour q) H c

theorem extension_of_agree {q k : ℕ} {G G' H : List (Component k)} {a : Component k}
    (x : Fin a.size) (h : Agrees (q+1) (G++a::G') H) :
    ∃ (L R : List (Component k)) (b : Component k) (y : Fin b.size),
      H=L++b::R ∧
      Agrees q ((G.map (fun D => D.extend none)) ++ a.extend (some x)::(G'.map (fun D => D.extend none)))
        ((L.map (fun D => D.extend none)) ++ b.extend (some y)::(R.map (fun D => D.extend none))) := by
  classical
  let c := colour (q+1) a
  have ha : a ∈ G++a::G' := by simp
  have hcount : 0 < nColor (colour (q+1)) (G++a::G') c :=
    List.countP_pos_iff.mpr ⟨a,ha,by simp [c]⟩
  have hc := h c
  have hH : 0 < nColor (colour (q+1)) H c := by
    change min (q+2) _ = min (q+2) _ at hc
    omega
  obtain ⟨b,hb,hb'⟩ := List.countP_pos_iff.mp hH
  have hB : colour (q+1) a = colour (q+1) b := (of_decide_eq_true hb').symm
  obtain ⟨L,R,rfl⟩ := List.append_of_mem hb
  have hs : colour q (a.extend (some x)) ∈ obsChoices (colour (q+1) b) := by
    rw [← hB, mem_obsChoices_colour]
    exact ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (mem_obsChoices_colour q b _).mp hs
  have hrest := mode_remove (q+1) (colour (q+1)) hB h
  have hm := mode_map (q+1) (colour (q+1)) (obsEmpty (q:=q) (k:=k)) hrest
  refine ⟨L,R,b,y,rfl,fun z => ?_⟩
  let p (D : Component k) : Bool := decide (colour q (D.extend none)=z)
  let t (E : Component (k+1)) : Bool := decide (colour q E=z)
  have hcmap (W : List (Component k)) :
      nColor (colour q) (W.map (fun D => D.extend none)) z = W.countP p := by
    unfold nColor
    rw [List.countP_map]
    apply List.countP_congr
    intro D _
    simp [p]
  have hcobs (W : List (Component k)) :
      nColor (fun D => obsEmpty (colour (q+1) D)) W z = W.countP p := by
    unfold nColor
    apply List.countP_congr
    intro D _
    change decide (obsEmpty (colour (q+1) D) = z) = true ↔ decide (colour q (D.extend none)=z)=true
    constructor <;> intro H
    · exact decide_eq_true (by simpa only [obsEmpty_colour] using of_decide_eq_true H)
    · exact decide_eq_true (by simpa only [obsEmpty_colour] using of_decide_eq_true H)
  have hz := hm z
  unfold profile at hz ⊢
  rw [hcobs,hcobs,List.countP_append,List.countP_append] at hz
  have hh (A B : List (Component k)) (C : Component (k+1)) :
      nColor (colour q) ((A.map (fun D => D.extend none)) ++ C::(B.map (fun D => D.extend none))) z =
        A.countP p + (B.countP p + if t C then 1 else 0) := by
    change List.countP t _ = _
    rw [List.countP_append,List.countP_cons]
    change nColor (colour q) (A.map (fun D => D.extend none)) z +
      (nColor (colour q) (B.map (fun D => D.extend none)) z + if t C then 1 else 0) = _
    rw [hcmap,hcmap]
  rw [hh,hh]
  have ht : t (a.extend (some x))=t (b.extend (some y)) := by simp [t,hy]
  rw [ht]
  omega

theorem samePred {k q : ℕ} {G H : List (Component k)}
    (h : Agrees q G H) (p : Obs q k → Bool) :
    (∃ C ∈ G, p (colour q C) = true) ↔ (∃ C ∈ H, p (colour q C) = true) := by
  have ha := min_count_pred (q+1) (colour q) G p
  have hb := min_count_pred (q+1) (colour q) H p
  unfold Agrees at h
  simp_rw [h] at ha
  have he := ha.trans hb.symm
  rw [← List.countP_pos_iff, ← List.countP_pos_iff]
  omega

theorem formula_agrees {k : ℕ} (F : Formula k) :
    ∀ (q : ℕ) (G H : List (Component k)), F.rank ≤ q → Agrees q G H →
      (Evaluates F G ↔ Evaluates F H) := by
  classical
  induction F with
  | equ i j =>
    intro q G H _ h
    simpa [Evaluates,atom] using samePred h (fun o => (obsAtom q _ o).1 i j)
  | edge i j =>
    intro q G H _ h
    simpa [Evaluates,atom] using samePred h (fun o => (obsAtom q _ o).2 i j)
  | neg F ih =>
    intro q G H hq h
    exact not_congr (ih q G H hq h)
  | and F K ihF ihK =>
    intro q G H hq h
    change max _ _ ≤ q at hq
    exact and_congr (ihF q G H ((le_max_left _ _).trans hq) h)
      (ihK q G H ((le_max_right _ _).trans hq) h)
  | ex F ih =>
    intro q G H hq h
    cases q with
    | zero => change F.rank+1 ≤ 0 at hq; omega
    | succ q =>
      have hr : F.rank ≤ q := by change F.rank+1 ≤ q+1 at hq; omega
      have one (G H) (h : Agrees (q+1) G H) :
          Evaluates (.ex F) G → Evaluates (.ex F) H := by
        rintro ⟨A,B,a,x,rfl,he⟩
        obtain ⟨L,R,b,y,hH,hAB⟩ := extension_of_agree x h
        exact ⟨L,R,b,y,hH,(ih q _ _ hr hAB).mp he⟩
      exact ⟨one G H h, one H G (fun c => (h c).symm)⟩

end FiniteFO
