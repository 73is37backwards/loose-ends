module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.EquivFin

/-! Evaluate finite frozen-core witnesses by kernel reflection. -/

@[expose] public section

/-! Kernel reflection for the finite frozen-core checks. A partial colouring is
a word in reverse bit order: appending the next colour is a left shift plus
one bit. At level p, only edges whose last assigned vertex is p−1 are tested. -/
namespace PiecewiseRamseyFinite

abbrev RawGraph := List (List Nat)

def edge (q : Nat) (e : List Nat) : Finset (Fin q) :=
  Finset.univ.filter (fun i => i.val ∈ e)

def graph (q : Nat) (E : RawGraph) : Finset (Finset (Fin q)) :=
  (E.map (edge q)).toFinset

def Proper {q : Nat} (H : Finset (Finset (Fin q))) (w : Fin q → Bool) : Prop :=
  ∀ E ∈ H, ∀ b : Bool, ∃ v ∈ E, w v ≠ b

def FrozenCore {q : Nat} (H : Finset (Finset (Fin q))) (w : Fin q → Bool)
    (core : Finset (Fin q)) : Prop :=
  core.Nonempty ∧ ∀ v ∈ core, ∃ E∈H, v∈E ∧ E⊆core ∧ ∀ u∈E.erase v, w u≠w v

@[simp] theorem mem_edge {q : Nat} {e : List Nat} {i : Fin q} :
    i∈edge q e ↔ i.val∈e := by simp [edge]

theorem edge_mem_graph (q : Nat) {E : RawGraph} {e : List Nat} (h : e∈E) :
    edge q e ∈ graph q E := by
  rw [graph,List.mem_toFinset,List.mem_map]
  exact ⟨e,h,rfl⟩

def prefixBit (p code i : Nat) : Bool := code.testBit (p-1-i)

def pushBit (code : Nat) (b : Bool) : Nat := if b then 2*code+1 else 2*code

theorem push_half (code : Nat) (b : Bool) : pushBit code b / 2 = code := by
  cases b with
  | false => simp [pushBit]
  | true => simp [pushBit]; omega

theorem prefixBit_old (p code i : Nat) (h : i < p) (b : Bool) :
    prefixBit (p+1) (pushBit code b) i = prefixBit p code i := by
  unfold prefixBit
  rw [show p+1-1-i = (p-1-i)+1 by omega, Nat.testBit_succ, push_half]

theorem prefixBit_new (p code : Nat) (b : Bool) :
    prefixBit (p+1) (pushBit code b) p = b := by
  unfold prefixBit
  rw [show p+1-1-p=0 by omega, Nat.testBit_zero]
  cases b <;> simp [pushBit]

def Agrees {q : Nat} (p code : Nat) (w : Fin q → Bool) : Prop :=
  ∀ i : Fin q, i.val < p → prefixBit p code i.val = w i

theorem agrees_next {q p code : Nat} {w : Fin q → Bool} (hp : p < q)
    (h : Agrees p code w) :
    Agrees (p+1) (pushBit code (w ⟨p,hp⟩)) w := by
  intro i hi
  by_cases a : i.val < p
  · rw [prefixBit_old _ _ _ a]
    exact h i a
  · have j : i = (⟨p,hp⟩ : Fin q) := Fin.ext (by change i.val=p; omega)
    rw [j]
    exact prefixBit_new _ _ _

def stageOk (p code : Nat) (es : RawGraph) : Bool :=
  es.all (fun e =>
    !(e.all (fun v => prefixBit p code v == true)) &&
    !(e.all (fun v => prefixBit p code v == false)))

theorem stageOk_of_proper {q p code : Nat} {w : Fin q → Bool} {E es : RawGraph}
    (gp : ∀ e∈es, e∈E ∧ ∀ j∈e, j<p) (proper : Proper (graph q E) w)
    (h : Agrees p code w) : stageOk p code es = true := by
  apply List.all_eq_true.mpr
  intro e he
  have H (b : Bool) : (e.all (fun v => prefixBit p code v == b)) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨v,hv,hn⟩ := proper _ (edge_mem_graph q (gp e he).1) b
    have vr := mem_edge.mp hv
    have eb : prefixBit p code v.val = b := by
      simpa only [beq_iff_eq] using List.all_eq_true.mp ht v.val vr
    exact hn ((h v ((gp e he).2 v.val vr)).symm.trans eb)
  change (!(e.all (fun v => prefixBit p code v == true)) && !(e.all (fun v => prefixBit p code v == false))) = true
  rw [H true,H false]
  rfl

/-- A row of retained vertices survives exactly when it is opposite to the
other vertices of a hyperedge that is fully retained. -/
def blocked (q code : Nat) (E : RawGraph) (A : List Nat) (v : Nat) : Bool :=
  E.any (fun e => e.contains v &&
    e.all (fun u => A.contains u && (u == v || prefixBit q code u != prefixBit q code v)))

def peel (q code : Nat) (E : RawGraph) : Nat → List Nat → List Nat
  | 0, _ => []
  | k+1, A =>
    let B := A.filter (blocked q code E A)
    if B = A then A else peel q code E k B

theorem peel_spec (q code : Nat) (E : RawGraph) (k : Nat) (A : List Nat) :
    let S := peel q code E k A
    (∀ i∈S, i∈A) ∧ (∀ v∈S, blocked q code E S v = true) := by
  induction k generalizing A with
  | zero => simp [peel]
  | succ k ih =>
    let B := A.filter (blocked q code E A)
    change (∀ i∈(if B=A then A else peel q code E k B), i∈A) ∧
      (∀ v∈(if B=A then A else peel q code E k B),
        blocked q code E (if B=A then A else peel q code E k B) v = true)
    by_cases h : B=A
    · simp only [h, ite_true]
      constructor
      · exact fun _ hi => hi
      · intro v hv
        have hB : v∈B := h.symm ▸ hv
        exact (List.mem_filter.mp hB).2
    · simp only [h,ite_false]
      obtain ⟨sub,freeze⟩ := ih B
      exact ⟨fun i hi => (List.mem_filter.mp (sub i hi)).1,freeze⟩

def listNonempty {α : Type} : List α → Bool
  | [] => false
  | _::_ => true

def leaf (q code : Nat) (E : RawGraph) : Bool :=
  listNonempty (peel q code E (q+1) (List.range q))

theorem core_of_leaf {q code : Nat} {E : RawGraph} {w : Fin q → Bool}
    (h : Agrees q code w) (ok : leaf q code E = true) :
    ∃ B, FrozenCore (graph q E) w B := by
  let S := peel q code E (q+1) (List.range q)
  obtain ⟨sub,stable⟩ := peel_spec q code E (q+1) (List.range q)
  have bound (i : Nat) (hi : i∈S) : i<q := List.mem_range.mp (sub i hi)
  have hleaf : listNonempty S = true := ok
  have sn : (edge q S).Nonempty := by
    cases hs : S with
    | nil =>
      simp [hs,listNonempty] at hleaf
    | cons j js =>
      have hj : j∈S := by simp [hs]
      exact ⟨⟨j,bound j hj⟩,mem_edge.mpr (by simpa only [hs] using hj)⟩
  refine ⟨edge q S,sn,?_⟩
  intro v hv
  obtain ⟨e,he,hb⟩ := List.any_eq_true.mp (stable v.val (mem_edge.mp hv))
  obtain ⟨ev,rest⟩ := Bool.and_eq_true_iff.mp hb
  have each (u : Nat) (hu : u∈e) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp rest u hu)
  refine ⟨edge q e,edge_mem_graph q he,mem_edge.mpr (by simpa using ev),?_,?_⟩
  · intro j hj
    exact mem_edge.mpr (by simpa using (each j.val (mem_edge.mp hj)).1)
  · intro u hu
    obtain ⟨hne,hue⟩ := Finset.mem_erase.mp hu
    obtain a|a := Bool.or_eq_true_iff.mp (each u.val (mem_edge.mp hue)).2
    · exact (hne (Fin.ext (by simpa using a))).elim
    · have nr : prefixBit q code u.val ≠ prefixBit q code v.val := by simpa using a
      rwa [h u u.isLt,h v v.isLt] at nr

def groups (E : RawGraph) : Nat → Nat → List RawGraph
  | 0, _ => []
  | k+1,p =>
    (E.filter (fun e => e.all (fun i => decide (i < p+1)) && e.contains p)) ::
      groups E k (p+1)

def WellScheduled (q : Nat) (E : RawGraph) : List RawGraph → Nat → Prop
  | [],p => p=q
  | G::Gs,p => p<q ∧ (∀ e∈G, e∈E ∧ ∀ i∈e, i<p+1) ∧ WellScheduled q E Gs (p+1)

theorem well_groups (q : Nat) (E : RawGraph) (k p : Nat) (h : p+k=q) :
    WellScheduled q E (groups E k p) p := by
  induction k generalizing p with
  | zero => simpa [groups,WellScheduled] using h
  | succ k ih =>
    simp only [groups,WellScheduled]
    refine ⟨by omega,?_,ih (p+1) (by omega)⟩
    intro e he
    obtain ⟨he,hc⟩ := List.mem_filter.mp he
    exact ⟨he,fun i hi => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 _ hi)⟩

def scan (q : Nat) (E : RawGraph) : List RawGraph → Nat → Nat → Bool
  | [], _, code => leaf q code E
  | G::Gs, p, code =>
    (if stageOk (p+1) (pushBit code false) G then scan q E Gs (p+1) (pushBit code false) else true) &&
    (if stageOk (p+1) (pushBit code true) G then scan q E Gs (p+1) (pushBit code true) else true)

theorem scan_sound {q : Nat} {E : RawGraph} {w : Fin q → Bool}
    (H : Proper (graph q E) w) (Gs : List RawGraph) (p code : Nat)
    (sch : WellScheduled q E Gs p) (h : Agrees p code w) (ok : scan q E Gs p code = true) :
    ∃ S, FrozenCore (graph q E) w S := by
  induction Gs generalizing p code with
  | nil =>
    have eq : p=q := sch
    subst p
    exact core_of_leaf h ok
  | cons G Gs ih =>
    obtain ⟨hp,hG,hGs⟩ := sch
    let B : Bool := w ⟨p,hp⟩
    have next : Agrees (p+1) (pushBit code B) w := agrees_next hp h
    let Branch (b : Bool) :=
      if stageOk (p+1) (pushBit code b) G then scan q E Gs (p+1) (pushBit code b) else true
    have both : Branch false = true ∧ Branch true = true := Bool.and_eq_true_iff.mp ok
    have b : Branch B = true := by
      cases hB : B with
      | false => exact both.1
      | true => exact both.2
    have stage := stageOk_of_proper hG H next
    exact ih (p+1) (pushBit code B) hGs next (by simpa [Branch,stage] using b)

theorem proper_not {q : Nat} {H : Finset (Finset (Fin q))} {w : Fin q → Bool}
    (h : Proper H w) : Proper H (fun i => !w i) := by
  intro e he b
  obtain ⟨v,hv,hn⟩ := h e he (!b)
  refine ⟨v,hv,?_⟩
  simp only
  cases b <;> cases hv' : w v <;> simp_all

theorem core_of_not {q : Nat} {H : Finset (Finset (Fin q))} {w : Fin q → Bool}
    {S : Finset (Fin q)} (h : FrozenCore H (fun i => !w i) S) :
    FrozenCore H w S := by
  refine ⟨h.1,?_⟩
  intro v hv
  obtain ⟨e,he,ev,sub,opp⟩ := h.2 v hv
  exact ⟨e,he,ev,sub,fun u hu eq => opp u hu (congrArg Bool.not eq)⟩

def verified (q : Nat) (E : RawGraph) : Bool :=
  scan q E (groups E (q-1) 1) 1 0

theorem core_of_verified {q : Nat} (hq : 0<q) {E : RawGraph} (ok : verified q E = true)
    (w : Fin q → Bool) (h : Proper (graph q E) w) :
    ∃ S, FrozenCore (graph q E) w S := by
  let zero : Fin q := ⟨0,hq⟩
  have norm (u : Fin q → Bool) (hu : Proper (graph q E) u) (hz : u zero=false) :
      ∃ S, FrozenCore (graph q E) u S := by
    have agree : Agrees 1 0 u := by
      intro i hi
      have ei : i=zero := Fin.ext (by change i.val=0; omega)
      subst i
      simpa [prefixBit,zero] using hz.symm
    exact scan_sound hu (groups E (q-1) 1) 1 0 (well_groups q E _ _ (by omega)) agree ok
  cases hh : w zero
  · exact norm w h hh
  · obtain ⟨S,hs⟩ := norm (fun i => !w i) (proper_not h) (by simp [hh])
    exact ⟨S,core_of_not hs⟩

/-- All six linear arrangements of the three short arcs, rotated around the q-gon.
Having fixed the half-gap last, the three partial sums give all four vertices. -/
def patterns (q a b c : Nat) : RawGraph :=
  (List.range q).flatMap (fun x =>
    [(a,b),(a,c),(b,a),(b,c),(c,a),(c,b)].map fun (g,h) =>
      [x,(x+g)%q,(x+g+h)%q,(x+q/2)%q])


end PiecewiseRamseyFinite
