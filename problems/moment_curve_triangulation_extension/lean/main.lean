module

public import Lean

/-!
# Greatest persistent subgraph and row sweep

The order-only part of the quadratic extension algorithm. Edges are oriented
by their increasing ranks. This file does not formalize the geometric
correspondence or the machine cost of array operations.
-/

@[expose] public section

namespace MomentCurve3

abbrev Graph := Nat → Nat → Prop

def Subgraph (G H : Graph) : Prop := ∀ i j, G i j → H i j

def Path (G : Graph) : Prop := ∀ i, G i (i+1)

def XProperty (G : Graph) : Prop :=
  ∀ a b c d, a<b → b<c → c<d → G a c → G b d → G a d

def BarProperty (G : Graph) : Prop :=
  ∀ a d, a+1<d → G a d → ∃ x, a<x ∧ x<d ∧ G a x ∧ G x d

def Persistent (G : Graph) : Prop := Path G ∧ XProperty G ∧ BarProperty G

/-- The non-piercing edge graph induced by specified triangles. -/
def Allowed (F : Nat → Nat → Nat → Prop) (i j : Nat) : Prop :=
  ¬ ∃ a b c, F a b c ∧ a<i ∧ i<b ∧ b<j ∧ j<c

theorem allowed_path (F : Nat → Nat → Nat → Prop) : Path (Allowed F) := by
  intro i
  rintro ⟨a,b,c,hF,h1,h2,h3,h4⟩
  omega

theorem allowed_x (F : Nat → Nat → Nat → Prop) : XProperty (Allowed F) := by
  intro i j k l ij jk kl h1 h2
  rintro ⟨a,b,c,hF,ha,hb,hc,hd⟩
  by_cases hk : b<k
  · exact h1 ⟨a,b,c,hF,ha,hb,hk,by omega⟩
  · exact h2 ⟨a,b,c,hF,by omega,by omega,hc,hd⟩

/-- The inductive interval-triangulability closure. No X assumption in the definition. -/
inductive Support (G : Graph) : Nat → Nat → Prop
  | adjacent (i : Nat) : G i (i+1) → Support G i (i+1)
  | join {i k j : Nat} :
      i<k → k<j → G i j → Support G i k → Support G k j → Support G i j

theorem Support.lt {G : Graph} {i j : Nat} (h : Support G i j) : i<j := by
  cases h with
  | adjacent i hi => omega
  | join h1 h2 hg ha hb => omega

theorem Support.allowed {G : Graph} : Subgraph (Support G) G := by
  intro i j h
  cases h with
  | adjacent i hi => exact hi
  | join h1 h2 hg ha hb => exact hg

theorem Support.bar {G : Graph} : BarProperty (Support G) := by
  intro i j gap h
  cases h with
  | adjacent i hi => omega
  | @join i k j h1 h2 hg ha hb => exact ⟨k,h1,h2,ha,hb⟩

/-- The maximal Bar subgraph inherits the X rule from the original graph. -/
theorem support_x {G : Graph} (hX : XProperty G)
    (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d)
    (h1 : Support G a c) (h2 : Support G b d) : Support G a d := by
  obtain ⟨x,ax,xc,hax,hxc⟩ := Support.bar a c (by omega) h1
  have had : G a d := hX a b c d ab bc cd (Support.allowed a c h1) (Support.allowed b d h2)
  rcases Nat.lt_trichotomy x b with xb|xeq|bx
  · have hxd := support_x hX x b c d xb bc cd hxc h2
    exact .join ax (by omega) had hax hxd
  · subst x
    exact .join ab (by omega) had hax h2
  · exact support_x hX a b x d ab bx (by omega) hax h2
termination_by (c-a)+(d-b)
decreasing_by all_goals omega

theorem support_contains {G H : Graph} (hSub : Subgraph H G) (hBar : BarProperty H)
    (i j : Nat) (ij : i<j) (h : H i j) : Support G i j := by
  by_cases gap : i+1<j
  · obtain ⟨k,h1,h2,l,r⟩ := hBar i j gap h
    exact .join h1 h2 (hSub i j h) (support_contains hSub hBar i k h1 l)
      (support_contains hSub hBar k j h2 r)
  · have e : j=i+1 := by omega
    subst j
    exact .adjacent i (hSub i (i+1) h)
termination_by j-i
decreasing_by all_goals omega

theorem greatest_persistent_subgraph {G : Graph} (hP : Path G) (hX : XProperty G) :
    Persistent (Support G) ∧ Subgraph (Support G) G ∧
      (∀ H, Persistent H → Subgraph H G →
        ∀ i j, i<j → H i j → Support G i j) := by
  refine ⟨⟨fun i => .adjacent i (hP i),support_x hX,Support.bar⟩,Support.allowed,?_⟩
  intro H hH sub i j hij hij'
  exact support_contains sub hH.2.2 i j hij hij'

private theorem advance_to_greatest {G : Graph} (hX : XProperty G)
    (i p j : Nat) (pj : p<j) (ip : Support G i p)
    (hmax : ∀ q, q<j → Support G i q → q≤p)
    (k : Nat) (ik : i<k) (kp : k≤p) (kj : Support G k j) : Support G p j := by
  by_cases eql : k=p
  · simpa only [eql] using kj
  have gap : k+1<j := by omega
  obtain ⟨q,kq,qj,hkq,hq⟩ := Support.bar k j gap kj
  have qp : q≤p := by
    by_cases qle : q≤p
    · exact qle
    · have pq : p<q := by omega
      have cross : Support G i q := support_x hX i k p q ik (by omega) pq ip hkq
      have upper := hmax q qj cross
      omega
  exact advance_to_greatest hX i p j pj ip hmax q (by omega) qp hq
termination_by p-k
decreasing_by omega

/-- A DP cell uses only the greatest already-supported root neighbor. -/
theorem support_test_at_greatest {G : Graph} (hX : XProperty G)
    {i p j : Nat} (pj : p<j) (ip : Support G i p)
    (hmax : ∀ q, q<j → Support G i q → q≤p) :
    Support G i j ↔ G i j ∧ Support G p j := by
  constructor
  · intro ij
    have ilt : i<p := ip.lt
    obtain ⟨k,ik,kj,l,r⟩ := Support.bar i j (by omega) ij
    exact ⟨Support.allowed i j ij,advance_to_greatest hX i p j pj ip hmax k ik (hmax k kj l) r⟩
  · rintro ⟨g,pj'⟩
    exact .join ip.lt pj g ip pj'


/-- The stateful decision loop for a row of the dense DP; lookup represents all
earlier (larger-left-endpoint) rows. One entry is emitted in each iteration. -/
def scanRow (allowed lookup : Nat → Nat → Bool) (i : Nat) :
    Nat → Nat → Nat → List (Nat × Bool)
  | _, _, 0 => []
  | j, p, fuel+1 =>
      let ok := allowed i j && lookup p j
      (j,ok) :: scanRow allowed lookup i (j+1) (if ok then j else p) fuel

theorem scanRow_length (allowed lookup : Nat → Nat → Bool) (i fuel j p : Nat) :
    (scanRow allowed lookup i j p fuel).length = fuel := by
  induction fuel generalizing j p with
  | zero => rfl
  | succ fuel ih =>
      simp only [scanRow, List.length_cons, ih]

theorem scanRow_correct {G : Graph} (hX : XProperty G)
    {allowed lookup : Nat → Nat → Bool} {i : Nat}
    (hAllowed : ∀ a b, allowed a b = true ↔ G a b)
    (hLookup : ∀ a b, i<a → (lookup a b = true ↔ Support G a b))
    (fuel j p : Nat) (pj : p<j) (ip : Support G i p)
    (hMax : ∀ q, q<j → Support G i q → q≤p) :
    ∀ t ∈ scanRow allowed lookup i j p fuel, t.2 = true ↔ Support G i t.1 := by
  induction fuel generalizing j p with
  | zero =>
      intro t ht
      cases ht
  | succ f ih =>
      let ok := allowed i j && lookup p j
      let p' := if ok then j else p
      have entry : ok = true ↔ Support G i j := by
        change (allowed i j && lookup p j) = true ↔ Support G i j
        rw [Bool.and_eq_true, hAllowed, hLookup p j ip.lt]
        exact (support_test_at_greatest hX pj ip hMax).symm
      have p'ok : Support G i p' := by
        by_cases c : ok = true
        · simpa only [p', ite_eq_left c] using entry.mp c
        · simpa only [p', ite_eq_right c] using ip
      have p'lt : p'<j+1 := by
        by_cases c : ok = true
        · simp only [p', ite_eq_left c]
          omega
        · simp only [p', ite_eq_right c]
          omega
      have max' : ∀ q, q<j+1 → Support G i q → q≤p' := by
        intro q hq h
        by_cases c : ok = true
        · simpa only [p', ite_eq_left c] using (show q≤j by omega)
        · suffices q≤p by simpa only [p', ite_eq_right c] using this
          by_cases qj : q<j
          · exact hMax q qj h
          · have eq : q=j := by omega
            subst q
            exact False.elim (c (entry.mpr h))
      intro t ht
      change t ∈ (j,ok) :: scanRow allowed lookup i (j+1) p' f at ht
      rcases List.mem_cons.mp ht with e|tail
      · subst t
        exact entry
      · exact ih (j+1) p' p'lt p'ok max' t tail

theorem scanRow_initial {G : Graph} (hP : Path G) (hX : XProperty G)
    {allowed lookup : Nat → Nat → Bool} {i fuel : Nat}
    (hAllowed : ∀ a b, allowed a b = true ↔ G a b)
    (hLookup : ∀ a b, i<a → (lookup a b = true ↔ Support G a b)) :
    ∀ t ∈ scanRow allowed lookup i (i+2) (i+1) fuel, t.2 = true ↔ Support G i t.1 :=
  scanRow_correct hX hAllowed hLookup fuel (i+2) (i+1) (by omega)
    (.adjacent i (hP i)) (by intro q qlt _; omega)

/-- On m vertices, the first row has m−2 nonconsecutive pairs; deleting its left
endpoint leaves exactly the rows for m−1 vertices. -/
def rowLengths : Nat → List Nat
  | 0 => []
  | m+1 => (m-1)::rowLengths m

def denseCells (m : Nat) : Nat := (rowLengths m).sum

theorem denseCells_step (n : Nat) :
    denseCells (n+1+2) = (n+1)+denseCells (n+2) := rfl

/-- Twice the cell count on n+2 vertices is n(n+1). The theorem only counts
iteration cells as in scanRow_length, not machine instructions. -/
theorem twice_denseCells (n : Nat) : 2 * denseCells (n+2) = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * denseCells (n+1+2) = (n+1)*(n+2)
    calc
      _ = 2*(n+1)+n*(n+1) := by rw [denseCells_step,Nat.mul_add,ih]
      _ = (n+1)*n+(n+1)*2 := by
        rw [Nat.mul_comm 2 (n+1), Nat.mul_comm n (n+1),Nat.add_comm]
      _ = _ := (Nat.mul_add (n+1) n 2).symm

/-- The maximal permitted graph gives a complete feasibility test for prespecified
forward edges. No geometric realization or imported triangulation theorem here. -/
theorem persistent_completion_iff {F : Nat → Nat → Nat → Prop} {R : Graph}
    (ordered : ∀ i j, R i j → i<j) :
    (∃ H, Persistent H ∧ Subgraph H (Allowed F) ∧ Subgraph R H) ↔
      Subgraph R (Support (Allowed F)) := by
  constructor
  · rintro ⟨H,hH,sub,req⟩ i j e
    exact support_contains sub hH.2.2 i j (ordered i j e) (req i j e)
  · intro sub
    have h := greatest_persistent_subgraph (allowed_path F) (allowed_x F)
    exact ⟨Support (Allowed F),h.1,h.2.1,sub⟩

end MomentCurve3

