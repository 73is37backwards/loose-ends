module

public import problems.ddzs_transitive_saturation.lean.proper
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

/-! A saturated family below the maximum avoiding order for every pair of path sizes at least five. -/

@[expose] public section


namespace TransitiveSaturation

/-! Orders of paths count vertices. Every colour condition is imposed only
on increasing triples. Natural-valued maps outside their displayed domains
are harmless total representatives of finite sequences. -/

def Ordered (m : Nat) (f : Nat → Nat) := ∀ i j, i < j → j < m → f i < f j
def Bounded (m n : Nat) (f : Nat → Nat) := ∀ i, i < m → f i < n
def Pull (C : Coloring) (f : Nat → Nat) : Coloring := fun a b c => C (f a) (f b) (f c)

structure Path (m n : Nat) (C : Coloring) (col : Bool) (f : Nat → Nat) : Prop where
  inc : Ordered m f
  bnd : Bounded m n f
  edge : ∀ i, i+2 < m → C (f i) (f (i+1)) (f (i+2)) = col

def HasPath (m n : Nat) (C : Coloring) (col : Bool) := ∃ f, Path m n C col f
def Avoids (r b n : Nat) (C : Coloring) := ¬HasPath r n C true ∧ ¬HasPath b n C false
def Saturated (r b n : Nat) (C : Coloring) := Tr n C ∧ Avoids r b n C ∧
  ∀ g, g ≤ n → ∀ D, EmbedsAt n g C D → Tr (n+1) D → ¬Avoids r b (n+1) D

private theorem leMap {m : Nat} {f : Nat → Nat} (h : Ordered m f)
    {i j : Nat} (e : i ≤ j) (b : j < m) : f i ≤ f j := by
  rcases Nat.eq_or_lt_of_le e with eq|lt
  · rw [eq]
  · exact Nat.le_of_lt (h i j lt b)

private theorem pullTr {C : Coloring} {m n} {f : Nat → Nat}
    (T : Tr n C) (I : Ordered m f) (N : Bounded m n f) : Tr m (Pull C f) := by
  intro a b c d hab hbc hcd hd he
  exact T _ _ _ _ (I _ _ hab (by omega)) (I _ _ hbc (by omega)) (I _ _ hcd hd) (N d hd) he

private theorem mapPath {C : Coloring} {m n t} {f g : Nat → Nat} {c : Bool}
    (P : Path t m (Pull C f) c g) (I : Ordered m f) (N : Bounded m n f) :
    Path t n C c (fun i => f (g i)) where
  inc i j hij hj := I _ _ (P.inc i j hij hj) (P.bnd j hj)
  bnd i hi := N _ (P.bnd i hi)
  edge := P.edge

private theorem pullAvoid {C : Coloring} {r b m n} {f : Nat → Nat}
    (A : Avoids r b n C) (I : Ordered m f) (N : Bounded m n f) :
    Avoids r b m (Pull C f) :=
  ⟨fun ⟨_,P⟩ => A.1 ⟨_,mapPath P I N⟩, fun ⟨_,P⟩ => A.2 ⟨_,mapPath P I N⟩⟩

private theorem congPath {C D : Coloring} {t m n} {c : Bool} {v f : Nat → Nat}
    (P : Path t m C c v) (I : Ordered t f) (N : Bounded t n f)
    (E : ∀ i, i+2<t → D (f i) (f (i+1)) (f (i+2)) =
       C (v i) (v (i+1)) (v (i+2))) : Path t n D c f :=
  ⟨I, N, fun i h => (E i h).trans (P.edge i h)⟩

/-- Concatenation: AAB red, ABB blue. -/
def joinColor (s : Nat) (A B : Coloring) : Coloring := fun x y z =>
  if z < s then A x y z else if y < s then true else if x < s then false
  else B (x-s) (y-s) (z-s)

private theorem joinTr {s t : Nat} {A B : Coloring} (TA : Tr s A) (TB : Tr t B) :
    Tr (s+t) (joinColor s A B) := by
  intro a b c d hab hbc hcd hd he
  by_cases h : d < s
  · simpa [joinColor, h, show c<s by omega] using TA a b c d hab hbc hcd h
      (by simpa [joinColor,h, show c<s by omega] using he)
  · by_cases hc : c<s
    · have e : A a b c = true := by simpa [joinColor,h,hc] using he
      simp [joinColor,h,hc,show b<s by omega,e]
    · by_cases hb : b<s
      · simp [joinColor,h,hb,hc] at he
      · by_cases ha : a<s
        · have e : false = B (b-s) (c-s) (d-s) := by simpa [joinColor,h,hc,hb,ha] using he
          simp [joinColor,h,hc,hb,ha]
        · simpa [joinColor,h,hc,hb,ha] using
            TB (a-s) (b-s) (c-s) (d-s) (by omega) (by omega) (by omega) (by omega)
               (by simpa [joinColor,h,hc,hb,ha] using he)

private theorem joinAvoid {r b s t : Nat} {A B : Coloring}
    (_hr : 2 ≤ r) (_hb : 2 ≤ b) (FA : Avoids r (b+1) s A)
    (FB : Avoids (r+1) b t B) : Avoids (r+1) (b+1) (s+t) (joinColor s A B) := by
  constructor
  · rintro ⟨f,P⟩
    by_cases h : f 0 < s
    · have stays : ∀ i, i < r → f i < s := by
        intro i hi
        induction i with
        | zero => exact h
        | succ i IH =>
          have ha := IH (by omega)
          by_contra hb'
          have hc : ¬ f (i+2)<s := by have := P.inc (i+1) (i+2) (by omega) (by omega); omega
          have he := P.edge i (by omega)
          simp [joinColor,ha, hb',hc] at he
      exact FA.1 ⟨f, fun i j hi hj => P.inc i j hi (by omega), stays,
        fun i hi => by simpa [joinColor,stays (i+2) hi] using (P.edge i (by omega))⟩
    · have allB (i) (hi : i<r+1) : s ≤ f i := by
        have := leMap P.inc (i:=0) (j:=i) (by omega) hi; omega
      exact FB.1 ⟨_,congPath (f:=fun i => f i - s) P
        (fun i j hij hj => by have := allB i (by omega); have := P.inc i j hij hj; dsimp only; omega)
        (fun i hi => by have := allB i hi; have := P.bnd i hi; dsimp only; omega)
        (fun i hi => by simp [joinColor, Nat.not_lt.mpr (allB i (by omega)),
            Nat.not_lt.mpr (allB (i+1) (by omega)), Nat.not_lt.mpr (allB (i+2) hi)])⟩
  · rintro ⟨f,P⟩
    by_cases h : f b < s
    · have hA (i) (hi : i<b+1) : f i < s := by
        have := leMap P.inc (i:=i) (j:=b) (by omega) (by omega); omega
      exact FA.2 ⟨f, P.inc,hA,fun i hi => by simpa [joinColor,hA (i+2) hi] using P.edge i hi⟩
    · have stays (d) (hd : d < b) : s ≤ f (b-d) := by
        induction d with
        | zero => simp; omega
        | succ d IH =>
          have hh := IH (by omega)
          let i := b - (d+2)
          have e1 : i+1 = b-(d+1) := by dsimp [i]; omega
          have e2 : i+2 = b-d := by dsimp [i]; omega
          by_contra hh'
          have ha : f (i+1)<s := by rw [e1]; omega
          have he := P.edge i (by dsimp [i]; omega)
          simp [joinColor,ha, e2, Nat.not_lt.mpr hh] at he
      have allB (i) (hi : 0<i) (hj : i ≤ b) : s ≤ f i := by
        have ht := stays (b-i) (by omega); rwa [show b-(b-i)=i by omega] at ht
      refine FB.2 ⟨fun i => f (i+1)-s, ?_, ?_, ?_⟩
      · intro i j hij hj
        have := allB (i+1) (by omega) (by omega)
        have := P.inc (i+1) (j+1) (by omega) (by omega); dsimp only; omega
      · intro i hi; have := allB (i+1) (by omega) (by omega); have := P.bnd (i+1) (by omega); dsimp only; omega
      · intro i hi; have he := P.edge (i+1) (by omega)
        simpa [joinColor, Nat.not_lt.mpr (allB (i+1) (by omega) (by omega)),
          Nat.not_lt.mpr (allB (i+2) (by omega) (by omega)),
          Nat.not_lt.mpr (allB (i+3) (by omega) (by omega))] using he


/-! The interface principle: in an avoiding colouring the last vertex of
a red path of order r cannot be the first of a blue path of order b. -/
def snoc (f : Nat → Nat) (r z i : Nat) := if i<r then f i else z
def cons (z : Nat) (f : Nat → Nat) (i : Nat) := if i=0 then z else f (i-1)

private theorem snocOrd {f : Nat → Nat} {r z} (O : Ordered r f)
    (hz : ∀ i, i<r → f i<z) : Ordered (r+1) (snoc f r z) := by
  intro i j hi hj
  have hi' : i<r := by omega
  by_cases hj' : j<r
  · simpa [snoc,hi',hj'] using O i j hi hj'
  · simpa [snoc,hi',hj'] using hz i hi'
private theorem consOrd {f : Nat → Nat} {r z} (O : Ordered r f)
    (hz : ∀ i, i<r → z<f i) : Ordered (r+1) (cons z f) := by
  intro i j hi hj
  have hj' : j≠0 := by omega
  by_cases hi' : i=0
  · simpa [cons,hi',hj'] using hz (j-1) (by omega)
  · simpa [cons,hi',hj'] using O (i-1) (j-1) (by omega) (by omega)
private theorem snocBnd {f : Nat → Nat} {r z n} (N : Bounded r n f)
    (hz : z<n) : Bounded (r+1) n (snoc f r z) := by
  intro i hi; by_cases h : i<r
  · simpa [snoc,h] using N i h
  · simpa [snoc,h] using hz
private theorem consBnd {f : Nat → Nat} {r z n} (N : Bounded r n f)
    (hz : z<n) : Bounded (r+1) n (cons z f) := by
  intro i hi; by_cases h : i=0
  · simpa [cons,h] using hz
  · simpa [cons,h] using N (i-1) (by omega)

private theorem interface {r b n : Nat} {D : Coloring} {f g : Nat → Nat}
    (hr : 2 ≤ r) (hb : 2 ≤ b) (R : Path r n D true f) (B : Path b n D false g)
    (eq : f (r-1) = g 0) : ¬Avoids (r+1) (b+1) n D := by
  intro H
  have h₀ := B.inc 0 1 (by omega) (by omega)
  have h₁ := R.inc (r-2) (r-1) (by omega) (by omega)
  cases q : D (f (r-2)) (g 0) (g 1)
  · apply H.2
    refine ⟨cons (f (r-2)) g, consOrd B.inc (fun i hi => ?_),
      consBnd B.bnd (R.bnd _ (by omega)), ?_⟩
    · have := leMap B.inc (i:=0) (j:=i) (by omega) hi; omega
    · intro i hi; cases i with
      | zero => simpa [cons] using q
      | succ i => simpa [cons] using B.edge i (by omega)
  · apply H.1
    refine ⟨snoc f r (g 1), snocOrd R.inc (fun i hi => ?_),
      snocBnd R.bnd (B.bnd _ (by omega)), ?_⟩
    · have := leMap R.inc (i:=i) (j:=r-1) (by omega) (by omega); omega
    · intro i hi; by_cases hh : i+2<r
      · simpa [snoc,hh,show i+1<r by omega,show i<r by omega] using R.edge i hh
      · have e₁ : r-2=i := by omega
        have e₂ : r-1=i+1 := by omega
        rw [←eq,e₁,e₂] at q
        simpa [snoc,hh,show i+1<r by omega,show i<r by omega] using q

/-! Any transitive avoiding extension of the *right* block on its left has
a blue b-path starting at the added vertex. Left blocks have the dual
right-extension property. The arguments work for any labelled embedding. -/
structure Copy (s n : Nat) (A D : Coloring) (f : Nat → Nat) : Prop where
  inc : Ordered s f
  bnd : Bounded s n f
  edge : ∀ a b c, a<b → b<c → c<s → D (f a) (f b) (f c) = A a b c

private theorem blueAt {r b s n z : Nat} {B D : Coloring} {f : Nat → Nat}
    (_hb : 2≤b) (S : Saturated (r+1) b s B) (T : Tr n D)
    (F : Avoids (r+1) (b+1) n D) (K : Copy s n B D f)
    (hz : z<n) (before : ∀ i, i<s → z<f i) :
    ∃ g, Path b n D false g ∧ g 0=z := by
  let h := cons z f
  have O : Ordered (s+1) h := consOrd K.inc before
  have N : Bounded (s+1) n h := consBnd K.bnd hz
  have emb : EmbedsAt s 0 B (Pull D h) := by
    intro a b c hab hbc hc
    simpa [h,Pull,cons,skip] using K.edge a b c hab hbc hc
  have notF := S.2.2 0 (Nat.zero_le _) _ emb (pullTr T O N)
  have loc : HasPath b (s+1) (Pull D h) false := by
    by_contra x; exact notF ⟨(pullAvoid F O N).1,x⟩
  obtain ⟨p,P⟩ := loc
  have e : p 0=0 := by
    by_contra he
    have hp (i) (hi : i<b) : 0 < p i := by
      have := leMap P.inc (i:=0) (j:=i) (Nat.zero_le _) hi; omega
    apply S.2.1.2
    refine ⟨fun i => p i - 1, ?_, ?_, ?_⟩
    · intro i j hij hj; have := hp i (by omega); have := P.inc i j hij hj; dsimp only; omega
    · intro i hi; have := hp i hi; have := P.bnd i hi; dsimp only; omega
    · intro i hi
      have i₀ := hp i (by omega); have i₁ := hp (i+1) (by omega); have i₂ := hp (i+2) hi
      have e₀ := P.inc i (i+1) (by omega) (by omega)
      have e₁ := P.inc (i+1) (i+2) (by omega) hi
      have e₂ := P.bnd (i+2) hi
      have E := K.edge (p i-1) (p (i+1)-1) (p (i+2)-1) (by omega) (by omega) (by omega)
      rw [←E]; simpa [h,Pull,cons, Nat.ne_of_gt i₀,Nat.ne_of_gt i₁,Nat.ne_of_gt i₂] using P.edge i hi
  exact ⟨_,mapPath P O N,by simp [e,h,cons]⟩

private theorem redAt {r b s n z : Nat} {A D : Coloring} {f : Nat → Nat}
    (hr : 2≤r) (S : Saturated r (b+1) s A) (T : Tr n D)
    (F : Avoids (r+1) (b+1) n D) (K : Copy s n A D f)
    (hz : z<n) (after : ∀ i, i<s → f i<z) :
    ∃ g, Path r n D true g ∧ g (r-1)=z := by
  let h := snoc f s z
  have O : Ordered (s+1) h := snocOrd K.inc after
  have N : Bounded (s+1) n h := snocBnd K.bnd hz
  have emb : EmbedsAt s s A (Pull D h) := by
    intro a b c hab hbc hc
    simpa [h,Pull,snoc,skip,hc,show b<s by omega,show a<s by omega] using K.edge a b c hab hbc hc
  have notF := S.2.2 s (Nat.le_refl _) _ emb (pullTr T O N)
  have loc : HasPath r (s+1) (Pull D h) true := by
    by_contra x; exact notF ⟨x,(pullAvoid F O N).2⟩
  obtain ⟨p,P⟩ := loc
  have e : p (r-1)=s := by
    by_contra he
    have pe := P.bnd (r-1) (by omega)
    have hp (i) (hi : i<r) : p i<s := by
      have := leMap P.inc (i:=i) (j:=r-1) (by omega) (by omega); omega
    apply S.2.1.1
    refine ⟨p,P.inc,hp,?_⟩
    intro i hi
    have E := K.edge _ _ _ (P.inc i (i+1) (by omega) (by omega))
      (P.inc (i+1) (i+2) (by omega) hi) (hp _ hi)
    rw [←E]
    simpa [h,Pull,snoc,hp i (by omega),hp (i+1) (by omega),hp (i+2) hi] using P.edge i hi
  exact ⟨_,mapPath P O N,by simp [e,h,snoc]⟩


private theorem skipInc (g a b : Nat) (hab : a<b) : skip g a < skip g b := by
  simp only [skip]; split <;> split <;> omega
private theorem skipBnd (g i m : Nat) (hi : i<m) : skip g i<m+1 := by
  simp only [skip]; split <;> omega

/-- Concatenation preserves saturation with the two vertex orders raised
on opposite sides. No external Ramsey or geometric theorem is needed. -/
theorem joinSaturated {r b s t : Nat} {A B : Coloring}
    (hr : 2≤r) (hb : 2≤b) (SA : Saturated r (b+1) s A)
    (SB : Saturated (r+1) b t B) : Saturated (r+1) (b+1) (s+t) (joinColor s A B) := by
  refine ⟨joinTr SA.1 SB.1,joinAvoid hr hb SA.2.1 SB.2.1,?_⟩
  intro g hg D E T F
  have K₁ : Copy s (s+t+1) A D (skip g) := by
    refine ⟨fun i j hij _ => skipInc g i j hij, fun i hi => skipBnd g i (s+t) (by omega),?_⟩
    intro a b c hab hbc hc
    simpa [joinColor,hc] using E a b c hab hbc (by omega)
  have K₂ : Copy t (s+t+1) B D (fun i => skip g (s+i)) := by
    refine ⟨fun i j hij _ => skipInc g (s+i) (s+j) (by omega),
      fun i hi => skipBnd g (s+i) (s+t) (by omega),?_⟩
    intro a b c hab hbc hc
    simpa [joinColor,show ¬s+a<s by omega,show ¬s+b<s by omega,show ¬s+c<s by omega] using E (s+a) (s+b) (s+c) (by omega) (by omega) (by omega)
  by_cases side : g≤s
  · have emb : EmbedsAt s g A D := K₁.edge
    have I : Ordered (s+1) id := fun _ _ h _ => h
    have N : Bounded (s+1) (s+t+1) id := fun i hi => by dsimp; omega
    have notF := SA.2.2 g side D emb (pullTr T I N)
    have red : HasPath r (s+1) D true := by
      by_contra x; exact notF ⟨x,(pullAvoid F I N).2⟩
    obtain ⟨p,P⟩ := red
    have e := P.bnd (r-1) (by omega)
    obtain ⟨q,Q,eq⟩ := blueAt hb SB T F K₂ (z:=p (r-1)) (by omega)
      (fun i _ => by simp [skip,show ¬s+i<g by omega]; omega)
    exact interface hr hb (mapPath (f:=id) P I N) Q eq.symm F
  · let h : Nat → Nat := fun i => s+i
    have I : Ordered (t+1) h := fun i j hij _ => by dsimp [h]; omega
    have N : Bounded (t+1) (s+t+1) h := fun i hi => by dsimp [h]; omega
    have eq (i : Nat) : h (skip (g-s) i) = skip g (s+i) := by
      simp only [skip,h]; split <;> split <;> omega
    have emb : EmbedsAt t (g-s) B (Pull D h) := by
      intro a b c hab hbc hc
      simpa only [Pull,eq] using K₂.edge a b c hab hbc hc
    have notF := SB.2.2 (g-s) (by omega) _ emb (pullTr T I N)
    have blue : HasPath b (t+1) (Pull D h) false := by
      by_contra x; exact notF ⟨(pullAvoid F I N).1,x⟩
    obtain ⟨q,Q⟩ := blue
    have e := N _ (Q.bnd 0 (by omega))
    obtain ⟨p,P,ep⟩ := redAt hr SA T F K₁ (z:=h (q 0)) e
      (fun i hi => by simp [h,skip,show i<g by omega]; omega)
    exact interface hr hb P (mapPath Q I N) ep F

/-! Initial rows/columns of the recurrence. In an avoiding one-vertex
extension with no red triple, every triple would be blue, making the
entire order a blue path; the dual argument is identical. -/
private theorem shortContra {m n} {C : Coloring} {c : Bool} (h : n<m)
    : ¬ HasPath m n C c := by
  rintro ⟨p,P⟩
  have ge (i) (hi : i<m) : i ≤ p i := by
    induction i with
    | zero => omega
    | succ i IH => have := IH (by omega); have := P.inc i (i+1) (by omega) hi; omega
  have := ge n h; have := P.bnd n h; omega

private theorem triple {n : Nat} {C : Coloring} {c : Bool} {a b d : Nat}
    (hab : a<b) (hbd : b<d) (hd : d<n) (E : C a b d=c) : HasPath 3 n C c := by
  let f : Nat → Nat := fun i => if i=0 then a else if i=1 then b else d
  refine ⟨f,?_,?_,?_⟩
  · intro i j hij hj; interval_cases j <;> interval_cases i <;> simp [f] <;> omega
  · intro i hi; simp only [f]; split <;> (try split) <;> omega
  · intro i hi
    have e : i=0 := by omega
    simpa [e,f] using E

private theorem monochromeTr (n : Nat) (c : Bool) : Tr n (fun _ _ _ => c) :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl,rfl⟩

private theorem boundary {n : Nat} (_hn : 2≤n) :
    Saturated 3 (n+1) n (fun _ _ _ => false) ∧ Saturated (n+1) 3 n (fun _ _ _ => true) := by
  constructor
  · refine ⟨monochromeTr n _, ⟨?_,shortContra (by omega)⟩,?_⟩
    · rintro ⟨f,P⟩; have h := P.edge 0 (by decide); contradiction
    · intro g _ D _ _ F
      apply F.2
      refine ⟨id,fun _ _ h _ => h,fun _ h => h,?_⟩
      intro i hi
      cases eq : D i (i+1) (i+2)
      · exact eq
      · exact False.elim (F.1 (triple (a:=i) (b:=i+1) (d:=i+2) (by omega) (by omega) hi eq))
  · refine ⟨monochromeTr n _, ⟨shortContra (by omega),?_⟩,?_⟩
    · rintro ⟨f,P⟩; have h := P.edge 0 (by decide); contradiction
    · intro g _ D _ _ F
      apply F.1
      refine ⟨id,fun _ _ h _ => h,fun _ h => h,?_⟩
      intro i hi
      cases eq : D i (i+1) (i+2)
      · exact False.elim (F.2 (triple (a:=i) (b:=i+1) (d:=i+2) (by omega) (by omega) hi eq))
      · exact eq

private theorem free5_iff {n : Nat} {C : Coloring} : Free5 n C ↔ Avoids 5 5 n C := by
  constructor
  · intro F
    have ban (c : Bool) : ¬ HasPath 5 n C c := by
      rintro ⟨p,P⟩
      apply F (p 0) (p 1) (p 2) (p 3) (p 4) (P.inc _ _ (by decide) (by decide))
        (P.inc _ _ (by decide) (by decide)) (P.inc _ _ (by decide) (by decide))
        (P.inc _ _ (by decide) (by decide)) (P.bnd _ (by decide))
      exact ⟨(P.edge 0 (by decide)).trans (P.edge 1 (by decide)).symm,
        (P.edge 1 (by decide)).trans (P.edge 2 (by decide)).symm⟩
    exact ⟨ban true,ban false⟩
  · intro F a b c d e hab hbc hcd hde he ⟨h₁,h₂⟩
    let p : Nat → Nat := fun i =>
      if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e
    have P : Path 5 n C (C a b c) p := by
      constructor
      · intro i j hij hj; interval_cases j <;> interval_cases i <;> simp [p] <;> omega
      · intro i hi; interval_cases i <;> simp [p] <;> omega
      · intro i hi
        have h : i≤2 := by omega
        interval_cases i <;> simp [p,←h₁,←h₂]
    cases e₀ : C a b c
    · exact F.2 ⟨_, e₀ ▸ P⟩
    · exact F.1 ⟨_, e₀ ▸ P⟩

private theorem seedSat : Saturated 5 5 19 witness :=
  ⟨witness_saturated.1,free5_iff.mp witness_saturated.2.1,
    fun g hg D E T F => witness_saturated.2.2 g hg D E T (free5_iff.mpr F)⟩

def HasSaturated (r b n : Nat) := ∃ C, Saturated r b n C

private theorem addSat {r b s t} (hr : 2≤r) (hb : 2≤b)
    (A : HasSaturated r (b+1) s) (B : HasSaturated (r+1) b t) :
    HasSaturated (r+1) (b+1) (s+t) := by
  obtain ⟨A,HA⟩ := A
  obtain ⟨B,HB⟩ := B
  exact ⟨_,joinSaturated hr hb HA HB⟩

def bin (i j : Nat) := (i+j).choose i
private theorem binStep (i j : Nat) : bin (i+1) (j+1) = bin i (j+1) + bin (i+1) j := by
  unfold bin
  rw [show i+1+(j+1) = (i+j+1)+1 by omega,Nat.choose_succ_succ']
  rw [show i+(j+1)=i+j+1 by omega,show i+1+j=i+j+1 by omega]
private theorem binL (j : Nat) : bin 0 j=1 := Nat.choose_zero_right _
private theorem binR (i : Nat) : bin i 0=1 := by simp [bin]
private theorem regular (i j : Nat) : HasSaturated (i+3) (j+3) (bin (i+1) (j+1)) := by
  induction i generalizing j with
  | zero =>
    have e : bin 1 (j+1)=j+2 := by simp [bin]; omega
    rw [e]; exact ⟨_,(boundary (n:=j+2) (by omega)).1⟩
  | succ i IH =>
    induction j with
    | zero =>
      have e : bin (i+2) 1=i+3 := Nat.choose_succ_self_right _
      rw [e]; exact ⟨_,(boundary (n:=i+3) (by omega)).2⟩
    | succ j JH =>
      rw [binStep (i+1) (j+1)]
      exact addSat (by omega) (by omega) (IH (j+1)) JH

private theorem improved (i j : Nat) :
    ∃ n, HasSaturated (i+5) (j+5) n ∧ n+bin i j = bin (i+3) (j+3) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact ⟨19,⟨_,seedSat⟩,by decide⟩
    | succ j JH =>
      obtain ⟨m,M,h⟩ := JH
      refine ⟨_,addSat (by decide) (by omega) (regular 1 (j+3)) M,?_⟩
      rw [binStep 2 (j+3),binL]; rw [binL] at h; simp only [Nat.add_assoc,Nat.reduceAdd] at h ⊢; omega
  | succ i IH =>
    induction j with
    | zero =>
      obtain ⟨m,M,h⟩ := IH 0
      refine ⟨_,addSat (by omega) (by decide) M (regular (i+3) 1),?_⟩
      rw [binStep (i+3) 2,binR]; rw [binR] at h; simp only [Nat.add_assoc,Nat.reduceAdd] at h ⊢; omega
    | succ j JH =>
      obtain ⟨a,A,hA⟩ := IH (j+1)
      obtain ⟨b,B,hB⟩ := JH
      refine ⟨_,addSat (by omega) (by omega) A B,?_⟩
      rw [binStep i j,binStep (i+3) (j+3)]; simp only [Nat.add_assoc,Nat.reduceAdd] at hA hB ⊢; omega

/-- All orders k,l≥5 have a transitive saturated colouring whose order
is *exactly* the classical binomial minus the displayed positive deficit.
This does not assert that the constructed order is minimal. -/
theorem strictFamily {k l : Nat} (hk : 5≤k) (hl : 5≤l) :
    ∃ n C, Saturated k l n C ∧ n + (k+l-10).choose (k-5) = (k+l-4).choose (k-2) := by
  obtain ⟨n,⟨C,H⟩,eq⟩ := improved (k-5) (l-5)
  refine ⟨n,C,by simpa [show k-5+5=k by omega,show l-5+5=l by omega] using H,?_⟩
  unfold bin at eq
  simpa only [show k-5+(l-5)=k+l-10 by omega,show k-2+(l-5+3)=k+l-4 by omega,
    show k-5+3=k-2 by omega] using eq

/-- Any proper ordered extension (not just one additional vertex) forces one of
the two forbidden paths. -/
theorem noProper {r b n m : Nat} {C D : Coloring} (S : Saturated r b n C)
    (G : ProperCopy n m C D) (T : Tr m D) : ¬Avoids r b m D := by
  intro F
  obtain ⟨g,D',e,hg,E,N,I,eq⟩ := G.restrictOne
  have he : D' = Pull D e := funext (fun a => funext (fun b => funext (eq a b)))
  subst D'
  exact (S.2.2 g hg _ E (pullTr T I N)) (pullAvoid F I N)

/-- Final quantitative counterexamples in the original proper-extension
sense. No minimality or geometric realizability assertion is made. -/
theorem maximalFamily {k l : Nat} (hk : 5≤k) (hl : 5≤l) :
    ∃ n C, Tr n C ∧ Avoids k l n C ∧
      (∀ m D, ProperCopy n m C D → Tr m D → ¬Avoids k l m D) ∧
      n + (k+l-10).choose (k-5) = (k+l-4).choose (k-2) ∧
      n < (k+l-4).choose (k-2) := by
  obtain ⟨n,C,S,sz⟩ := strictFamily hk hl
  have hd : 0 < (k+l-10).choose (k-5) := Nat.choose_pos (by omega)
  exact ⟨n,C,S.1,S.2.1,fun _ _ => noProper S,sz,by omega⟩


/-! The classical maximum: Moshkovitz–Shapira, §2.1, with possibly unequal
red and blue path orders. The upper bound does not require transitivity.
A path of order t+2 has t hyperedges. -/

private def EndsAt (t n : Nat) (C : Coloring) (c : Bool) (u v : Nat) : Prop :=
  ∃ f, Path (t+2) n C c f ∧ f t = u ∧ f (t+1) = v

private noncomputable def pairRank (k n : Nat) (C : Coloring) (c : Bool) (u v : Nat) : Nat := by
  classical
  exact Nat.findGreatest (fun t => EndsAt t n C c u v) (k-3)

private theorem pairRank_le (k n : Nat) (C : Coloring) (c : Bool) (u v : Nat) :
    pairRank k n C c u v ≤ k-3 := by
  classical
  exact Nat.findGreatest_le _

private theorem endsAt_zero {n u v : Nat} {C : Coloring} {c : Bool}
    (huv : u<v) (hv : v<n) : EndsAt 0 n C c u v := by
  let f : Nat → Nat := fun i => if i=0 then u else v
  refine ⟨f,⟨?_,?_,?_⟩,by simp [f],by simp [f]⟩
  · intro i j hij hj
    have e₁ : i=0 := by omega
    have e₂ : j=1 := by omega
    simpa [f,e₁,e₂] using huv
  · intro i hi
    by_cases h : i=0
    · simp [f,h]; omega
    · simpa [f,h] using hv
  · intro i hi
    omega

private theorem pairRank_spec {k n u v : Nat} {C : Coloring} {c : Bool}
    (huv : u<v) (hv : v<n) :
    EndsAt (pairRank k n C c u v) n C c u v := by
  classical
  unfold pairRank
  exact Nat.findGreatest_spec (P := fun t => EndsAt t n C c u v) (Nat.zero_le _) (endsAt_zero huv hv)

private theorem extendEndsAt {t n u v w : Nat} {C : Coloring} {c : Bool}
    (P : EndsAt t n C c u v) (hvw : v<w) (hw : w<n)
    (he : C u v w = c) : EndsAt (t+1) n C c v w := by
  obtain ⟨f,F,hu,hv⟩ := P
  have H : Path (t+2+1) n C c (snoc f (t+2) w) := by
    refine ⟨snocOrd F.inc (fun i hi => ?_),snocBnd F.bnd hw,?_⟩
    · have h := leMap F.inc (i:=i) (j:=t+1) (by omega) (by omega)
      omega
    · intro i hi
      by_cases h : i+2<t+2
      · simpa [snoc,h,show i<t+2 by omega,show i+1<t+2 by omega] using F.edge i h
      · have e : i=t := by omega
        subst i
        simpa [snoc,hu,hv,show t<t+2 by omega,show t+1<t+2 by omega] using he
  refine ⟨snoc f (t+2) w,by simpa only [Nat.add_assoc,Nat.reduceAdd] using H,?_,?_⟩
  · simpa [snoc,show t+1<t+2 by omega] using hv
  · simp [snoc,show t+1+1=t+2 by omega]

private theorem pairRank_lt {k n u v w : Nat} {C : Coloring} {c : Bool}
    (hk : 3≤k) (ha : ¬ HasPath k n C c)
    (huv : u<v) (hvw : v<w) (hw : w<n) (he : C u v w=c) :
    pairRank k n C c u v < pairRank k n C c v w := by
  classical
  let t := pairRank k n C c u v
  have ht : t≤k-3 := pairRank_le _ _ _ _ _ _
  have P : EndsAt (t+1) n C c v w :=
    extendEndsAt (pairRank_spec huv (by omega)) hvw hw he
  have htk : t+1≤k-3 := by
    by_contra h
    obtain ⟨f,F,_,_⟩ := P
    have e : t+1+2=k := by omega
    exact ha ⟨f,e ▸ F⟩
  have hle : t+1≤pairRank k n C c v w := by
    unfold pairRank
    exact Nat.le_findGreatest htk P
  change t < pairRank k n C c v w
  omega

/-- Heights of the order ideal generated by the incoming pair labels.
The zero height means an empty column. -/
private noncomputable def columnHeight (k l n : Nat) (C : Coloring) (v i : Nat) : Nat := by
  classical
  exact ((Finset.range v).filter (fun u => i ≤ pairRank k n C true u v)).sup
    (fun u => pairRank l n C false u v + 1)

private theorem columnHeight_le (k l n : Nat) (C : Coloring) (v i : Nat) (hl : 3≤l) :
    columnHeight k l n C v i ≤ l-2 := by
  unfold columnHeight
  apply Finset.sup_le
  intro u _
  have := pairRank_le l n C false u v
  omega

private theorem columnHeight_anti (k l n : Nat) (C : Coloring) (v : Nat) :
    Antitone (columnHeight k l n C v) := by
  intro i j hij
  unfold columnHeight
  apply Finset.sup_le
  intro u hu
  obtain ⟨hur,hu'⟩ := Finset.mem_filter.mp hu
  exact Finset.le_sup (f := fun u => pairRank l n C false u v + 1)
    (s := (Finset.range v).filter (fun u => i ≤ pairRank k n C true u v))
    (Finset.mem_filter.mpr ⟨hur,hij.trans hu'⟩)

private theorem columnHeight_separate {k l n v w : Nat} {C : Coloring}
    (hk : 3≤k) (hl : 3≤l) (A : Avoids k l n C) (hvw : v<w) (hw : w<n) :
    columnHeight k l n C v (pairRank k n C true v w) <
      columnHeight k l n C w (pairRank k n C true v w) := by
  have hwlower : pairRank l n C false v w + 1 ≤
      columnHeight k l n C w (pairRank k n C true v w) := by
    unfold columnHeight
    exact Finset.le_sup (f := fun u => pairRank l n C false u w + 1)
      (s := (Finset.range w).filter (fun u => pairRank k n C true v w ≤ pairRank k n C true u w))
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvw,le_rfl⟩)
  have hvupper : columnHeight k l n C v (pairRank k n C true v w) ≤
      pairRank l n C false v w := by
    unfold columnHeight
    apply Finset.sup_le
    intro u hu
    obtain ⟨hur,hu'⟩ := Finset.mem_filter.mp hu
    have huv := Finset.mem_range.mp hur
    cases he : C u v w
    · have h := pairRank_lt hl A.2 huv hvw hw he
      omega
    · have h := pairRank_lt hk A.1 huv hvw hw he
      omega
  omega

private noncomputable def corner (k l n : Nat) (C : Coloring) (v : Nat)
    (i : Fin (k-2)) : Nat := i.val + (l-2-columnHeight k l n C v i.val)

private theorem corner_strictMono (k l n : Nat) (C : Coloring) (v : Nat) :
    StrictMono (corner k l n C v) := by
  intro i j hij
  have h := columnHeight_anti k l n C v (show i.val≤j.val from Nat.le_of_lt hij)
  unfold corner
  change i.val < j.val at hij
  omega

private theorem corner_lt (k l n : Nat) (C : Coloring) (v : Nat) (i : Fin (k-2)) :
    corner k l n C v i < (k-2)+(l-2) := by
  unfold corner
  have := i.isLt
  omega

private noncomputable def corners (k l n : Nat) (C : Coloring) (v : Nat) : Finset Nat :=
  Finset.univ.image (corner k l n C v)

private theorem corners_card (k l n : Nat) (C : Coloring) (v : Nat) :
    (corners k l n C v).card = k-2 := by
  simp [corners,Finset.card_image_of_injective _ (corner_strictMono k l n C v).injective]

private theorem corners_inj {k l n v w : Nat} {C : Coloring} (hk : 3≤k) (hl : 3≤l)
    (A : Avoids k l n C) (hvw : v<w) (hw : w<n) :
    corners k l n C v ≠ corners k l n C w := by
  intro H
  have e : corner k l n C v = corner k l n C w := by
    apply (corner_strictMono k l n C v).range_inj_of_wellFoundedLT
      (corner_strictMono k l n C w) |>.mp
    simpa [corners] using congrArg (fun s : Finset Nat => (s : Set Nat)) H
  let i : Fin (k-2) := ⟨pairRank k n C true v w,by
    have := pairRank_le k n C true v w
    omega⟩
  have ee := congrFun e i
  have hv := columnHeight_le k l n C v i.val hl
  have hw' := columnHeight_le k l n C w i.val hl
  have h := columnHeight_separate hk hl A hvw hw
  change columnHeight k l n C v i.val < columnHeight k l n C w i.val at h
  unfold corner at ee
  omega

/-- Classical upper bound, even for colourings not assumed transitive. -/
theorem avoidingOrder_le {k l n : Nat} {C : Coloring} (hk : 3≤k) (hl : 3≤l)
    (A : Avoids k l n C) : n ≤ (k+l-4).choose (k-2) := by
  classical
  let T := (Finset.range ((k-2)+(l-2))).powersetCard (k-2)
  have hm : Set.MapsTo (corners k l n C) (Finset.range n) T := by
    intro v _
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,corners_card k l n C v⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (corner_lt k l n C v i)
  have hi : Set.InjOn (corners k l n C) (Finset.range n) := by
    intro v hv w hw he
    have hvn := Finset.mem_range.mp hv
    have hwn := Finset.mem_range.mp hw
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact corners_inj hk hl A h hwn he
    · exact corners_inj hk hl A h hvn he.symm
  have h := Finset.card_le_card_of_injOn _ hm hi
  simpa [T,Finset.card_powersetCard,show k-2+(l-2)=k+l-4 by omega] using h

/-- A transitive colouring actually attains the classical maximum. -/
theorem classicalMaximum_witness {k l : Nat} (hk : 3≤k) (hl : 3≤l) :
    ∃ C, Tr ((k+l-4).choose (k-2)) C ∧ Avoids k l ((k+l-4).choose (k-2)) C := by
  obtain ⟨C,S⟩ := regular (k-3) (l-3)
  refine ⟨C,?_⟩
  have e : bin (k-3+1) (l-3+1) = (k+l-4).choose (k-2) := by
    unfold bin
    rw [show k-3+1=k-2 by omega,show l-3+1=l-2 by omega,
      show k-2+(l-2)=k+l-4 by omega]
  rw [e,show k-3+3=k by omega,show l-3+3=l by omega] at S
  exact ⟨S.1,S.2.1⟩

/-- Strict separation in the intended (vertex-order) formulation of Problem 24,
including both sides of the classical maximum. -/
theorem problem24_refuted {k l : Nat} (hk : 5≤k) (hl : 5≤l) :
    (∀ n C, Tr n C → Avoids k l n C → n ≤ (k+l-4).choose (k-2)) ∧
    (∃ D, Tr ((k+l-4).choose (k-2)) D ∧ Avoids k l ((k+l-4).choose (k-2)) D) ∧
    (∃ n C, Tr n C ∧ Avoids k l n C ∧
      (∀ m D, ProperCopy n m C D → Tr m D → ¬Avoids k l m D) ∧
      n + (k+l-10).choose (k-5) = (k+l-4).choose (k-2) ∧
      n < (k+l-4).choose (k-2)) :=
  ⟨fun _ _ _ A => avoidingOrder_le (by omega) (by omega) A,
    classicalMaximum_witness (by omega) (by omega),maximalFamily hk hl⟩

/-- Exact comparison for five-vertex (three-edge) paths. -/
theorem problem24_five :
    (∀ n C, Tr n C → Avoids 5 5 n C → n≤20) ∧
    (∃ D, Tr 20 D ∧ Avoids 5 5 20 D) ∧
    (∃ C, Tr 19 C ∧ Avoids 5 5 19 C ∧
      (∀ m D, ProperCopy 19 m C D → Tr m D → ¬Avoids 5 5 m D)) := by
  have H := problem24_refuted (k:=5) (l:=5) (by decide) (by decide)
  have e : (5+5-4).choose (5-2) = 20 := by decide
  rw [e] at H
  refine ⟨H.1,H.2.1,?_⟩
  obtain ⟨n,C,T,A,M,E,_⟩ := H.2.2
  have en : n=19 := by simpa using E
  subst n
  exact ⟨C,T,A,M⟩

/-- Under the source's earlier edge-length convention, the printed binomial
at (3,3) is 2. That order is not saturated for three-edge paths. -/
theorem problem24_literal_three : ¬ HasSaturated 5 5 ((3+3-4).choose (3-2)) := by
  have e : (3+3-4).choose (3-2) = 2 := by decide
  rw [e]
  rintro ⟨C,S⟩
  exact S.2.2 2 (by decide) (fun _ _ _ => true)
    (by intro a b c hab hbc hc; omega) (monochromeTr 3 true)
    ⟨shortContra (by decide),shortContra (by decide)⟩

end TransitiveSaturation
