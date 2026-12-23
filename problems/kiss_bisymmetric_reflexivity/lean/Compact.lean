module

public import Mathlib

/-!
# Symmetric bisymmetric operations on compact intervals

Two reflexive points force reflexivity and continuity on a compact interval.
-/

@[expose] public section

namespace BisymmetricReflexivity

open Set Filter Topology TopologicalSpace

/-- Bisymmetric, symmetric operations that are strictly increasing in each variable. -/
structure IsBisym {X : Type*} [LinearOrder X] (F : X → X → X) : Prop where
  bisymm : ∀ x y u v, F (F x y) (F u v) = F (F x u) (F y v)
  symm : ∀ x y, F x y = F y x
  strictMono : ∀ c, StrictMono (F c)

namespace IsBisym

section Order

variable {X : Type*} [LinearOrder X] {F : X → X → X} (hF : IsBisym F)

include hF

lemma strictMono_left (c : X) : StrictMono fun x ↦ F x c := by
  intro x y h
  simpa only [hF.symm _ c] using hF.strictMono c h

lemma mono {x x' y y' : X} (h : x ≤ x') (h' : y ≤ y') : F x y ≤ F x' y' :=
  ((hF.strictMono x).monotone h').trans ((hF.strictMono_left y').monotone h)

/-- `F` maps the diagonal to itself. -/
lemma diag (x y : X) : F (F x y) (F x y) = F (F x x) (F y y) := hF.bisymm x y x y

/-- `x' - x ≤ y' - y`, expressed without subtraction. -/
def _root_.BisymmetricReflexivity.DiffLE {X : Type*} [LinearOrder X] (F : X → X → X)
    (x x' y y' : X) : Prop := F x' y ≤ F x y'

lemma diffLE_refl (x x' : X) : DiffLE F x x' x x' := (hF.symm _ _).le

lemma diffLE_map {x x' y y' : X} (h : DiffLE F x x' y y') (c d : X) :
    DiffLE F (F c x) (F c x') (F d y) (F d y') := by
  rw [DiffLE, hF.bisymm c x', hF.bisymm c x]
  exact (hF.strictMono _).monotone h

lemma diffLE_trans {x x' y y' z z' : X} (h : DiffLE F x x' y y') (h' : DiffLE F y y' z z') :
    DiffLE F x x' z z' := by
  have h1 : F (F x' y) (F y' z) ≤ F (F x y') (F y z') := hF.mono h h'
  rw [hF.symm y' z, hF.bisymm x' y, hF.symm y z', hF.bisymm x y', hF.symm y' y] at h1
  exact (hF.strictMono_left _).le_iff_le.1 h1

lemma diffLE_of_le {x x' y y' : X} (h : y ≤ x) (h' : x' ≤ y') : DiffLE F x x' y y' := by
  rw [DiffLE, hF.symm x' y]
  exact hF.mono h h'

lemma diffLE_iterate {x x' y y' : X} (h : DiffLE F x x' y y') (c d : X) (n : ℕ) :
    DiffLE F ((F c)^[n] x) ((F c)^[n] x') ((F d)^[n] y) ((F d)^[n] y') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact hF.diffLE_map ih c d

end Order

section Complete

variable {X : Type*} [CompleteLinearOrder X] [DenselyOrdered X] [TopologicalSpace X]
  [OrderTopology X] [SeparableSpace X] {F : X → X → X} (hF : IsBisym F)

/-- The two maps of the Cantor scheme. -/
def step (F : X → X → X) (o M : X) (i : Bool) (z : X) : X :=
  if i then F M z else F o (F o z)

/-- The composition of the first `n` maps given by `w`. -/
def pref (F : X → X → X) (o M : X) (w : ℕ → Bool) : ℕ → X → X
  | 0, z => z
  | n + 1, z => pref F o M w n (step F o M (w n) z)

omit [CompleteLinearOrder X] [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
lemma pref_congr {o M : X} {w w' : ℕ → Bool} {n : ℕ} (h : ∀ k < n, w k = w' k) (z : X) :
    pref F o M w n z = pref F o M w' n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pref, pref, h n n.lt_succ_self, ih fun k hk ↦ h k (hk.trans n.lt_succ_self)]

include hF

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
lemma step_mono (o M : X) (i : Bool) : Monotone (step F o M i) := by
  intro x y h
  cases i
  · simpa [step] using hF.mono le_rfl (hF.mono le_rfl h)
  · simpa [step] using hF.mono le_rfl h

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
lemma pref_mono (o M : X) (w : ℕ → Bool) (n : ℕ) : Monotone (pref F o M w n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact fun x y h ↦ ih (hF.step_mono o M (w n) h)

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
/-- If a difference is below all `f^i`-images of a difference, `f = F o`, then it is below all its
images in the scheme. -/
lemma diffLE_pref {o M x y : X} (w : ℕ → Bool) (n : ℕ) : ∀ {u v : X},
    (∀ i : ℕ, DiffLE F x y ((F o)^[i] u) ((F o)^[i] v)) →
      DiffLE F x y (pref F o M w n u) (pref F o M w n v) := by
  induction n with
  | zero => exact fun h ↦ h 0
  | succ n ih =>
    intro u v h
    refine ih fun i ↦ ?_
    cases hi : w n
    · simpa [step, Function.iterate_succ_apply] using h (i + 2)
    · have h1 : DiffLE F (F o u) (F o v) (F M u) (F M v) :=
        hF.diffLE_map (hF.diffLE_refl u v) o M
      have h2 := hF.diffLE_iterate h1 o o i
      have h3 := h (i + 1)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h3
      simpa [step] using hF.diffLE_trans h3 h2

/-- The Cantor scheme argument: no nonzero difference `y - x` can be below all the differences
`f^{k+1} M - f^{k+2} M`, where `f = F o`. -/
theorem no_infinitesimal {o M x y : X} (ho : F o o = o) (hoM : o ≤ M) (hM : F M M ≤ M)
    (hxy : x < y) (h : ∀ k : ℕ, DiffLE F x y ((F o)^[k + 2] M) ((F o)^[k + 1] M)) : False := by
  have hstep_o : ∀ i, o ≤ step F o M i o := by
    intro i
    cases i
    · simp [step, ho]
    · simpa [step, ho] using hF.mono hoM (le_refl o)
  have hstep_M : ∀ i, step F o M i M ≤ M := by
    intro i
    have h1 : F o M ≤ M := (hF.mono hoM le_rfl).trans hM
    cases i
    · simpa [step] using (hF.mono le_rfl h1).trans h1
    · simpa [step] using hM
  -- the points of the scheme
  set s : (ℕ → Bool) → X := fun w ↦ ⨆ n, pref F o M w n o with hs
  have hlow : ∀ w n, pref F o M w n o ≤ s w := fun w n ↦ le_iSup (fun n ↦ pref F o M w n o) n
  have hmono_o : ∀ w, Monotone fun n ↦ pref F o M w n o := fun w ↦
    monotone_nat_of_le_succ fun n ↦ hF.pref_mono o M w n (hstep_o _)
  have hanti_M : ∀ w, Antitone fun n ↦ pref F o M w n M := fun w ↦
    antitone_nat_of_succ_le fun n ↦ hF.pref_mono o M w n (hstep_M _)
  have hupp : ∀ w n, s w ≤ pref F o M w n M := by
    refine fun w n ↦ iSup_le fun m ↦ ?_
    calc pref F o M w m o ≤ pref F o M w (max m n) o := hmono_o w (le_max_left _ _)
      _ ≤ pref F o M w (max m n) M := hF.pref_mono o M w _ hoM
      _ ≤ pref F o M w n M := hanti_M w (le_max_right _ _)
  -- separation
  have hsep : ∀ w w' : ℕ → Bool, ∀ k, (∀ j < k, w j = w' j) → w k = false → w' k = true →
      F y (s w) ≤ F x (s w') := by
    intro w w' k hk h0 h1
    have h2 : s w ≤ pref F o M w k (F o (F o M)) := by
      simpa [pref, step, h0] using hupp w (k + 1)
    have h3 : pref F o M w k (F o M) ≤ s w' := by
      have := hlow w' (k + 1)
      rwa [pref, step, h1, ite_eq_left rfl, hF.symm M o, ← pref_congr hk] at this
    have h4 : DiffLE F x y (pref F o M w k (F o (F o M))) (pref F o M w k (F o M)) := by
      refine hF.diffLE_pref w k fun i ↦ ?_
      have := h i
      rwa [show i + 2 = i + 1 + 1 by ring, Function.iterate_succ_apply,
        Function.iterate_succ_apply, Function.iterate_succ_apply] at this
    exact (hF.mono le_rfl h2).trans (h4.trans (hF.mono le_rfl h3))
  have hdisj : Pairwise (Function.onFun Disjoint fun w ↦ Ioo (F x (s w)) (F y (s w))) := by
    intro w w' hne
    have hex : ∃ k, w k ≠ w' k := Function.ne_iff.1 hne
    classical
    have hk := Nat.find_spec hex
    have hlt : ∀ j < Nat.find hex, w j = w' j := fun j hj ↦ not_not.1 (Nat.find_min hex hj)
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
    cases hw : w (Nat.find hex) <;> cases hw' : w' (Nat.find hex)
    · exact hk (hw.trans hw'.symm)
    · exact absurd (h2.trans_le (hsep w w' _ hlt hw hw')) h3.not_gt
    · exact absurd (h4.trans_le (hsep w' w _ (fun j hj ↦ (hlt j hj).symm) hw' hw)) h1.not_gt
    · exact hk (hw.trans hw'.symm)
  have hcount : Countable (ℕ → Bool) := hdisj.countable_of_isOpen_disjoint
    (fun w ↦ isOpen_Ioo) fun w ↦ nonempty_Ioo.2 (hF.strictMono_left _ hxy)
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun n ↦ !(g n n)
  simpa using congrFun hn n

/-! ### Between two reflexive points -/

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
lemma iterate_reflexive {o z : X} (ho : F o o = o) (hz : F z z = z) (n : ℕ) :
    F ((F o)^[n] z) ((F o)^[n] z) = (F o)^[n] z := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply', hF.diag, ho, ih]

/-- A difference that is at most `2^{-k} (b - a)` for all `k` is not positive. -/
lemma not_lt_of_diffLE {a b x y : X} (ha : F a a = a) (hb : F b b = b) (hab : a ≤ b)
    (h : ∀ k : ℕ, DiffLE F x y a ((F a)^[k] b)) : ¬x < y := by
  intro hxy
  refine hF.no_infinitesimal ha hab hb.le hxy fun k ↦ hF.diffLE_trans (h (k + 2)) ?_
  rw [DiffLE, hF.iterate_reflexive ha hb, Function.iterate_succ_apply']

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
/-- Bisection. -/
lemma exists_reflexive_near {a b : X} (ha : F a a = a) (hb : F b b = b) {x : X}
    (hx : x ∈ Icc a b) (k : ℕ) : ∃ e e', F e e = e ∧ F e' e' = e' ∧ x ∈ Icc e e' ∧
      DiffLE F e e' a ((F a)^[k] b) := by
  induction k with
  | zero => exact ⟨a, b, ha, hb, hx, hF.diffLE_refl a b⟩
  | succ k ih =>
    obtain ⟨e, e', he, he', hxe, hd⟩ := ih
    have hm : F (F e e') (F e e') = F e e' := by rw [hF.diag, he, he']
    rw [Function.iterate_succ_apply']
    rcases le_total x (F e e') with h | h
    · refine ⟨e, F e e', he, hm, ⟨hxe.1, h⟩, ?_⟩
      have := hF.diffLE_map hd e a
      rwa [he, ha] at this
    · refine ⟨F e e', e', hm, he', ⟨h, hxe.2⟩, ?_⟩
      have := hF.diffLE_map hd e' a
      rwa [he', ha, hF.symm e' e] at this

theorem reflexive_of_mem_Icc {a b : X} (ha : F a a = a) (hb : F b b = b) {x : X}
    (hx : x ∈ Icc a b) : F x x = x := by
  have hab := hx.1.trans hx.2
  have key : ∀ k, ∃ e e', x ∈ Icc e e' ∧ F x x ∈ Icc e e' ∧ DiffLE F e e' a ((F a)^[k] b) := by
    intro k
    obtain ⟨e, e', he, he', hxe, hd⟩ := hF.exists_reflexive_near ha hb hx k
    exact ⟨e, e', hxe, ⟨he.symm.le.trans (hF.mono hxe.1 hxe.1),
      (hF.mono hxe.2 hxe.2).trans he'.le⟩, hd⟩
  refine le_antisymm (not_lt.1 (hF.not_lt_of_diffLE ha hb hab fun k ↦ ?_))
    (not_lt.1 (hF.not_lt_of_diffLE ha hb hab fun k ↦ ?_))
  · obtain ⟨e, e', h1, h2, hd⟩ := key k
    exact hF.diffLE_trans (hF.diffLE_of_le h1.1 h2.2) hd
  · obtain ⟨e, e', h1, h2, hd⟩ := key k
    exact hF.diffLE_trans (hF.diffLE_of_le h2.1 h1.2) hd

/-! ### Propagation to the end points -/

theorem reflexive_top {p q : X} (hp : F p p = p) (hq : F q q = q) (hpq : p < q) :
    F ⊤ ⊤ = ⊤ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (F p)^[n] ⊤ ≤ q := by
    by_contra! hcon
    refine hF.no_infinitesimal hp le_top le_top hpq fun k ↦ ?_
    set y := (F p)^[k + 1] (⊤ : X) with hy
    have h1 : q ≤ F p y := by
      rw [hy, ← Function.iterate_succ_apply' (F p) (k + 1)]; exact (hcon (k + 2)).le
    have h2 : F y y ≤ y := by
      have : ∀ n : ℕ, F ((F p)^[n] (⊤ : X)) ((F p)^[n] ⊤) ≤ (F p)^[n] ⊤ := by
        intro n
        induction n with
        | zero => exact le_top
        | succ n ih =>
          rw [Function.iterate_succ_apply', hF.diag, hp]
          exact hF.mono le_rfl ih
      exact this _
    rw [show k + 2 = k + 1 + 1 by ring, Function.iterate_succ_apply', ← hy, DiffLE]
    calc F q (F p y) ≤ F (F p y) (F p y) := hF.mono h1 le_rfl
      _ = F p (F y y) := by rw [hF.diag, hp]
      _ ≤ F p y := hF.mono le_rfl h2
  have hge : ∀ n : ℕ, p ≤ (F p)^[n] (⊤ : X) := by
    intro n
    induction n with
    | zero => exact le_top
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hp.symm.le.trans (hF.mono le_rfl ih)
  have hr := hF.reflexive_of_mem_Icc hp hq ⟨hge n, hn⟩
  have hcomm : ∀ n : ℕ, F ((F p)^[n] (⊤ : X)) ((F p)^[n] ⊤) = (F p)^[n] (F ⊤ ⊤) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hF.diag, hp, ih, Function.iterate_succ_apply']
  rw [hcomm] at hr
  exact (hF.strictMono p).injective.iterate n hr

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
/-- The same operation on the reversed order. -/
lemma dual : IsBisym (X := Xᵒᵈ) fun x y ↦ OrderDual.toDual (F x.ofDual y.ofDual) where
  bisymm x y u v := hF.bisymm x.ofDual y.ofDual u.ofDual v.ofDual
  symm x y := hF.symm x.ofDual y.ofDual
  strictMono c _ _ h := hF.strictMono c.ofDual h

theorem reflexive_bot {p q : X} (hp : F p p = p) (hq : F q q = q) (hpq : p < q) :
    F ⊥ ⊥ = ⊥ :=
  hF.dual.reflexive_top (p := OrderDual.toDual q) (q := OrderDual.toDual p) hq hp hpq

/-- Two reflexive points force reflexivity everywhere. -/
theorem reflexive {p q : X} (hp : F p p = p) (hq : F q q = q) (hpq : p < q) (x : X) :
    F x x = x :=
  hF.reflexive_of_mem_Icc (hF.reflexive_bot hp hq hpq) (hF.reflexive_top hp hq hpq)
    ⟨bot_le, le_top⟩

/-! ### Continuity -/

omit [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X] [SeparableSpace X] in
/-- Bisection with a strict left end. -/
lemma exists_near_left (hr : ∀ x, F x x = x) {x : X} (hx : ⊥ < x) (k : ℕ) :
    ∃ e e', e < x ∧ x ≤ e' ∧ DiffLE F e e' ⊥ ((F ⊥)^[k] ⊤) := by
  induction k with
  | zero => exact ⟨⊥, ⊤, hx, le_top, hF.diffLE_refl _ _⟩
  | succ k ih =>
    obtain ⟨e, e', h1, h2, hd⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases le_or_gt x (F e e') with h | h
    · have := hF.diffLE_map hd e ⊥
      rw [hr, hr] at this
      exact ⟨e, F e e', h1, h, this⟩
    · have := hF.diffLE_map hd e' ⊥
      rw [hr, hr, hF.symm e' e] at this
      exact ⟨F e e', e', h, h2, this⟩

/-- Sections have no jump from the left. -/
lemma exists_lt_of_lt (hr : ∀ x, F x x = x) (c : X) {x L : X} (hx : ⊥ < x) (hL : L < F c x) :
    ∃ z < x, L < F c z := by
  by_contra! hcon
  refine hF.not_lt_of_diffLE (hr ⊥) (hr ⊤) bot_le (fun k ↦ ?_) hL
  obtain ⟨e, e', h1, h2, hd⟩ := hF.exists_near_left hr hx k
  have h3 := hF.diffLE_map hd c ⊥
  have h4 : DiffLE F L (F c x) (F c e) (F c e') :=
    hF.diffLE_of_le (hcon e h1) (hF.mono le_rfl h2)
  refine hF.diffLE_trans h4 (hF.diffLE_trans h3 (hF.diffLE_of_le (hr ⊥).symm.le ?_))
  exact (hF.mono bot_le le_rfl).trans (hr _).le

/-- Joint lower semicontinuity. -/
lemma eventually_lt (hr : ∀ x, F x x = x) {x y L : X} (hL : L < F x y) :
    ∀ᶠ z in 𝓝 (x, y), L < F z.1 z.2 := by
  obtain ⟨z, hz, hz'⟩ : ∃ z, L < F z y ∧ ∀ᶠ t in 𝓝 x, z ≤ t := by
    rcases eq_bot_or_bot_lt x with rfl | hx
    · exact ⟨⊥, hL, .of_forall fun _ ↦ bot_le⟩
    · rw [hF.symm] at hL
      obtain ⟨z, h1, h2⟩ := hF.exists_lt_of_lt hr y hx hL
      exact ⟨z, by rwa [hF.symm], (eventually_gt_nhds h1).mono fun _ h ↦ h.le⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w, L < F z w ∧ ∀ᶠ t in 𝓝 y, w ≤ t := by
    rcases eq_bot_or_bot_lt y with rfl | hy
    · exact ⟨⊥, hz, .of_forall fun _ ↦ bot_le⟩
    · obtain ⟨w, h1, h2⟩ := hF.exists_lt_of_lt hr z hy hz
      exact ⟨w, h2, (eventually_gt_nhds h1).mono fun _ h ↦ h.le⟩
  rw [nhds_prod_eq]
  filter_upwards [hz'.prod_mk hw'] with t ht
  exact hw.trans_le (hF.mono ht.1 ht.2)

/-- Two reflexive points force joint continuity. -/
theorem continuous {p q : X} (hp : F p p = p) (hq : F q q = q) (hpq : p < q) :
    Continuous fun z : X × X ↦ F z.1 z.2 := by
  have hr := hF.reflexive hp hq hpq
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_order.2 ⟨fun L hL ↦ ?_, fun R hR ↦ ?_⟩
  · exact hF.eventually_lt hr hL
  · exact hF.dual.eventually_lt (x := OrderDual.toDual z.1) (y := OrderDual.toDual z.2)
      (L := OrderDual.toDual R) hr hR

end Complete

end IsBisym

end BisymmetricReflexivity
