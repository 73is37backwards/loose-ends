module

public import problems.oriented_distinct_weight_saturation.lean.main

@[expose] public section

namespace OrientedBlowup

/-- Status relative to two prescribed cuts surrounding a dominant class. -/
inductive LargeRole where
  | left | big | right | omit
  deriving DecidableEq

instance : Fintype LargeRole := ⟨{.left,.big,.right,.omit}, by intro x; cases x <;> simp⟩

namespace LargeRole

def Step : LargeRole → LargeRole → Prop
  | .left, b => b = .left ∨ b = .omit
  | .big, b => b = .big ∨ b = .left ∨ b = .omit
  | .right, b => b = .right ∨ b = .big
  | .omit, b => b = .omit ∨ b = .big ∨ b = .right

instance (a b : LargeRole) : Decidable (Step a b) := by cases a <;> unfold Step <;> infer_instance

theorem two_steps_between_big (s : LargeRole) (a : Step .big s) (b : Step s .big)
    (n : s ≠ .big) : s = .omit :=
  (by decide : ∀ s, Step .big s → Step s .big → s ≠ .big → s = .omit) s a b n

theorem once_big (s t : LargeRole)
    (a : Step .big s) (b : Step s t) (c : Step t .big)
    (ns : s ≠ .big) (nt : t ≠ .big) :
    (s = .left ∧ t = .omit) ∨ (s = .omit ∧ t = .right) ∨
      (s = .omit ∧ t = .omit) :=
  (by decide : ∀ s t, Step .big s → Step s t → Step t .big → s ≠ .big → t ≠ .big →
    (s = .left ∧ t = .omit) ∨ (s = .omit ∧ t = .right) ∨
      (s = .omit ∧ t = .omit)) s t a b c ns nt

def against (before : Bool) (x y : LargeRole) : Prop :=
  if before then Step x y else Step y x

instance (b : Bool) (x y : LargeRole) : Decidable (against b x y) := by
  unfold against
  infer_instance

/-- A vertex with roles big,left,omit in a directed triangle of families,
compared against a fourth family. -/
theorem BLo_external_none (x : LargeRole)
    (a : Step .big x) (b : Step .left x) (c : Step .omit x) : x = .omit :=
  (by decide : ∀ x, Step .big x → Step .left x → Step .omit x → x = .omit) x a b c

theorem BLo_external_all (x : LargeRole)
    (a : Step x .big) (b : Step x .left) (c : Step x .omit) : x = .big :=
  (by decide : ∀ x, Step x .big → Step x .left → Step x .omit → x = .big) x a b c

/-- In a mixed orientation one of the three petals is forced to be omitted.
The result is a disjunction identifying such a petal solely from the mask. -/
theorem BLo_external_mixed (p q r : Bool) (x y z : LargeRole)
    (mixed : ¬ (p = q ∧ q = r))
    (xa : against p x .big) (xb : against q x .left) (xc : against r x .omit)
    (ya : against p y .omit) (yb : against q y .big) (yc : against r y .left)
    (za : against p z .left) (zb : against q z .omit) (zc : against r z .big) :
    x = .omit ∨ y = .omit ∨ z = .omit :=
  (by decide +kernel : ∀ p q r x y z, ¬ (p = q ∧ q = r) →
    against p x .big → against q x .left → against r x .omit →
    against p y .omit → against q y .big → against r y .left →
    against p z .left → against q z .omit → against r z .big →
      x = .omit ∨ y = .omit ∨ z = .omit) p q r x y z mixed xa xb xc ya yb yc za zb zc

end LargeRole

namespace LargePetals

variable {V : Type*} [DecidableEq V]

def heart (A B C : Finset V) := A ∩ B ∩ C
def petal (A B C : Finset V) := A \ (B ∪ C)
def copetal (A B C : Finset V) := (B ∩ C) \ A

private theorem decomposition (A B C : Finset V) :
    A = ((heart A B C ∪ petal A B C) ∪ copetal B C A) ∪ copetal C A B := by
  ext x
  simp [heart,petal,copetal]
  tauto

private theorem mass (A B C : Finset V) :
    A.card = (heart A B C).card + (petal A B C).card +
      (copetal B C A).card + (copetal C A B).card := by
  classical
  have dis1 : Disjoint (heart A B C) (petal A B C) := by
    rw [Finset.disjoint_left]
    intro x h g
    simp [heart,petal] at h g
    tauto
  have dis2 : Disjoint (heart A B C ∪ petal A B C) (copetal B C A) := by
    rw [Finset.disjoint_left]
    intro x h g
    simp [heart,petal,copetal] at h g
    tauto
  have dis3 : Disjoint ((heart A B C ∪ petal A B C) ∪ copetal B C A) (copetal C A B) := by
    rw [Finset.disjoint_left]
    intro x h g
    simp [heart,petal,copetal] at h g
    tauto
  calc
    _ = _ := congrArg Finset.card (decomposition A B C)
    _ = _ := by rw [Finset.card_union_of_disjoint dis3,Finset.card_union_of_disjoint dis2,
      Finset.card_union_of_disjoint dis1]

theorem heart_cyclic (A B C : Finset V) : heart A B C = heart B C A := by
  ext x
  simp [heart]
  tauto

private theorem petal_or_copetal_nil {H : V → V → Prop} (hH : Oriented H)
    (A B C : Finset V)
    (ab : ∀ x ∈ A \ B, ∀ y ∈ B \ A, H x y)
    (ca : ∀ x ∈ C \ A, ∀ y ∈ A \ C, H x y) :
    petal A B C = ∅ ∨ copetal A B C = ∅ := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨x,hx⟩ := hn.1
  obtain ⟨y,hy⟩ := hn.2
  simp [petal,copetal] at hx hy
  exact hH.2 x y
    (ab x (Finset.mem_sdiff.mpr ⟨hx.1,hx.2.1⟩)
       y (Finset.mem_sdiff.mpr ⟨hy.1.1,hy.2⟩))
    (ca y (Finset.mem_sdiff.mpr ⟨hy.1.2,hy.2⟩)
       x (Finset.mem_sdiff.mpr ⟨hx.1,hx.2.2⟩))

/-- A cyclic triangle of equal-size sets whose ordered differences are joined
by complete cuts is a sunflower or a complementary sunflower. -/
theorem cyclic_mass_dichotomy {H : V → V → Prop} (hH : Oriented H)
    (A B C : Finset V) (ne : A ≠ B) (abmass : A.card = B.card) (bcmass : B.card = C.card)
    (ab : ∀ x ∈ A \ B, ∀ y ∈ B \ A, H x y)
    (bc : ∀ x ∈ B \ C, ∀ y ∈ C \ B, H x y)
    (ca : ∀ x ∈ C \ A, ∀ y ∈ A \ C, H x y) :
    (∃ d : ℕ, 0 < d ∧
      (petal A B C).card = d ∧ (petal B C A).card = d ∧ (petal C A B).card = d ∧
      copetal A B C = ∅ ∧ copetal B C A = ∅ ∧ copetal C A B = ∅) ∨
    (∃ d : ℕ, 0 < d ∧
      (copetal A B C).card = d ∧ (copetal B C A).card = d ∧ (copetal C A B).card = d ∧
      petal A B C = ∅ ∧ petal B C A = ∅ ∧ petal C A B = ∅) := by
  classical
  have ma := mass A B C
  have mb := mass B C A
  have mc := mass C A B
  rw [← heart_cyclic A B C] at mb
  rw [← heart_cyclic B C A,← heart_cyclic A B C] at mc
  have p := petal_or_copetal_nil hH A B C ab ca
  have q := petal_or_copetal_nil hH B C A bc ab
  have r := petal_or_copetal_nil hH C A B ca bc
  have ne' : (petal A B C).card ≠ 0 ∨ (copetal A B C).card ≠ 0 := by
    by_contra! h
    have mb' : (petal B C A).card = (copetal B C A).card := by omega
    have mc' : (petal C A B).card = (copetal C A B).card := by omega
    have e₁ : (petal B C A).card = 0 := by
      rcases q with eq|eq
      · simp [eq]
      · simp [mb',eq]
    have e₂ := mb'.symm.trans e₁
    have e₃ : (petal C A B).card = 0 := by
      rcases r with eq|eq
      · simp [eq]
      · simp [mc',eq]
    have e₄ := mc'.symm.trans e₃
    apply ne
    have eqA := decomposition A B C
    have eqB := decomposition B C A
    simp only [← heart_cyclic A B C,Finset.card_eq_zero.mp h.1,Finset.card_eq_zero.mp h.2,
      Finset.card_eq_zero.mp e₁,Finset.card_eq_zero.mp e₂,Finset.card_eq_zero.mp e₄,
      Finset.union_empty] at eqA eqB
    exact eqA.trans eqB.symm
  rcases ne' with pa|qa
  · have ea : copetal A B C = ∅ := p.resolve_left (by simpa using pa)
    have eb : copetal B C A = ∅ := by
      rcases q with h'|h'
      · exfalso
        simp only [h',ea,Finset.card_empty] at *
        omega
      · exact h'
    have ec : copetal C A B = ∅ := by
      rcases r with h'|h'
      · exfalso
        simp only [h',ea,Finset.card_empty] at *
        omega
      · exact h'
    simp only [ea,eb,ec,Finset.card_empty] at ma mb mc
    exact Or.inl ⟨_,by omega,rfl,by omega,by omega,ea,eb,ec⟩
  · have ea : petal A B C = ∅ := p.resolve_right (by simpa using qa)
    have eb : petal B C A = ∅ := by
      rcases q with h'|h'
      · exact h'
      · exfalso
        simp only [h',ea,Finset.card_empty] at *
        omega
    have ec : petal C A B = ∅ := by
      rcases r with h'|h'
      · exact h'
      · exfalso
        simp only [h',ea,Finset.card_empty] at *
        omega
    simp only [ea,eb,ec,Finset.card_empty] at ma mb mc
    exact Or.inr ⟨_,by omega,rfl,by omega,by omega,ea,eb,ec⟩

end LargePetals

end OrientedBlowup

namespace OrientedBlowup.LargeRole

variable {V : Type*}

theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i

theorem third_index (a b c d : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (da : d ≠ a) (db : d ≠ b) : d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- If every petal is omitted away from its own card and an omission never
mixes distinct petals, then the three whole petals are omitted by one of
the two cyclic assignments. -/
theorem whole_petal_omissions (P : Fin 3 → V → Prop) (O : Fin 3 → V → Prop)
    (inh : ∀ i, ∃ x, P i x)
    (neverOwn : ∀ i x, P i x → ¬ O i x)
    (cover : ∀ i x, P i x → ∃ j, O j x)
    (nomix : ∀ i j k x y, i ≠ j → P i x → P j y → O k x → ¬ O k y) :
    (∀ x, (P 0 x → O 1 x) ∧ (P 1 x → O 2 x) ∧ (P 2 x → O 0 x)) ∨
    (∀ x, (P 0 x → O 2 x) ∧ (P 1 x → O 0 x) ∧ (P 2 x → O 1 x)) := by
  have cycle (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (x : V) (xa : P a x) (xb : O b x) :
      ∀ y, (P a y → O b y) ∧ (P b y → O c y) ∧ (P c y → O a y) := by
    have ca (y : V) (hy : P c y) : O a y := by
      obtain ⟨j,hj⟩ := cover c y hy
      have ja : j = a := third_index b c a j bc ab.symm ac.symm
        (fun e => nomix a c b x y ac xa hy xb (e ▸ hj))
        (fun e => neverOwn c y hy (e ▸ hj))
      exact ja ▸ hj
    obtain ⟨y,hy⟩ := inh c
    have bc' (z : V) (hz : P b z) : O c z := by
      obtain ⟨j,hj⟩ := cover b z hz
      have jc : j = c := third_index a b c j ab ac bc
        (fun e => nomix c b a y z bc.symm hy hz (ca y hy) (e ▸ hj))
        (fun e => neverOwn b z hz (e ▸ hj))
      exact jc ▸ hj
    obtain ⟨z,hz⟩ := inh b
    have ab' (u : V) (hu : P a u) : O b u := by
      obtain ⟨j,hj⟩ := cover a u hu
      have jb : j = b := third_index a c b j ac ab bc.symm
        (fun e => neverOwn a u hu (e ▸ hj))
        (fun e => nomix b a c z u ab.symm hz hu (bc' z hz) (e ▸ hj))
      exact jb ▸ hj
    exact fun y => ⟨ab' y,bc' y,ca y⟩
  obtain ⟨x,hx⟩ := inh 0
  obtain ⟨i,hi⟩ := cover 0 x hx
  rcases three_cases i with rfl|rfl|rfl
  · exact (neverOwn 0 x hx hi).elim
  · exact Or.inl (cycle 0 1 2 (by decide) (by decide) (by decide) x hx hi)
  · have hh := cycle 0 2 1 (by decide) (by decide) (by decide) x hx hi
    exact Or.inr fun y => ⟨(hh y).1,(hh y).2.2,(hh y).2.1⟩

end OrientedBlowup.LargeRole

namespace OrientedBlowup.LargeRole

variable {V : Type*}

structure Directions (C D : V → LargeRole) : Prop where
  step : ∀ v, Step (C v) (D v)
  noBigSwap : ∀ x y, C x = .big → D x = .omit → C y = .omit → D y = .big → False

def Compared (b : Bool) (E C : V → LargeRole) : Prop :=
  if b then Directions E C else Directions C E

theorem compared_status {b : Bool} {E C : V → LargeRole} (h : Compared b E C) (v : V) :
    against b (E v) (C v) := by
  cases b <;> exact h.step v

/-- External-family seam after obtaining the canonical B,L,W sunflower:
a common big vertex cannot be omitted, for any of the eight masks. -/
theorem canonical_sunflower_common_not_omitted {H : V → V → Prop}
    (C₀ C₁ C₂ E : V → LargeRole) (p q r : Bool)
    (e₀ : Compared p E C₀) (e₁ : Compared q E C₁) (e₂ : Compared r E C₂)
    (free : ∀ a b, E a = .omit → E b = .omit → ¬ H a b)
    (x a b c : V)
    (xx : C₀ x = .big)
    (a₀ : C₀ a = .big) (a₁ : C₁ a = .left) (a₂ : C₂ a = .omit)
    (b₀ : C₀ b = .omit) (b₁ : C₁ b = .big) (b₂ : C₂ b = .left)
    (c₀ : C₀ c = .left) (c₁ : C₁ c = .omit) (c₂ : C₂ c = .big)
    (ab : H a b) (ax : H a x) (bx : H b x) (cx : H c x) : E x ≠ .omit := by
  intro ex
  have ea₀ := compared_status e₀ a
  have ea₁ := compared_status e₁ a
  have ea₂ := compared_status e₂ a
  have eb₀ := compared_status e₀ b
  have eb₁ := compared_status e₁ b
  have eb₂ := compared_status e₂ b
  have ec₀ := compared_status e₀ c
  have ec₁ := compared_status e₁ c
  have ec₂ := compared_status e₂ c
  rw [a₀] at ea₀
  rw [a₁] at ea₁
  rw [a₂] at ea₂
  rw [b₀] at eb₀
  rw [b₁] at eb₁
  rw [b₂] at eb₂
  rw [c₀] at ec₀
  rw [c₁] at ec₁
  rw [c₂] at ec₂
  by_cases same : p = q ∧ q = r
  · have eq := same.1
    have eq' := same.2
    subst q
    subst r
    cases p
    · have ha := BLo_external_none (E a) ea₀ ea₁ ea₂
      have hb := BLo_external_none (E b) eb₁ eb₂ eb₀
      exact free a b ha hb ab
    · have hb := BLo_external_all (E b) eb₁ eb₂ eb₀
      exact e₀.noBigSwap b x hb b₀ ex xx
  · rcases BLo_external_mixed p q r (E a) (E b) (E c) same
        ea₀ ea₁ ea₂ eb₀ eb₁ eb₂ ec₀ ec₁ ec₂ with h|h|h
    · exact free a x h ex ax
    · exact free b x h ex bx
    · exact free c x h ex cx

end OrientedBlowup.LargeRole

namespace OrientedBlowup.LargeRole

variable {V : Type*}

def SingleBig (C D E : V → LargeRole) (x : V) : Prop :=
  C x = .big ∧ D x ≠ .big ∧ E x ≠ .big

def DoubleBig (C D E : V → LargeRole) (x : V) : Prop :=
  C x ≠ .big ∧ D x = .big ∧ E x = .big

structure OnArc (H : V → V → Prop) (C D : V → LargeRole) : Prop where
  roles : Directions C D
  cut : ∀ x y, C x = .big → D x ≠ .big → C y ≠ .big → D y = .big → H x y

structure OmissionIndependent (H : V → V → Prop) (C : V → LargeRole) : Prop where
  independent : ∀ x y, C x = .omit → C y = .omit → ¬ H x y

private theorem slot_once_big {C D E : V → LargeRole} (cd : Directions C D)
    (de : Directions D E) (ec : Directions E C) {x : V} (hx : SingleBig C D E x) :
    (D x = .left ∧ E x = .omit) ∨ (D x = .omit ∧ E x = .right) ∨
      (D x = .omit ∧ E x = .omit) :=
  once_big (D x) (E x) (hx.1 ▸ cd.step x) (de.step x) (hx.1 ▸ ec.step x) hx.2.1 hx.2.2

private theorem single_big_not_two_omits {H : V → V → Prop} {C D E : V → LargeRole}
    (cd : OnArc H C D) (de : OnArc H D E) (ec : OnArc H E C)
    (free : OmissionIndependent H E) (other : ∃ y, SingleBig D E C y)
    {x : V} (hx : SingleBig C D E x) (hd : D x = .omit) (he : E x = .omit) : False := by
  obtain ⟨y,hy⟩ := other
  have arc := cd.cut x y hx.1 hx.2.1 hy.2.2 hy.1
  have avoid : E y ≠ .omit := fun h => free.independent x y he h arc
  have forms := slot_once_big de.roles ec.roles cd.roles hy
  have cy : C y = .omit := by
    rcases forms with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
    · exact r
    · exact (avoid l).elim
    · exact (avoid l).elim
  exact cd.roles.noBigSwap x y hx.1 hd cy hy.1

theorem complementary_petals_impossible {H : V → V → Prop} {C D E : V → LargeRole}
    (cd : OnArc H C D) (de : OnArc H D E) (ec : OnArc H E C)
    (x y : V) (xC : DoubleBig C D E x) (yD : DoubleBig D E C y) : False := by
  have cx := ec.roles.step x
  have dx := cd.roles.step x
  have dy := cd.roles.step y
  have ey := de.roles.step y
  rw [xC.2.2] at cx
  rw [xC.2.1] at dx
  rw [yD.2.2] at dy
  rw [yD.2.1] at ey
  exact cd.roles.noBigSwap y x yD.2.2 (two_steps_between_big _ dy ey yD.1)
    (two_steps_between_big _ cx dx xC.1) xC.2.1

/-- The two possible role rotations in a sunflower triangle, after ruling
out a vertex omitted in two of the three copies. -/
theorem single_big_uniform_rotation {H : V → V → Prop} {C D E : V → LargeRole}
    (cd : OnArc H C D) (de : OnArc H D E) (ec : OnArc H E C)
    (fC : OmissionIndependent H C) (fD : OmissionIndependent H D) (fE : OmissionIndependent H E)
    (sC : ∃ x, SingleBig C D E x) (sD : ∃ x, SingleBig D E C x)
    (sE : ∃ x, SingleBig E C D x) :
    (∀ x, (SingleBig C D E x → D x = .left ∧ E x = .omit) ∧
          (SingleBig D E C x → E x = .left ∧ C x = .omit) ∧
          (SingleBig E C D x → C x = .left ∧ D x = .omit)) ∨
    (∀ x, (SingleBig C D E x → D x = .omit ∧ E x = .right) ∧
          (SingleBig D E C x → E x = .omit ∧ C x = .right) ∧
          (SingleBig E C D x → C x = .omit ∧ D x = .right)) := by
  have shape {A B K : V → LargeRole} (ab : OnArc H A B) (bk : OnArc H B K)
      (ka : OnArc H K A) (f : OmissionIndependent H K) (z : ∃ y, SingleBig B K A y)
      (x : V) (hx : SingleBig A B K x) :
      (B x = .left ∧ K x = .omit) ∨ (B x = .omit ∧ K x = .right) := by
    rcases slot_once_big ab.roles bk.roles ka.roles hx with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (single_big_not_two_omits ab bk ka f z hx h.1 h.2).elim
  have shC := shape cd de ec fE sD
  have shD := shape de ec cd fC sE
  have shE := shape ec cd de fD sC
  let P (i : Fin 3) : V → Prop :=
    if i = 0 then SingleBig C D E else if i = 1 then SingleBig D E C else SingleBig E C D
  let O (i : Fin 3) (x : V) : Prop :=
    if i = 0 then C x = .omit else if i = 1 then D x = .omit else E x = .omit
  have p0 (x : V) : P 0 x ↔ SingleBig C D E x := Iff.rfl
  have p1 (x : V) : P 1 x ↔ SingleBig D E C x := Iff.rfl
  have p2 (x : V) : P 2 x ↔ SingleBig E C D x := Iff.rfl
  have o0 (x : V) : O 0 x ↔ C x = .omit := Iff.rfl
  have o1 (x : V) : O 1 x ↔ D x = .omit := Iff.rfl
  have o2 (x : V) : O 2 x ↔ E x = .omit := Iff.rfl
  have some : ∀ i, ∃ x, P i x := by
    intro i
    fin_cases i
    · exact sC
    · exact sD
    · exact sE
  have never : ∀ i x, P i x → ¬ O i x := by
    intro i x hx hx'
    fin_cases i
    · exact (by decide : LargeRole.big ≠ .omit) (hx.1.symm.trans hx')
    · exact (by decide : LargeRole.big ≠ .omit) (hx.1.symm.trans hx')
    · exact (by decide : LargeRole.big ≠ .omit) (hx.1.symm.trans hx')
  have cover : ∀ i x, P i x → ∃ j, O j x := by
    intro i x hx
    fin_cases i
    · rcases shC x hx with h|h
      · exact ⟨2,h.2⟩
      · exact ⟨1,h.1⟩
    · rcases shD x hx with h|h
      · exact ⟨0,h.2⟩
      · exact ⟨2,h.1⟩
    · rcases shE x hx with h|h
      · exact ⟨1,h.2⟩
      · exact ⟨0,h.1⟩
  have nm (i j k : Fin 3) (x y : V) (ij : i ≠ j) (hx : P i x) (hy : P j y)
      (ox : O k x) (oy : O k y) : False := by
    have hc (z l : V) (h : H z l) (az : O k z) (al : O k l) : False := by
      fin_cases k
      · exact fC.independent z l az al h
      · exact fD.independent z l az al h
      · exact fE.independent z l az al h
    fin_cases i <;> fin_cases j
    · exact ij rfl
    · exact hc x y (cd.cut x y hx.1 hx.2.1 hy.2.2 hy.1) ox oy
    · exact hc y x (ec.cut y x hy.1 hy.2.1 hx.2.2 hx.1) oy ox
    · exact hc y x (cd.cut y x hy.1 hy.2.1 hx.2.2 hx.1) oy ox
    · exact ij rfl
    · exact hc x y (de.cut x y hx.1 hx.2.1 hy.2.2 hy.1) ox oy
    · exact hc x y (ec.cut x y hx.1 hx.2.1 hy.2.2 hy.1) ox oy
    · exact hc y x (de.cut y x hy.1 hy.2.1 hx.2.2 hx.1) oy ox
    · exact ij rfl
  rcases whole_petal_omissions P O some never cover nm with rot|rot
  · right
    intro x
    have rr := rot x
    exact ⟨fun h => (shC x h).resolve_left (fun g => (by decide : LargeRole.left ≠ .omit)
      (g.1.symm.trans (rr.1 h))), fun h => (shD x h).resolve_left (fun g =>
      (by decide : LargeRole.left ≠ .omit) (g.1.symm.trans (rr.2.1 h))), fun h =>
      (shE x h).resolve_left (fun g => (by decide : LargeRole.left ≠ .omit)
        (g.1.symm.trans (rr.2.2 h)))⟩
  · left
    intro x
    have rr := rot x
    exact ⟨fun h => (shC x h).resolve_right (fun g => (by decide : LargeRole.right ≠ .omit)
      (g.2.symm.trans (rr.1 h))), fun h => (shD x h).resolve_right (fun g =>
      (by decide : LargeRole.right ≠ .omit) (g.2.symm.trans (rr.2.1 h))), fun h =>
      (shE x h).resolve_right (fun g => (by decide : LargeRole.right ≠ .omit)
        (g.2.symm.trans (rr.2.2 h)))⟩

end OrientedBlowup.LargeRole

namespace OrientedBlowup.LargeRole

variable {V : Type*}

def reverse : LargeRole → LargeRole
  | .left => .right | .right => .left | .big => .big | .omit => .omit

theorem reverse_step (a b : LargeRole) : Step a b ↔ Step (reverse b) (reverse a) :=
  (by decide : ∀ a b, Step a b ↔ Step (reverse b) (reverse a)) a b

private theorem reverse_big (a : LargeRole) : reverse a = .big ↔ a = .big :=
  (by decide : ∀ a, reverse a = .big ↔ a = .big) a

private theorem reverse_omit (a : LargeRole) : reverse a = .omit ↔ a = .omit :=
  (by decide : ∀ a, reverse a = .omit ↔ a = .omit) a

theorem Directions.reverse_roles {C D : V → LargeRole} (h : Directions C D) :
    Directions (reverse ∘ D) (reverse ∘ C) := by
  refine ⟨fun x => (reverse_step _ _).mp (h.step x),?_⟩
  intro x y dx cx dy cy
  exact h.noBigSwap y x ((reverse_big _).mp cy) ((reverse_omit _).mp dy)
    ((reverse_omit _).mp cx) ((reverse_big _).mp dx)

theorem Compared.reverse_roles {b : Bool} {E C : V → LargeRole} (h : Compared b E C) :
    Compared (!b) (reverse ∘ E) (reverse ∘ C) := by
  cases b
  · exact Directions.reverse_roles h
  · exact Directions.reverse_roles h

theorem canonical_right_sunflower_common_not_omitted {H : V → V → Prop}
    (C₀ C₁ C₂ E : V → LargeRole) (p q r : Bool)
    (e₀ : Compared p E C₀) (e₁ : Compared q E C₁) (e₂ : Compared r E C₂)
    (free : ∀ a b, E a = .omit → E b = .omit → ¬ H a b)
    (x a b c : V)
    (xx : C₀ x = .big)
    (a₀ : C₀ a = .big) (a₁ : C₁ a = .omit) (a₂ : C₂ a = .right)
    (b₀ : C₀ b = .right) (b₁ : C₁ b = .big) (b₂ : C₂ b = .omit)
    (c₀ : C₀ c = .omit) (c₁ : C₁ c = .right) (c₂ : C₂ c = .big)
    (ca : H c a) (xa : H x a) (xb : H x b) (xc : H x c) : E x ≠ .omit := by
  intro hex
  have hh := canonical_sunflower_common_not_omitted (H := fun a b => H b a)
    (reverse ∘ C₀) (reverse ∘ C₂) (reverse ∘ C₁) (reverse ∘ E) (!p) (!r) (!q)
    e₀.reverse_roles e₂.reverse_roles e₁.reverse_roles
    (fun a b ha hb => free b a ((reverse_omit _).mp hb) ((reverse_omit _).mp ha))
    x a c b (by simp [reverse,xx])
    (by simp [reverse,a₀]) (by simp [reverse,a₂])
    (by simp [reverse,a₁]) (by simp [reverse,c₀])
    (by simp [reverse,c₂]) (by simp [reverse,c₁])
    (by simp [reverse,b₀]) (by simp [reverse,b₂])
    (by simp [reverse,b₁]) ca xa xc xb
  exact hh ((reverse_omit _).mpr hex)

end OrientedBlowup.LargeRole

namespace OrientedBlowup

open LargeRole LargePetals

variable {V F : Type*} [DecidableEq V]

/-- A directed triangle of dominant-part families would force a common
vertex which no copy can omit. This abstract core assumes only the
rank-comparison transition rules, exact sizes, and the original arcs. -/
theorem dominant_triangle_forbidden {H : V → V → Prop} (hH : Oriented H)
    (part : F → Finset V) (role : F → V → LargeRole)
    (member : ∀ A x, x ∈ part A ↔ role A x = .big)
    (free : ∀ A, OmissionIndependent H (role A))
    (cross : ∀ A x y, (role A x = .left ∧ role A y = .big) ∨
      (role A x = .big ∧ role A y = .right) → H x y)
    (comp : ∀ A B, part A ≠ part B → ∃ p : Bool, Compared p (role A) (role B))
    (avoid : ∀ x, ∃ E, role E x = .omit)
    (C₀ C₁ C₂ : F)
    (n₀₁ : part C₀ ≠ part C₁)
    (sizes₀₁ : (part C₀).card = (part C₁).card)
    (sizes₁₂ : (part C₁).card = (part C₂).card)
    (small : (part C₀ \ part C₁).card < (part C₀).card)
    (c₀₁ : OnArc H (role C₀) (role C₁)) (c₁₂ : OnArc H (role C₁) (role C₂))
    (c₂₀ : OnArc H (role C₂) (role C₀)) : False := by
  classical
  have diff {A B : F} (h : OnArc H (role A) (role B)) :
      ∀ x ∈ part A \ part B, ∀ y ∈ part B \ part A, H x y := by
    intro x hx y hy
    exact h.cut x y ((member A x).mp (Finset.mem_sdiff.mp hx).1)
      (fun hh => (Finset.mem_sdiff.mp hx).2 ((member B x).mpr hh))
      (fun hh => (Finset.mem_sdiff.mp hy).2 ((member A y).mpr hh))
      ((member B y).mp (Finset.mem_sdiff.mp hy).1)
  have pet {A B C : F} {x : V} :
      x ∈ petal (part A) (part B) (part C) → SingleBig (role A) (role B) (role C) x := by
    simp [petal,SingleBig,member]
  have cpet {A B C : F} {x : V} :
      x ∈ copetal (part A) (part B) (part C) → DoubleBig (role A) (role B) (role C) x := by
    simp [copetal,DoubleBig,member]
    tauto
  rcases cyclic_mass_dichotomy hH (part C₀) (part C₁) (part C₂) n₀₁ sizes₀₁ sizes₁₂
      (diff c₀₁) (diff c₁₂) (diff c₂₀) with
    ⟨d,hd,pa,pb,pc,qa,qb,qc⟩ | ⟨d,hd,qa,qb,qc,pa,pb,pc⟩
  · have heart_nonempty : (heart (part C₀) (part C₁) (part C₂)).Nonempty := by
      by_contra hn
      have e : part C₀ \ part C₁ = part C₀ := by
        ext x
        simp only [Finset.mem_sdiff]
        refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
        intro hx₁
        by_cases hx₂ : x ∈ part C₂
        · exact hn ⟨x,by simp [heart,h,hx₁,hx₂]⟩
        · have zz : x ∈ copetal (part C₂) (part C₀) (part C₁) := by
            simp [copetal,h,hx₁,hx₂]
          simp [qc] at zz
      rw [e] at small
      exact (lt_irrefl _) small
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (pa.symm ▸ hd)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (pb.symm ▸ hd)
    obtain ⟨c,hc⟩ := Finset.card_pos.mp (pc.symm ▸ hd)
    have sa := pet ha
    have sb := pet hb
    have sc := pet hc
    obtain ⟨x,hx⟩ := heart_nonempty
    simp only [heart,Finset.mem_inter] at hx
    have x₀ := (member C₀ x).mp hx.1.1
    have x₁ := (member C₁ x).mp hx.1.2
    have x₂ := (member C₂ x).mp hx.2
    obtain ⟨E,ex⟩ := avoid x
    have get (U : F) (hx : x ∈ part U) : ∃ p, Compared p (role E) (role U) := by
      apply comp E U
      intro eq
      exact (by decide : LargeRole.omit ≠ .big) (ex.symm.trans ((member E x).mp (eq.symm ▸ hx)))
    obtain ⟨p,hp⟩ := get C₀ hx.1.1
    obtain ⟨q,hq⟩ := get C₁ hx.1.2
    obtain ⟨r,hr⟩ := get C₂ hx.2
    have ab := c₀₁.cut a b sa.1 sa.2.1 sb.2.2 sb.1
    have ca := c₂₀.cut c a sc.1 sc.2.1 sa.2.2 sa.1
    rcases single_big_uniform_rotation c₀₁ c₁₂ c₂₀ (free C₀) (free C₁) (free C₂)
      ⟨a,sa⟩ ⟨b,sb⟩ ⟨c,sc⟩ with hl|hr'
    · have ha' := (hl a).1 sa
      have hb' := (hl b).2.1 sb
      have hc' := (hl c).2.2 sc
      exact (canonical_sunflower_common_not_omitted (role C₀) (role C₁) (role C₂) (role E)
        p q r hp hq hr (free E).independent x a b c x₀
        sa.1 ha'.1 ha'.2 hb'.2 sb.1 hb'.1 hc'.1 hc'.2 sc.1 ab
        (cross C₁ a x (Or.inl ⟨ha'.1,x₁⟩)) (cross C₂ b x (Or.inl ⟨hb'.1,x₂⟩))
        (cross C₀ c x (Or.inl ⟨hc'.1,x₀⟩))) ex
    · have ha' := (hr' a).1 sa
      have hb' := (hr' b).2.1 sb
      have hc' := (hr' c).2.2 sc
      exact (canonical_right_sunflower_common_not_omitted (role C₀) (role C₁) (role C₂) (role E)
        p q r hp hq hr (free E).independent x a b c x₀
        sa.1 ha'.1 ha'.2 hb'.2 sb.1 hb'.1 hc'.1 hc'.2 sc.1 ca
        (cross C₂ x a (Or.inr ⟨x₂,ha'.2⟩)) (cross C₀ x b (Or.inr ⟨x₀,hb'.2⟩))
        (cross C₁ x c (Or.inr ⟨x₁,hc'.2⟩))) ex
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (qa.symm ▸ hd)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (qb.symm ▸ hd)
    exact complementary_petals_impossible c₀₁ c₁₂ c₂₀ x y (cpet hx) (cpet hy)

end OrientedBlowup

#print axioms OrientedBlowup.LargePetals.cyclic_mass_dichotomy
#print axioms OrientedBlowup.LargeRole.whole_petal_omissions
#print axioms OrientedBlowup.LargeRole.single_big_uniform_rotation
#print axioms OrientedBlowup.LargeRole.canonical_sunflower_common_not_omitted
#print axioms OrientedBlowup.dominant_triangle_forbidden

namespace OrientedBlowup

open LargeRole

variable {V F : Type*} [DecidableEq V]

/-- Abstract linear-order exclusion, using equality of the unaffected cut
when a copy loses or gains a vertex in its large class. -/
theorem dominant_endpoints_forbidden {H : V → V → Prop}
    (part : F → Finset V) (role : F → V → LargeRole)
    (member : ∀ A x, x ∈ part A ↔ role A x = .big)
    (cross : ∀ A x y, (role A x = .left ∧ role A y = .big) ∨
      (role A x = .big ∧ role A y = .right) → H x y)
    (rigid : ∀ E x, role E x = .omit →
      (∀ y, role E y = .left → H y x) → (∀ y, role E y = .right → H x y) → False)
    (avoid : ∀ x, ∃ E, role E x = .omit)
    (goes : F → F → Prop)
    (lose : ∀ C D x, goes C D → role C x = .big → role D x = .omit →
      ∀ y, role C y = .left ↔ role D y = .left)
    (gain : ∀ C D x, goes C D → role C x = .omit → role D x = .big →
      ∀ y, role C y = .right ↔ role D y = .right)
    (First Last : F)
    (span : ∀ D, part First ≠ part D → part D ≠ part Last → goes First D ∧ goes D Last)
    (common : (part First ∩ part Last).Nonempty) : False := by
  obtain ⟨x,hx⟩ := common
  obtain ⟨hf,hl⟩ := Finset.mem_inter.mp hx
  have bf := (member First x).mp hf
  have bl := (member Last x).mp hl
  obtain ⟨D,hd⟩ := avoid x
  have ne₁ : part First ≠ part D := fun e => (by decide : LargeRole.omit ≠ .big)
    (hd.symm.trans ((member D x).mp (e ▸ hf)))
  have ne₂ : part D ≠ part Last := fun e => (by decide : LargeRole.omit ≠ .big)
    (hd.symm.trans ((member D x).mp (e.symm ▸ hl)))
  obtain ⟨fd,dl⟩ := span D ne₁ ne₂
  exact rigid D x hd
    (fun y hy => cross First y x (Or.inl ⟨(lose First D x fd bf hd y).mpr hy,bf⟩))
    (fun y hy => cross Last x y (Or.inr ⟨bl,(gain D Last x dl hd bl y).mp hy⟩))

section FiniteOrder

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Any finite transitive tournament has a first and last vertex. -/
theorem finite_tournament_extremes {A : J → J → Prop} (ht : Tournament A)
    (tr : ∀ x y z, A x y → A y z → A x z) [Nonempty J] :
    ∃ a b, (∀ x ≠ a, A a x) ∧ (∀ x ≠ b, A x b) := by
  classical
  have first {A : J → J → Prop} (ht : Tournament A)
      (tr : ∀ x y z, A x y → A y z → A x z) (S : Finset J) (hn : S.Nonempty) :
      ∃ a ∈ S, ∀ x ∈ S, x ≠ a → A a x := by
    induction S using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hn).elim
    | @insert a S ha ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨b,hb,hb'⟩ := ih hs
        have ne : a ≠ b := fun e => ha (e.symm ▸ hb)
        rcases ht.2 a b ne with ab|ba
        · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
          intro x hx xn
          have xs := (Finset.mem_insert.mp hx).resolve_left xn
          by_cases xb : x = b
          · exact xb.symm ▸ ab
          · exact tr a b x ab (hb' x xs xb)
        · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
          intro x hx xn
          rcases Finset.mem_insert.mp hx with ex|xs
          · exact ex.symm ▸ ba
          · exact hb' x xs xn
      · have e := Finset.not_nonempty_iff_eq_empty.mp hs
        subst S
        refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro x hx xn
        exact (xn (Finset.mem_singleton.mp hx)).elim
  have dual : Tournament (fun x y => A y x) :=
    ⟨⟨ht.1.1,fun x y h => ht.1.2 y x h⟩,
      fun x y ne => (ht.2 x y ne).symm⟩
  obtain ⟨a,_,ha⟩ := first ht tr Finset.univ Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := first dual (fun x y z h g => tr z y x g h) Finset.univ Finset.univ_nonempty
  exact ⟨a,b,fun x => ha x (Finset.mem_univ _),fun x => hb x (Finset.mem_univ _)⟩

omit [Fintype J] [DecidableEq J] in
theorem transitive_of_no_tournament_triangle {A : J → J → Prop} (ht : Tournament A)
    (cycle : ∀ x y z, A x y → A y z → A z x → False) :
    ∀ x y z, A x y → A y z → A x z := by
  intro x y z a b
  have ne : x ≠ z := fun e => ht.1.2 x y a (e.symm ▸ b)
  exact (ht.2 x z ne).resolve_right (cycle x y z a b)

end FiniteOrder

end OrientedBlowup

#print axioms OrientedBlowup.dominant_endpoints_forbidden
#print axioms OrientedBlowup.finite_tournament_extremes

namespace OrientedBlowup

open LargeRole

variable {V F : Type*} [DecidableEq V]

/-- Direction on distinct candidate big parts, intrinsic to the two sets. -/
def largePartArc (H : V → V → Prop) (A B : Finset V) : Prop :=
  A ≠ B ∧ ∀ x ∈ A \ B, ∀ y ∈ B \ A, H x y

theorem largePartArc_asymm {H : V → V → Prop} (hH : Oriented H)
    {A B : Finset V} (equal : A.card = B.card) (ab : largePartArc H A B)
    (ba : largePartArc H B A) : False := by
  classical
  have some (P Q : Finset V) (ne : P ≠ Q) (eq : P.card = Q.card) :
      (P \ Q).Nonempty := by
    by_contra hn
    apply ne
    apply Finset.eq_of_subset_of_card_le _ eq.ge
    intro x hx
    by_contra hn'
    exact hn ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn'⟩⟩
  obtain ⟨x,hx⟩ := some A B ab.1 equal
  obtain ⟨y,hy⟩ := some B A ba.1 equal.symm
  exact hH.2 x y (ab.2 x hx y hy) (ba.2 y hy x hx)

/-- Abstract dominant-family obstruction, ready to consume the literal
prefix-rank comparison and maximal completion lemmas. -/
theorem dominant_families_impossible [Finite F] [Nonempty F]
    {H : V → V → Prop} (hH : Oriented H)
    (part : F → Finset V) (role : F → V → LargeRole)
    (member : ∀ A x, x ∈ part A ↔ role A x = .big)
    (weights : ∀ A B, (part A).card = (part B).card)
    (small : ∀ A B, (part A \ part B).card < (part A).card)
    (free : ∀ A, OmissionIndependent H (role A))
    (cross : ∀ A x y, (role A x = .left ∧ role A y = .big) ∨
      (role A x = .big ∧ role A y = .right) → H x y)
    (direction : ∀ A B, part A ≠ part B →
      largePartArc H (part A) (part B) ∨ largePartArc H (part B) (part A))
    (flow : ∀ A B, largePartArc H (part A) (part B) → OnArc H (role A) (role B))
    (lose : ∀ C D x, largePartArc H (part C) (part D) → role C x = .big → role D x = .omit →
      ∀ y, role C y = .left ↔ role D y = .left)
    (gain : ∀ C D x, largePartArc H (part C) (part D) → role C x = .omit → role D x = .big →
      ∀ y, role C y = .right ↔ role D y = .right)
    (rigid : ∀ E x, role E x = .omit →
      (∀ y, role E y = .left → H y x) → (∀ y, role E y = .right → H x y) → False)
    (avoid : ∀ x, ∃ E, role E x = .omit) : False := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let fams : Finset (Finset V) := Finset.univ.image part
  let J := ↥fams
  have reps (A : J) : ∃ U, part U = A.val := by
    obtain ⟨U,_,hu⟩ := Finset.mem_image.mp A.property
    exact ⟨U,hu⟩
  let rep (A : J) : F := Classical.choose (reps A)
  have erep (A : J) : part (rep A) = A.val := Classical.choose_spec (reps A)
  let a (A B : J) := largePartArc H A.val B.val
  have toc : Tournament a := by
    refine ⟨⟨fun A h => h.1 rfl,?_⟩,?_⟩
    · intro A B h k
      have mass := weights (rep A) (rep B)
      rw [erep,erep] at mass
      exact largePartArc_asymm hH mass h k
    · intro A B ne
      have h := direction (rep A) (rep B) (fun e => ne (Subtype.ext ((erep A).symm.trans (e.trans (erep B)))))
      simpa only [erep] using h
  have cmp (X Y : F) (ne : part X ≠ part Y) : ∃ p, Compared p (role X) (role Y) := by
    rcases direction X Y ne with h|h
    · exact ⟨true,(flow X Y h).roles⟩
    · exact ⟨false,(flow Y X h).roles⟩
  have go {A B : J} (h : a A B) : largePartArc H (part (rep A)) (part (rep B)) := by
    rwa [erep,erep]
  have noCycle (A B C : J) (ab : a A B) (bc : a B C) (ca : a C A) : False :=
    dominant_triangle_forbidden hH part role member free cross cmp avoid (rep A) (rep B) (rep C)
      (go ab).1 (weights _ _) (weights _ _) (small _ _) (flow _ _ (go ab))
      (flow _ _ (go bc)) (flow _ _ (go ca))
  let : Nonempty J := ⟨⟨part (Classical.choice ‹Nonempty F›),Finset.mem_image.mpr
    ⟨_,Finset.mem_univ _,rfl⟩⟩⟩
  obtain ⟨A,B,hA,hB⟩ := finite_tournament_extremes toc (transitive_of_no_tournament_triangle toc noCycle)
  have common : (part (rep A) ∩ part (rep B)).Nonempty := by
    by_contra hn
    have e : part (rep A) \ part (rep B) = part (rep A) := by
      ext x
      simp only [Finset.mem_sdiff]
      exact ⟨fun z => z.1,fun hx => ⟨hx,fun hy => hn ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩⟩⟩
    have le := small (rep A) (rep B)
    rw [e] at le
    exact (lt_irrefl _) le
  have span (D : F) (ne₁ : part (rep A) ≠ part D) (ne₂ : part D ≠ part (rep B)) :
      largePartArc H (part (rep A)) (part D) ∧ largePartArc H (part D) (part (rep B)) := by
    let j : J := ⟨part D,Finset.mem_image.mpr ⟨D,Finset.mem_univ _,rfl⟩⟩
    have jl : j ≠ A := fun eq => ne₁ ((erep A).trans (congrArg Subtype.val eq).symm)
    have jr : j ≠ B := fun eq => ne₂ ((congrArg Subtype.val eq).trans (erep B).symm)
    exact ⟨by simpa only [erep] using hA j jl,by simpa only [erep] using hB j jr⟩
  exact dominant_endpoints_forbidden part role member cross rigid avoid
    (fun X Y => largePartArc H (part X) (part Y)) lose gain (rep A) (rep B) span common

end OrientedBlowup

#print axioms OrientedBlowup.dominant_families_impossible
