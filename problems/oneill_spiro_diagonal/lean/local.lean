module

public import Mathlib.Tactic

/-! Local combinatorics of the D₁ two-edge convex pattern.
The cyclic order is induced by a linear order, identifying its ends. The hypergraph is a
family of three-element vertex sets; no labels or artificial orientation are added to it.
A D₁ is two triangles that share a chord and have their third vertices on opposite sides. -/

@[expose] public section

namespace ConvexDiagonal
open Finset
variable {V : Type*} [LinearOrder V]

def CCW (a b c : V) : Prop :=
  a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

theorem ccw_rotate {a b c : V} (h : CCW a b c) : CCW b c a := by
  unfold CCW at *; tauto

theorem ccw_asymm {a b c : V} (h : CCW a b c) : ¬ CCW b a c := by
  unfold CCW at *; grind

/-- The order on the vertices other than the anchor, encountered just after the anchor. -/
def AfterLt (b i j : V) : Prop := CCW b i j

theorem afterLt_trans {b i j k : V} (h : AfterLt b i j) (g : AfterLt b j k) :
    AfterLt b i k := by unfold AfterLt CCW at *; grind

theorem afterLt_irrefl (b i : V) : ¬ AfterLt b i i := by
  unfold AfterLt CCW; grind

def HasTri (H : Finset (Finset V)) (a b c : V) : Prop :=
  {a,b,c} ∈ H

theorem hasTri_rot {H : Finset (Finset V)} {a b c : V} (h : HasTri H a b c) :
    HasTri H b c a := by
  unfold HasTri at *
  convert h using 1; ext x; simp only [mem_insert, mem_singleton]; tauto

def Mark (H : Finset (Finset V)) (a b : V) : Prop :=
  ∃ z, CCW a b z ∧ HasTri H a b z

def OppConflict (H : Finset (Finset V)) : Prop :=
  ∃ a b c d, CCW a b c ∧ CCW b a d ∧ HasTri H a b c ∧ HasTri H b a d

theorem no_double_mark {H : Finset (Finset V)} (free : ¬ OppConflict H) (a b : V) :
    ¬ (Mark H a b ∧ Mark H b a) := by
  rintro ⟨⟨c,hc,tc⟩,⟨d,hd,td⟩⟩
  exact free ⟨a,b,c,d,hc,hd,tc,td⟩

theorem triangle_cycle {H : Finset (Finset V)} {a b c : V}
    (h : CCW a b c) (t : HasTri H a b c) :
    Mark H a b ∧ Mark H b c ∧ Mark H c a :=
  ⟨⟨c,h,t⟩, ⟨a,ccw_rotate h,hasTri_rot t⟩, ⟨b,ccw_rotate (ccw_rotate h),hasTri_rot (hasTri_rot t)⟩⟩

noncomputable def bit (H : Finset (Finset V)) (a b : V) : ℤ :=
  by classical exact if Mark H a b then 1 else 0

noncomputable def used (H : Finset (Finset V)) (a b : V) : ℤ := bit H a b + bit H b a

noncomputable def witnessCount (H : Finset (Finset V)) (a b c : V) : ℤ := bit H b a + bit H c b + bit H a c

theorem bit_zero_or_one (H : Finset (Finset V)) (a b : V) :
    bit H a b = 0 ∨ bit H a b = 1 := by classical unfold bit; split <;> simp

theorem four_term (H : Finset (Finset V)) (a b c d : V) :
    witnessCount H a b c + witnessCount H a c d -
    witnessCount H a b d - witnessCount H b c d = used H a c - used H b d := by
  unfold witnessCount used; ring

theorem crossing_agrees {H : Finset (Finset V)} {a b c d : V}
    (h1 : witnessCount H a b c = 1) (h2 : witnessCount H a c d = 1)
    (h3 : witnessCount H a b d = 1) (h4 : witnessCount H b c d = 1) :
    used H a c = used H b d := by linarith [four_term H a b c d]

/-- Every nonexceptional edge points forward in a single anchor-dependent order. -/
def AnchorLt (H : Finset (Finset V)) (b i j : V) : Prop :=
  bit H b i < bit H b j ∨ bit H b i = bit H b j ∧ AfterLt b i j

theorem anchor_trans {H : Finset (Finset V)} {b i j k : V}
    (h : AnchorLt H b i j) (g : AnchorLt H b j k) : AnchorLt H b i k := by
  unfold AnchorLt at *
  rcases h with hij | ⟨hij,aij⟩ <;> rcases g with hjk | ⟨hjk,ajk⟩
  · exact Or.inl (lt_trans hij hjk)
  · exact Or.inl (hjk ▸ hij)
  · exact Or.inl (hij ▸ hjk)
  · exact Or.inr ⟨hij.trans hjk, afterLt_trans aij ajk⟩

theorem anchor_irrefl (H : Finset (Finset V)) (b i : V) : ¬ AnchorLt H b i i := by
  unfold AnchorLt; simp [afterLt_irrefl]

theorem anchored_orientation {H : Finset (Finset V)} {b i j : V}
    (cyc : AfterLt b i j) (u₁ : used H b i = 1) (u₂ : used H b j = 1)
    (u₃ : used H i j = 1) (good : witnessCount H b i j = 1) :
    (Mark H i j → AnchorLt H b i j) ∧ (Mark H j i → AnchorLt H b j i) := by
  classical
  have Bi := bit_zero_or_one H b i; have Bj := bit_zero_or_one H b j
  unfold used at u₁ u₂ u₃
  unfold witnessCount at good
  constructor
  · intro hm
    have hij : bit H i j = 1 := by simp [bit,hm]
    have eq : bit H b i = bit H b j := by omega
    exact Or.inr ⟨eq,cyc⟩
  · intro hm
    have hji : bit H j i = 1 := by simp [bit,hm]
    exact Or.inl (by omega)

theorem no_three_forward {H : Finset (Finset V)} {b i j k : V}
    (h₁ : AnchorLt H b i j) (h₂ : AnchorLt H b j k) (h₃ : AnchorLt H b k i) : False :=
  anchor_irrefl H b i (anchor_trans (anchor_trans h₁ h₂) h₃)


/-- Distinct increasing cyclic orderings of the same three vertices differ only by rotation. -/
theorem oriented_triple_eq {a b c u v w : V} (ha : CCW a b c) (hu : CCW u v w)
    (h : ({a,b,c} : Finset V) = {u,v,w}) :
    (a=u ∧ b=v ∧ c=w) ∨ (a=v ∧ b=w ∧ c=u) ∨ (a=w ∧ b=u ∧ c=v) := by
  have ha' : a∈({u,v,w} : Finset V) := h ▸ (by simp : a∈({a,b,c} : Finset V))
  have hb' : b∈({u,v,w} : Finset V) := h ▸ (by simp : b∈({a,b,c} : Finset V))
  have hc' : c∈({u,v,w} : Finset V) := h ▸ (by simp : c∈({a,b,c} : Finset V))
  simp only [mem_insert, mem_singleton] at ha' hb' hc'
  clear h
  unfold CCW at ha hu
  rcases ha' with h | h | h <;> rcases hb' with k | k | k <;> rcases hc' with l | l | l <;> subst_vars <;>
  grind

/-- Literal geometric saturation on a fixed vertex set: every hyperedge has three vertices,
no two form the forbidden pattern, and inserting any missing triple creates that pattern. -/
def D1Saturated (H : Finset (Finset V)) : Prop :=
  (∀ T ∈ H, T.card = 3) ∧ ¬ OppConflict H ∧
  (∀ a b c, CCW a b c → ¬HasTri H a b c → OppConflict (insert {a,b,c} H))

theorem opposite_side_not_self {a b c d : V} (hc : CCW a b c) (hd : CCW b a d) :
    ({a,b,c} : Finset V) ≠ {b,a,d} := by
  intro eq
  have hc' : c∈({b,a,d} : Finset V) := eq ▸ (by simp : c∈({a,b,c} : Finset V))
  simp only [mem_insert,mem_singleton] at hc'
  unfold CCW at hc hd
  grind

theorem sat_missing_has_mark {H : Finset (Finset V)} (sat : D1Saturated H)
    {a b c : V} (cyc : CCW a b c) (missing : ¬ HasTri H a b c) :
    Mark H b a ∨ Mark H c b ∨ Mark H a c := by
  obtain ⟨_,free,add⟩ := sat
  obtain ⟨u,v,w,z,cu,cv,h₁,h₂⟩ := add a b c cyc missing
  simp only [HasTri,mem_insert] at h₁ h₂
  rcases h₁ with e₁ | in₁ <;> rcases h₂ with e₂ | in₂
  · exact (opposite_side_not_self cu cv (e₁.trans e₂.symm)).elim
  · have m : Mark H v u := ⟨z,cv,in₂⟩
    rcases oriented_triple_eq cu cyc e₁ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> tauto
  · have m : Mark H u v := ⟨w,cu,in₁⟩
    rcases oriented_triple_eq cv cyc e₂ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> tauto
  · exact (free ⟨u,v,w,z,cu,cv,in₁,in₂⟩).elim

theorem sat_missing_positive {H : Finset (Finset V)} (sat : D1Saturated H)
    {a b c : V} (cyc : CCW a b c) (missing : ¬ HasTri H a b c) :
    1 ≤ witnessCount H a b c := by
  classical
  have za := bit_zero_or_one H b a
  have zb := bit_zero_or_one H c b
  have zc := bit_zero_or_one H a c
  unfold witnessCount
  rcases sat_missing_has_mark sat cyc missing with m | m | m
  · have : bit H b a = 1 := by simp [bit,m]
    omega
  · have : bit H c b = 1 := by simp [bit,m]
    omega
  · have : bit H a c = 1 := by simp [bit,m]
    omega

end ConvexDiagonal
