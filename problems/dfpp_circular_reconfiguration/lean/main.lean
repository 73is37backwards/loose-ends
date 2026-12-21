module

public import problems.dfpp_circular_reconfiguration.lean.half_faces
public import problems.dfpp_circular_reconfiguration.lean.metric
public import problems.dfpp_circular_reconfiguration.lean.orbit_metric
public import problems.dfpp_circular_reconfiguration.lean.frozen_small
public import problems.dfpp_circular_reconfiguration.lean.frozen_24_a
public import problems.dfpp_circular_reconfiguration.lean.frozen_24_b
public import problems.dfpp_nearly_ramsey_triangles.lean.main

/-! Complete classification for semicircle-gap quadrilaterals, using the earlier triangle classification under doubling and exact finite frozen-core certificates. -/

@[expose] public section


namespace PiecewiseRamseyFinite
open Finset

theorem patterns_turn_closed {q a b c : Nat} [NeZero q] (hq : 0<q)
    (j : Fin q) (e : Finset (Fin q)) (he : e ∈ graph q (patterns q a b c)) :
    e.map (turn j).toEmbedding ∈ graph q (patterns q a b c) := by
  rw [Finset.map_eq_image]
  have F : ((turn j).toEmbedding : Fin q → Fin q) = PiecewiseRamsey.natRotate hq j.val :=
    funext (fun _ => Fin.ext rfl)
  rw [F]
  exact PiecewiseRamsey.patterns_nat_rotate hq j.val e he

theorem core24A (w : Fin 24 → Bool)
    (hw : Proper (graph 24 (patterns 24 1 2 9)) w) :
    ∃ B, FrozenCore (graph 24 (patterns 24 1 2 9)) w B :=
  Quad24A.core_of_invariance (patterns_turn_closed (by decide)) w hw

theorem core24B (w : Fin 24 → Bool)
    (hw : Proper (graph 24 (patterns 24 2 3 7)) w) :
    ∃ B, FrozenCore (graph 24 (patterns 24 2 3 7)) w B :=
  Quad24B.core_of_invariance (patterns_turn_closed (by decide)) w hw

end PiecewiseRamseyFinite

namespace PiecewiseRamsey
open PiecewiseRamseyFinite (graph patterns)

def HalfListed (a b c : ℝ) : Prop :=
  c=1/4 ∨ (a=1/14 ∧ b=2/14 ∧ c=4/14) ∨ (a=1/16 ∧ b=2/16 ∧ c=5/16) ∨
    (a=1/24 ∧ b=2/24 ∧ c=9/24) ∨ (a=2/24 ∧ b=3/24 ∧ c=7/24)

theorem doubled_necessity_from_triangles (a b c : ℝ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c=1/2) (H : HalfNear a b c) : HalfListed a b c := by
  have tri : NearlyRamseyCircle.Near (2*a) (2*b) (2*c) := doubling_projection H
  have along := (NearlyRamseyCircle.near_iff_on_circle _ _ _).1 tri
  have closed := (NearlyRamseyCircle.classification (2*a) (2*b) (2*c)
    (by linarith only [pa]) (by linarith only [ab]) (by linarith only [bc])
    (by linarith only [sum])).1 along
  rcases closed with h|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩
  · exact Or.inl (by linarith only [sum,h])
  · exact Or.inr (Or.inl ⟨by linarith only [A],by linarith only [B],by linarith only [sum,A,B]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [A],by linarith only [B],by linarith only [sum,A,B]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [A],by linarith only [B],by linarith only [sum,A,B]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith only [A],by linarith only [B],by linarith only [sum,A,B]⟩)))

def Certified (q a b c : ℕ) : Prop :=
  ∀ w : Fin q → Bool, Proper (graph q (patterns q a b c)) w →
    ∃ core, FrozenCore (graph q (patterns q a b c)) w core

theorem half_listed_suffices (C8 : Certified 8 1 1 2) (C14 : Certified 14 1 2 4)
    (C16 : Certified 16 1 2 5) (C24 : Certified 24 1 2 9) (C24' : Certified 24 2 3 7)
    {a b c : ℝ} (sum : a+b+c=1/2) (H : HalfListed a b c) : HalfNear a b c := by
  rcases H with rfl|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact half_near_from_continuum_core (by linarith only [sum]) C8
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (half_near_from_rational_core (q:=14) (by decide) (by decide) C14)
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (half_near_from_rational_core (q:=16) (by decide) (by decide) C16)
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (half_near_from_rational_core (q:=24) (by decide) (by decide) C24)
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (half_near_from_rational_core (q:=24) (by decide) (by decide) C24')

theorem half_classification_with_certificates (C8 : Certified 8 1 1 2) (C14 : Certified 14 1 2 4)
    (C16 : Certified 16 1 2 5) (C24 : Certified 24 1 2 9) (C24' : Certified 24 2 3 7)
    (a b c : ℝ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (sum : a+b+c=1/2) :
    HalfNear a b c ↔ HalfListed a b c :=
  ⟨doubled_necessity_from_triangles a b c pa ab bc sum,
    half_listed_suffices C8 C14 C16 C24 C24' sum⟩

end PiecewiseRamsey

namespace PiecewiseRamsey

private theorem certificate8 : Certified 8 1 1 2 := by
  intro w h
  exact PiecewiseRamseyFinite.core8 w h

private theorem certificate14 : Certified 14 1 2 4 := by
  intro w h
  exact PiecewiseRamseyFinite.core14 w h

private theorem certificate16 : Certified 16 1 2 5 := by
  intro w h
  exact PiecewiseRamseyFinite.core16 w h

private theorem certificate24a : Certified 24 1 2 9 := by
  intro w h
  exact PiecewiseRamseyFinite.core24A w h

private theorem certificate24b : Certified 24 2 3 7 := by
  intro w h
  exact PiecewiseRamseyFinite.core24B w h

/-- All nearly-Ramsey quadrilaterals with a semicircle gap. The other
three gaps are positive and in increasing order. -/
theorem half_classification (a b c : ℝ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c=1/2) : HalfNear a b c ↔ HalfListed a b c :=
  half_classification_with_certificates certificate8 certificate14 certificate16 certificate24a
    certificate24b a b c pa ab bc sum

/-- The same classification for distinct approximating vertices on the
Euclidean circumference-one circle, with weak vertexwise chord tolerance. -/
theorem half_classification_chord (a b c : ℝ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c=1/2) : ChordNear (HalfShape a b c) ↔ HalfListed a b c :=
  (half_iff_chord a b c pa ab bc sum).symm.trans (half_classification a b c pa ab bc sum)

end PiecewiseRamsey
