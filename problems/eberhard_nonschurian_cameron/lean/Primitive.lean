module

public import problems.eberhard_nonschurian_cameron.lean.Connectivity
public import problems.eberhard_nonschurian_cameron.lean.Support

@[expose] public section

set_option warningAsError true
open scoped BigOperators
namespace Cameron.Primitive
open Johnson Blocks VertexCounts

/-- Single-coordinate moves generate all pairs in a finite Cartesian product. -/
theorem coordinate_changes_generate {I V : Type*} [Fintype I] [DecidableEq I]
    (R : (I → V) → (I → V) → Prop) (hR : Equivalence R)
    (hc : ∀ (i : I) (x y : I → V), (∀ j, j ≠ i → x j = y j) → R x y)
    (x y : I → V) : R x y := by
  let w (S : Finset I) := fun j => if j ∈ S then y j else x j
  have go (S : Finset I) : R x (w S) := by
    induction S using Finset.induction_on with
    | empty => simpa [w] using hR.refl x
    | insert i S _ ih =>
      apply hR.trans ih (hc i _ _ ?_)
      intro j hj
      simp [w,hj]
  simpa [w] using go Finset.univ

abbrev Idx (k : ℕ) := Fin 4 × Fin (k+1)
abbrev PV (m k : ℕ) := Idx k → Vertex m k

noncomputable def color {m k : ℕ} (a b : PV m k) :=
  Blocks.splitLabel ℝ (relWord dist a b)

/-- A single non-diagonal color connects the full vertex set: every equivalence
relation containing that color relates all pairs of product vertices. -/
theorem cell_generates {m k : ℕ} (hm : 2*k+1 ≤ m) (hk : 2 ≤ k)
    (w : Wrd (Fin (k+1))) (nw : ∃ t, w t ≠ 0)
    (R : PV m k → PV m k → Prop) (hR : Equivalence R)
    (hc : ∀ a b, color a b = splitLabel ℝ w → R a b) :
    ∀ x y, R x y := by
  classical
  let a : Fin (k+1) := ⟨0,by omega⟩
  let b : Fin (k+1) := ⟨1,by omega⟩
  let c : Fin (k+1) := ⟨2,by omega⟩
  have ab : a ≠ b := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have ac : a ≠ c := by intro h; have h' : (0:ℕ) = 2 := congrArg Fin.val h; omega
  have bc : b ≠ c := by intro h; have h' : (1:ℕ) = 2 := congrArg Fin.val h; omega
  have step (i : Idx k) (s t : PV m k) (ho : ∀ j, j ≠ i → s j = t j)
      (hd : (dist (s i) (t i)).val = 1) : R s t := by
    obtain ⟨w',he,hp⟩ := split_support_cover (R := ℝ) a b c 0 ab ac bc w nw i
    have hex (j : Idx k) : ∃ z, dist (s j) z = w' j ∧ dist (t j) z = w' j := by
      by_cases hj : j = i
      · subst j
        apply common_at_distance hm _ _ hd
        have hne : (w' i).val ≠ 0 := fun h => hp (Fin.ext h)
        omega
      · obtain ⟨z,hz⟩ := distance_from (by omega : 2*k≤m) (s j) (w' j)
        exact ⟨z,hz,ho j hj ▸ hz⟩
    choose z hz ht using hex
    have h₁ : relWord dist s z = w' := funext hz
    have h₂ : relWord dist t z = w' := funext ht
    exact hR.trans (hc s z ((congrArg (splitLabel ℝ) h₁).trans he))
      (hR.symm (hc t z ((congrArg (splitLabel ℝ) h₂).trans he)))
  apply coordinate_changes_generate R hR
  intro i s t ho
  let g := fun z => Function.update s i z
  have gr : Equivalence (fun u v => R (g u) (g v)) :=
    ⟨fun _ => hR.refl _,fun h => hR.symm h, fun h h' => hR.trans h h'⟩
  have sw (u v : Vertex m k) (hh : (dist u v).val = 1) : R (g u) (g v) := by
    apply step i
    · intro j hj; simp [g,Function.update_of_ne hj]
    · simpa [g] using hh
  have hs : g (s i) = s := Function.update_eq_self _ _
  have ht : g (t i) = t := by
    funext j
    by_cases hj : j = i
    · subst j; simp [g]
    · simp [g,Function.update_of_ne hj,ho j hj]
  simpa only [hs,ht] using! one_swap_generates _ gr sw (s i) (t i)

/-- Literal primitivity: an equivalence relation on product vertices that is a
union of our colors is either equality or the universal relation. -/
theorem johnson_sandwich_primitive {m k : ℕ} (hm : 2*k+1 ≤ m) (hk : 2 ≤ k)
    (R : PV m k → PV m k → Prop) (hR : Equivalence R)
    (hcol : ∀ a b c d, color a b = color c d → R a b → R c d) :
    (∀ a b, R a b ↔ a=b) ∨ ∀ a b, R a b := by
  classical
  by_cases hx : ∃ x y, R x y ∧ x ≠ y
  · right
    obtain ⟨x,y,hxy,ne⟩ := hx
    apply cell_generates hm hk (relWord dist x y) _ R hR
    · intro a b h; exact hcol x y a b h.symm hxy
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      refine ⟨i,fun h => hi ?_⟩
      have hh : ((x i).1 \ (y i).1).card = 0 := congrArg Fin.val h
      have sub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hh)
      exact Subtype.ext (Finset.eq_of_subset_of_card_le sub (by rw [(x i).2,(y i).2]))
  · left; intro a b
    exact ⟨fun hr => by by_contra hn; exact hx ⟨a,b,hr,hn⟩,fun e => e ▸ hR.refl _⟩

end Cameron.Primitive

