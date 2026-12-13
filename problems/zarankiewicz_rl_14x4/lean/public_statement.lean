module

public import problems.zarankiewicz_rl_14x4.lean.rw3

/-!
# An alternative statement of the combinatorial optimization target

An anonymous chosen cell counts for one edge; an occurring numerical label
counts once, no matter how its two representatives are indexed. This
equivalence avoids trusting a division-by-two formula in the final statement.
-/

@[expose] public section

namespace ZarankiewiczRL

open Finset
open scoped BigOperators
variable {m : ℕ}

def labels (d : Board m) : Finset ℕ :=
  (univ.filter fun q => d q > 1).image d

def distinctEdgeCount (d : Board m) : ℕ :=
  (univ.filter fun q => d q = 1).card + (labels d).card

theorem distinctEdgeCount_eq {d : Board m} (hs : Simple d) :
    distinctEdgeCount d = edgeCount d := by
  let cells : Finset (Cell m) := univ.filter fun q => d q > 1
  have count : cells.card = ∑ n ∈ labels d, (cells.filter fun q => d q = n).card :=
    card_eq_sum_card_fiberwise (s := cells) (t := labels d) (f := d)
      (fun q hq => mem_image_of_mem d hq)
  have size (n : ℕ) (hn : n ∈ labels d) : (cells.filter fun q => d q = n).card = 2 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    have qbig : 1 < d q := (mem_filter.mp hq).2
    have E : cells.filter (fun t => d t = d q) = univ.filter (fun t => d t = d q) := by
      ext t
      simp only [cells,mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun t_eq => ⟨t_eq.symm ▸ qbig,t_eq⟩⟩
    rw [E]
    exact hs q qbig
  rw [sum_congr rfl size] at count
  simp only [sum_const,Nat.nsmul_eq_mul] at count
  change (dotCount d) + (labels d).card = (dotCount d) + cells.card / 2
  rw [count]
  omega

/-- Attainment and maximality, phrased purely with distinct edge identifiers. -/
def PaperValue (m v : ℕ) : Prop :=
  (∃ d : Board m, Simple d ∧ C4Free d ∧ Limited d ∧ RW3 d ∧ distinctEdgeCount d = v) ∧
  (∀ d : Board m, Simple d → C4Free d → Limited d → RW3 d → distinctEdgeCount d ≤ v)

theorem paperValue_iff_exact : PaperValue m v ↔ Exact m v := by
  constructor
  · intro ⟨⟨d,hs,hc,hl,hr,he⟩,max⟩
    refine ⟨⟨d,⟨hs,hc,hl,hr⟩, (distinctEdgeCount_eq hs).symm.trans he⟩,?_⟩
    rintro u ⟨e,ha,rfl⟩
    rw [← distinctEdgeCount_eq ha.simple]
    exact max e ha.simple ha.free ha.limited ha.closure
  · intro ⟨⟨d,hd,he⟩,max⟩
    refine ⟨⟨d,hd.simple,hd.free,hd.limited,hd.closure, (distinctEdgeCount_eq hd.simple).trans he⟩,?_⟩
    intro e hs hc hl hr
    rw [distinctEdgeCount_eq hs]
    exact max _ ⟨e,⟨hs,hc,hl,hr⟩,rfl⟩

#print axioms paperValue_iff_exact

end ZarankiewiczRL
