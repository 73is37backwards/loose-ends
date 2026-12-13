module

public import problems.zarankiewicz_rl_14x4.lean.arrow_rank
public import problems.zarankiewicz_rl_14x4.lean.arrow_terminal

/-!
# Exclusion of a full matching and the exact recursive-line value

No finite search of candidate matchings enters the upper bound.
The positive witness is a separate certificate checked by the kernel.
-/

@[expose] public section

namespace ZarankiewiczRL


theorem Packed.sixteen_le {m : ℕ} {d : Board m} (h : Packed d) (hg : Grounded d) :
    16 ≤ m := by
  by_contra small
  obtain ⟨_,nz,co,ag,total⟩ := exists_arrow_sum_small h hg (by omega)
  exact nz (arrow_terminal_sum h hg co ag total)

theorem Packed.loop_below_eighteen {m : ℕ} {d : Board m} (h : Packed d)
    (hg : Grounded d) (small : m < 18) :
    ∃ r a b, r ∈ P d ∧ Pair d (r,a) (r,b) := by
  obtain ⟨_,nz,co,ag⟩ := exists_arrow_small h hg small
  obtain ⟨r,a,b,rp,p,_⟩ := arrow_hasLoop h hg co ag nz
  exact ⟨r,a,b,rp,p⟩

theorem no_perfect_fourteen (d : Board 14) (h : Packed d) : ¬ Grounded d := by
  intro hg
  have := h.sixteen_le hg
  omega

theorem exact14 : Exact 14 37 :=
  exact_iff_no_perfect.mpr no_perfect_fourteen

#print axioms Packed.sixteen_le
#print axioms Packed.loop_below_eighteen
#print axioms no_perfect_fourteen
#print axioms exact14

end ZarankiewiczRL
