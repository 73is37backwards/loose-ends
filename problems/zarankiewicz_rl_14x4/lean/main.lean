module

public import problems.zarankiewicz_rl_14x4.lean.arrow_exact
public import problems.zarankiewicz_rl_14x4.lean.public_statement

/-! # The 14-by-4 recursive-line Zarankiewicz number -/

@[expose] public section

namespace ZarankiewiczRL

theorem zarankiewicz14 : PaperValue 14 37 :=
  paperValue_iff_exact.mpr exact14

#print axioms Packed.sixteen_le
#print axioms exact14
#print axioms zarankiewicz14

end ZarankiewiczRL
