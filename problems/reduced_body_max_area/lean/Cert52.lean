module

public import problems.reduced_body_max_area.lean.certificates.Cert52.Part05

@[expose] public section

/-! Generated certificate: largest gap `g` with `52 ≤ 32 cot (g / 2) ≤ 54`. -/

namespace ReducedBody.Cert52
open Pack
theorem cert : FarCert v 52 54 (nearX 1) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 7) (by decide +kernel) up11 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 7) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 7) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 7) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨107,1,1,68⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert52
