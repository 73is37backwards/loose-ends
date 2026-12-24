module

public import problems.reduced_body_max_area.lean.certificates.Cert86.Part05

@[expose] public section

/-! Generated certificate: largest gap `g` with `86 ≤ 32 cot (g / 2) ≤ 92`. -/

namespace ReducedBody.Cert86
open Pack
theorem cert : FarCert v 86 92 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 12) (by decide +kernel) up5 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 12) (by decide +kernel) um7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 12) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 12) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨111,1,1,73⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert86
