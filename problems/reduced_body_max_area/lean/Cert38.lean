module

public import problems.reduced_body_max_area.lean.certificates.Cert38.Part01

@[expose] public section

/-! Generated certificate: largest gap `g` with `38 ≤ 32 cot (g / 2) ≤ 44`. -/

namespace ReducedBody.Cert38
open Pack
theorem cert : FarCert v 38 44 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 6) (by decide +kernel) up0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 6) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 6) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 6) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨106,1,1,67⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert38
