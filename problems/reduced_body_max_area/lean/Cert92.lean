module

public import problems.reduced_body_max_area.lean.certificates.Cert92.Part05

@[expose] public section

/-! Generated certificate: largest gap `g` with `92 ≤ 32 cot (g / 2) ≤ 98`. -/

namespace ReducedBody.Cert92
open Pack
theorem cert : FarCert v 92 98 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 13) (by decide +kernel) up5 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 13) (by decide +kernel) um8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 13) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 13) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨112,1,1,74⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert92
