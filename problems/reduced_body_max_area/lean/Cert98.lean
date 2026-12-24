module

public import problems.reduced_body_max_area.lean.certificates.Cert98.Part03

@[expose] public section

/-! Generated certificate: largest gap `g` with `98 ≤ 32 cot (g / 2) ≤ 102`. -/

namespace ReducedBody.Cert98
open Pack
theorem cert : FarCert v 98 102 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 13) (by decide +kernel) up3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 13) (by decide +kernel) um4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 13) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 13) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨112,1,1,74⟩) (t := tt) (m := 1) (n := 4) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert98
