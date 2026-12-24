module

public import problems.reduced_body_max_area.lean.certificates.Cert80.Part04

@[expose] public section

/-! Generated certificate: largest gap `g` with `80 ≤ 32 cot (g / 2) ≤ 86`. -/

namespace ReducedBody.Cert80
open Pack
theorem cert : FarCert v 80 86 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 11) (by decide +kernel) up6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 11) (by decide +kernel) um3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 11) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 11) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨111,1,1,72⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert80
