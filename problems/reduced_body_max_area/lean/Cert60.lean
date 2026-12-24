module

public import problems.reduced_body_max_area.lean.certificates.Cert60.Part04

@[expose] public section

/-! Generated certificate: largest gap `g` with `60 ≤ 32 cot (g / 2) ≤ 62`. -/

namespace ReducedBody.Cert60
open Pack
theorem cert : FarCert v 60 62 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 8) (by decide +kernel) up8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 8) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 8) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 8) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,77⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert60
