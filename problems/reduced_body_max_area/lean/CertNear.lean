module

public import problems.reduced_body_max_area.lean.certificates.CertNear.Trees

@[expose] public section

/-! Generated certificate for the near case. -/

namespace ReducedBody.CertNear
open Pack
theorem cert : NearCert v v' where
  kk := by decide
  k0 := by decide
  v0 := by decide
  g2 := g2_of (L := Lg) (p := pg) (cs := cg) (tr := tr) (by decide +kernel) (by decide +kernel)
    treeAll
  tail := by
    rintro σ (rfl | rfl) a b ζ h0 h1 h2 hζ hc <;> have hz := abs_le.1 hζ
    · exact gapN_of (by decide +kernel) utp6 (by norm_num) (by decide) (by
      unfold Box.Mem Btp; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
    · exact gapN_of (by decide +kernel) utm6 (by norm_num) (by decide) (by
      unfold Box.Mem Btm; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
  mid := by
    rintro σ (rfl | rfl) a b ζ h0 h1 h2 hζ hc <;> have hz := abs_le.1 hζ
    · exact gapN_of (by decide +kernel) ump1 (by norm_num) (by decide) (by
      unfold Box.Mem Bmp; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
    · exact gapN_of (by decide +kernel) umm1 (by norm_num) (by decide) (by
      unfold Box.Mem Bmm; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
  hjb' := by
    rintro r (rfl | rfl) y ζ h0 h1 hζ hc <;> have hz := abs_le.1 hζ
    · exact hjbN_of (by decide +kernel) uhp0 (by norm_num) (by decide) (by
      unfold Box.Mem Bhp; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
    · exact hjbN_of (by decide +kernel) uhm0 (by norm_num) (by decide) (by
      unfold Box.Mem Bhm; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
  hjb := by
    rintro r (rfl | rfl) y ζ h0 h1 hζ hc <;> have hz := abs_le.1 hζ
    · exact hjbN_of (by decide +kernel) ukp0 (by norm_num) (by decide) (by
      unfold Box.Mem Bkp; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
    · exact hjbN_of (by decide +kernel) ukm0 (by norm_num) (by decide) (by
      unfold Box.Mem Bkm; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith) hc
  start := by
    intro y h0 h1
    exact startN_of (by decide +kernel) ust0 (by norm_num) (by decide) (by
      unfold Box.Mem Bst; push_cast; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith)

end ReducedBody.CertNear
