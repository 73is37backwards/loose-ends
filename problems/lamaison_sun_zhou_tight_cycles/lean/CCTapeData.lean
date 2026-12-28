module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCTapeDataCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCResidueOne
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

/-- All rank-tape certificates are supplied by the actual cyclic vertex orders. -/
noncomputable def cc_tapeData (k r : ℕ) (hkbig : 1321≤k) (hr : 2≤r)
    (hcase : r<k ∨ r=k+1) (hc : Nat.Coprime k r) :
    LSZTightCycles.GeneralCycle.CoprimeTapeData (k+r) k (ccH k) := by
  have hk : 3≤k := by omega
  have hcn : Nat.Coprime k (ccN k r) := Nat.coprime_self_add_right.mpr hc
  apply cc_tapeData_core k r hkbig hr hcase hc
  rcases hcase with hsmall | hlarge
  · exact ⟨ccSpecialU k r,ccSpecialV k r,ccSpecialW k r,
      ccSpecialTape_realized k r hk hr hsmall hcn⟩
  · have hreal := ccResidueTape_realized k hk
    rw [ccResidueTape_decomp k hk] at hreal
    have hrot := wordRealized_rotate hk (show k+2≤2*k+1 by omega)
      ([(1,k),(k-1,1)]++(ccResidueMiddle k).map LSZTightCycles.GeneralCycle.diagPair) [(k,2)] hreal
    refine ⟨[],[],ccResidueMiddle k,?_⟩
    rw [hlarge,show k+(k+1)=2*k+1 by omega]
    have hdiag : LSZTightCycles.GeneralCycle.diagPair = LSZTightCycles.ShortCycle.diagPair := by funext a; rfl
    rw [hdiag] at hrot
    simpa [List.append_assoc] using hrot

end LSZTightCycles.ShortCycle
