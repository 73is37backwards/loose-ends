module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallBoundaryPred
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallEvents
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsSmallFillerBoundary_pred_event {d N K L t : ℕ} (p : FSSmallParams)
    (hN : 0<N) (hα : 0<p.α) (hγ : 0<p.γ) (hz : 0<p.z)
    (hH : p.α+p.β+p.z<N) (hB : p.γ+p.ζ<N) (ht : 0<t)
    (h : fsBlockBoundary (fsSmallFillerPieces d N K L p) t) :
    fsCutPred (fsSmallFiller d N K L p) t∈fsSmallFixedEvents d N K L p := by
  obtain ⟨A,hA,hv⟩ := fsBlockBoundary_pred_last ht h
  rw [fsSmallFillerPieces_flatten] at hv
  exact fsSmallFillerPieces_last p hN hα hγ hz hH hB hA hv

theorem fsSmallActiveEvents_eq {d N K L : ℕ} (p : FSSmallParams)
    (ha : p.a=0) (hb : p.b=4*L+2) :
    fsSmallActiveEvents d N K p =
      insert (fsChain d N K 0 0 (p.β+p.z)) (fsSmallSeams d N K L p.α p.β p.γ p.ζ) := by
  ext x
  simp [fsSmallActiveEvents,fsSmallSeams,fsSmallHpre,fsSmallBpre,fsSmallHend,
    fsSmallBend,fsSmallHsplit,fsSmallHA',fsSmallBA',fsSmallAH,fsSmallAB,fsSmallBH,
    fsSmallBB,fsSmallA,fsSmallB,fsLengthPos,ha,hb,or_left_comm]

theorem fsSmallFixedEvents_spaced {d N K L : ℕ} (p : FSSmallParams)
    (ha : p.a=0) (hb : p.b=4*L+2) (hd : 2≤d) (hspace : d*(4*L+2)<N)
    (hseams : fsSpaced (d*N) L (fsSmallSeams d N K L p.α p.β p.γ p.ζ))
    (hz : ∀ e∈fsSmallSeams d N K L p.α p.β p.γ p.ζ,
      fsChain d N K 0 0 (p.β+p.z)∉fsCyclicBall (d*N) (2*L) e)
    (hoff : ∀ c<d,∀ e∈fsSmallActiveEvents d N K p,
      fsNeutralWrap d N L p.off c∉fsCyclicBall (d*N) (2*L) e) :
    fsSpaced (d*N) L (fsSmallFixedEvents d N K L p) := by
  have hN : 0<N := by omega
  have h0 : 0<d := by omega
  have hR : 2*L<d*N := by
    have H := Nat.mul_le_mul_right (4*L+2) (show 1≤d by omega)
    have H' := Nat.mul_le_mul_right N (show 1≤d by omega)
    simp only [one_mul] at H H'
    omega
  have hA : fsSpaced (d*N) L (fsSmallActiveEvents d N K p) := by
    rw [fsSmallActiveEvents_eq p ha hb]
    exact fsSpaced_insert hR (fsChain_lt hN h0) hseams hz
  have hB (x : ℕ) (hx : x∈fsSmallNeutralEvents d N L p) : x<d*N := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact fsPhys_lt hN (mem_Ico.mp hc).2
  constructor
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact hA.1 _ hx
    · exact hB _ hx
  · intro x hx y hy hne
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hA.2 _ hx _ hy hne
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      exact hoff c (mem_Ico.mp hc).2 x hx
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      intro hm
      exact hoff c (mem_Ico.mp hc).2 y hy
        (fsCyclicBall_symm hR (fsPhys_lt hN (mem_Ico.mp hc).2) (hA.1 _ hy) hm)
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      obtain ⟨c',hc',rfl⟩ := mem_image.mp hy
      have hh : c≠c' := fun H=>hne (congrArg (fsNeutralWrap d N L p.off) H)
      exact fsNeutralWrap_separated hspace (mem_Ico.mp hc).2 (mem_Ico.mp hc').2 hh

end LSZTightCycles.GeneralCycle
