module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSMainCore
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSTapeClosure
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSScale
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset
variable {b n k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem fsClosureOK_actual (hs : fsSlab b k) (F : FullTapeFamily b n k)
    (hk : 3≤k) (hn : k+2≤n) (w : C→ℝ) (T : Finset (Tuple k C))
    (hw : weightOK w) : fsClosureOK F hk hn w T := by
  classical
  unfold fsClosureOK
  dsimp only
  intro S G tiny W j u hW hgood hSone hSpair hG htiny hkj h1u
  let K := kernel w T (fsTests F hk)
  have hne : K.Nonempty := by
    obtain ⟨x,hx,_,_,_⟩ := hkj
    exact ⟨x,hx⟩
  apply fsGood_closes (hk:=hk) (hn:=hn) (rev:=false) F (fs_L_small hs) hw
    (rfl : K=kernel w T (fsTests F hk)) hne (fsRho b) (fs_rho_pos b)
  · intro a ha ha' hS
    apply hSone
    intro hi
    exact hS ((fsRanks_mem hk false S ha ha').mpr hi)
  · intro a c ha ha' hc hc' hne' haS hcS
    apply hSpair
    · intro he
      exact hne' (ocoord_inj k hk false ha ha' hc hc' he)
    · intro hi
      exact haS ((fsRanks_mem hk false S ha ha').mpr hi)
    · intro hi
      exact hcS ((fsRanks_mem hk false S hc hc').mpr hi)
  · intro a ha
    change a∈G.image (fsRankOf k false) at ha
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
    rw [←he]
    simpa only [fsProj,fsRankOf_coord] using hG i hi
  · intro a ha ha' hbad
    apply htiny
    intro hi
    exact hbad ((fsRanks_mem hk false tiny ha ha').mpr hi)
  · exact hkj
  · exact h1u
  · exact hW
  · exact hgood

end LSZTightCycles.GeneralCycle
