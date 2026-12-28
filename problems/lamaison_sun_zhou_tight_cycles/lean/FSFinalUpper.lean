module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalBad
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSMainCore
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open Finset LSZTightCycles.ShortCycle

variable {b k r : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem fsFinishOK_actual (hs : fsSlab b k) (hk : 3≤k) (hr : 2≤r) (hrk : r≤k-2)
    (F : FullTapeFamily b (k+r) k) (w : C→ℝ) (T : Finset (Tuple k C))
    (hw : weightOK w) (hnot : ¬ Admits (k+r) k hk (by omega) T) :
    fsFinishOK F hk w T := by
  let K := kernel w T (fsTests F hk)
  have hKT : K⊆T := kernel_subset w T _
  unfold fsFinishOK
  dsimp only
  intro rev hLoss hLt hGt hSingle hPair
  let last := ocoord k hk rev k
  let first := ocoord k hk rev 1
  let A := projection K last
  have hkLarge := fs_k_large hs
  have hk4 : 4≤k := by omega
  have hPair' (c : C) (hc : c∈A) (i j : Fin k) (hij : i≠j) (hi : i≠last) (hj : j≠last) :
      (99/100:ℝ)<pairMass w (pairProjection (fsLastFiber K hk rev c) i j) :=
    hPair c hc i j hi hj hij
  have hSingle' (c : C) (hc : c∈A) (i : Fin k) (hi : i≠last) :
      (99/100:ℝ)<colorMass w (projection (fsLastFiber K hk rev c) i) :=
    hSingle c hc i hi
  have hGood := fs_final_good hr (by omega : r<k) hw hKT hnot hSingle' hPair'
  have hKlast : ∀ t∈K,t last∈A := fun t ht=>projection_mem ht last
  have hK : ∀ t∈K,t last∈A ∧ ∀ i:Fin k,i≠last→t i∉A :=
    fun t ht=>⟨hKlast t ht,hGood t (hKT ht) (hKlast t ht)⟩
  have hmargin := fs_deficit_margin k hkLarge (colorMass w A)
    (colorMass_nonneg hw A) (colorMass_le_one hw A) hLt hGt
  have hP : 0<fsProductFiber (k:=k) w A := by
    unfold fsProductFiber
    by_contra! h
    have H := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) h
    linarith [hmargin.1]
  have hA : colorMass w A<1/20 := by
    have hkr : (10000000000:ℝ)≤k := by exact_mod_cast hkLarge
    have H := mul_le_mul_of_nonneg_right hkr (colorMass_nonneg hw A)
    linarith
  have hBad := fs_final_bad hk4 hr hrk hw hKT hnot hK hSingle' hPair' hP hA
  have hPay := LSZTightCycles.GeneralCycle.fs_deficit_payment hs (colorMass w A)
    (colorMass_nonneg hw A) (colorMass_le_one hw A) hLt hGt
  exact fs_deficit_delta_upper hw (by omega) T K first last (fsFirst_ne_last hk rev) A
    (fsEps b k) hKT hKlast hLoss hGood hBad (by unfold fsProductFiber; linarith [hPay.1])

end LSZTightCycles.GeneralCycle
