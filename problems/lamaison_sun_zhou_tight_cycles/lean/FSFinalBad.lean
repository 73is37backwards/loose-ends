module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSFinalOutsideA
@[expose] public section
namespace LSZTightCycles.GeneralCycle
open LSZTightCycles.ShortCycle Finset
open scoped BigOperators

variable {C : Type*} [Fintype C] [DecidableEq C]
variable {k r : ℕ} {hk : 3≤k} {rev : Bool}
variable {w : C→ℝ} {K T : Finset (Tuple k C)} {A : Finset C}

theorem fs_final_bad (hk4 : 4≤k) (hr : 2≤r) (hrk : r≤k-2)
    (hw : weightOK w) (hKT : K⊆T)
    (hnot : ¬ Admits (k+r) k hk (by omega) T)
    (hK : ∀ t∈K,t (ocoord k hk rev k)∈A ∧ ∀ i:Fin k,i≠ocoord k hk rev k→t i∉A)
    (hSingle : ∀ c∈A, ∀ i:Fin k,i≠ocoord k hk rev k →
      (99/100:ℝ)<colorMass w (projection (fsLastFiber K hk rev c) i))
    (hPair : ∀ c∈A, ∀ i j:Fin k,i≠j→i≠ocoord k hk rev k→j≠ocoord k hk rev k →
      (99/100:ℝ)<pairMass w (pairProjection (fsLastFiber K hk rev c) i j))
    (hP : 0<fsProductFiber (k:=k) w A) (hA : colorMass w A<1/20) :
    ∀ t∈T,t (ocoord k hk rev k)∉A →
      t (ocoord k hk rev 1)∈fsFirstBad w K (ocoord k hk rev 1) A ∨
      t (ocoord k hk rev k)∈fsFirstBad w K (ocoord k hk rev 1) A := by
  have hn : A.Nonempty := by
    by_contra! h
    rw [h] at hP
    simp [fsProductFiber,colorMass] at hP
  obtain ⟨c,hc⟩ := hn
  intro t ht hx
  by_contra! h
  by_cases hy : t (ocoord k hk rev 1)∈A
  · exact fs_outside_a hk4 hr hrk hw hKT hnot hK hSingle hPair hP hA c hc t ht hx hy h.2
  · exact fs_outside_x hk4 hr hrk hw hKT hnot hK hSingle hPair hP hA c hc t ht hx hy h.2 h.1

end LSZTightCycles.GeneralCycle
