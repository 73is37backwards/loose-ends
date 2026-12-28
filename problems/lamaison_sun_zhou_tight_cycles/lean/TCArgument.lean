module
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCExtreme
public import problems.lamaison_sun_zhou_tight_cycles.lean.TCDeficit
@[expose] public section
namespace LSZTightCycles.ShortCycle

open scoped BigOperators
variable {k : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

theorem mass_loss_of_fiber {w : C → ℝ} (hw : weightOK w)
    (S : Finset (Tuple k C)) (i : Fin k) (ε : ℝ)
    (h : ∀ c, fiberMass w i c S≤ε) : mass w S≤ε := by
  rw [mass_eq_sum_fiber w S i]
  calc
    _ ≤ ∑ c, w c*ε := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (hw.1 c)
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

theorem core_finish
    {w : C → ℝ} (hw : weightOK w) (hk : 601≤k)
    (T K : Finset (Tuple k C)) (hKT : K⊆T)
    (first last : Fin k) (I : Finset (Fin k))
    (hne : first≠last) (hfirst : first∉I) (hlast : last∉I)
    (hcard : I.card=tcL k)
    (hAX : Disjoint (projection K last) (projection K first))
    (ha_le_x : colorMass w (projection K last)≤colorMass w (projection K first))
    (hlocal : ∀ j∈I, Disjoint (projection K j) (projection K first) ∨
      Disjoint (projection K j) (projection K last))
    (hloss : ∀ i c, fiberMass w i c (T\K)≤tcEps k)
    (hEuler : ∀ c∈projection K last, ∑ i, fiberMass w i c T=(k:ℝ)*mass w T)
    (hforce :
      (∀ c∈projection K last, ∀ j : Fin k, j≠last →
        (1/2:ℝ)<colorMass w (projection (K.filter fun t => t last=c) j)) →
      ∀ t∈T, t last∈projection K last → ∀ i, i≠last → t i∉projection K last)
    (houtside : ∀ t∈T, t last∉projection K last →
      t first∈(Finset.univ\(projection K last ∪ projection K first)) ∨
      t last∈(Finset.univ\(projection K last ∪ projection K first))) :
    mass w T≤tcDelta k := by
  classical
  by_contra! hbig
  have H := tc_core_mass k hk (mass w T) hbig
  have hmassloss := mass_loss_of_fiber hw (T\K) first (tcEps k) (hloss first)
  rw [mass_sdiff w hKT] at hmassloss
  have hq : (73/200:ℝ)<(k:ℝ)*mass w K := by
    have Hk : (0:ℝ)≤k := by positivity
    have H1 := mul_le_mul_of_nonneg_left
      (show mass w T - tcEps k ≤ mass w K by linarith) Hk
    exact H.2.trans_le H1
  obtain ⟨hsep,hq2⟩ := core_separation hw hk K first last I hne hfirst hlast hcard hAX ha_le_x hlocal hq
  have ht := tc_t_from_q k hk (colorMass w (projection K last)) (mass w K)
    (colorMass_nonneg hw _) (colorMass_le_one hw _) hq hq2
  have hprojection := core_fiber_projection hw hk T K hKT first last I hne hfirst hlast
    hcard hAX hsep hloss H.2 ht.1.le hEuler
  have hGood := hforce hprojection
  let A := projection K last
  let X := projection K first
  let D := (Finset.univ : Finset C) \ (A∪X)
  have hDA : Disjoint D A := by
    apply Finset.disjoint_left.mpr
    intro c hc hca
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union.mpr (Or.inl hca))
  have hDX : Disjoint D X := by
    apply Finset.disjoint_left.mpr
    intro c hc hcx
    exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_union.mpr (Or.inr hcx))
  have Hfinal := deficit_delta_upper hw hk T K first last hne A X D hKT hDA hDX
    (fun t ht => ⟨projection_mem ht first, projection_mem ht last⟩)
    hloss hGood houtside ht.1 ht.2
  exact not_lt_of_ge Hfinal hbig

end LSZTightCycles.ShortCycle
