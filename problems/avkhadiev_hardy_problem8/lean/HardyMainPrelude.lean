module
public import problems.avkhadiev_hardy_problem8.lean.HardyMass
public import problems.avkhadiev_hardy_problem8.lean.HardySmoothAdmissibility
public import problems.avkhadiev_hardy_problem8.lean.HardyTestBridge

@[expose] public section

namespace AvkhadievHardyProblem8

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace HardyMainPrelude
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def profileCut {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : E n → ℝ :=
  fun x => HardyMass.cutoff y L x * HardyMass.U p F y x

def energyCut {n : ℕ} (p : ℝ) (F : Set (E n)) (y : E n) (L : ℝ) : ℝ :=
  HardySmoothAdmissibility.hardyEnergy volume F p (profileCut p F y L)

theorem mass_matches {n : ℕ} (p : ℝ) (_hp : 0 < p) (F : Set (E n)) (y : E n)
    (hF : IsClosed F) (hy : y ∈ F) (L : ℝ) :
    HardySmoothAdmissibility.hardyMass volume F p (profileCut p F y L) = HardyMass.cutMass p F y L := by
  unfold HardySmoothAdmissibility.hardyMass HardySmoothAdmissibility.mass profileCut HardyMass.cutMass
  apply setIntegral_congr_fun hF.measurableSet.compl
  intro x hx
  have hd := (hF.notMem_iff_infDist_pos ⟨y,hy⟩).mp hx
  have hχ := HardyMass.cutoff_nonneg y x L
  have hU := (HardyMass.U_pos p F y x).le
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hχ hU), Real.mul_rpow hχ hU]
  unfold HardyMass.weight
  rw [Real.rpow_neg hd.le]
  norm_num [Real.rpow_ofNat]
  ring

/-- Assemble the remaining scalar limiting comparison with actual domain masses.
The only analytical assumptions here are the limiting cutoff inequality and
the Minkowski estimate for the actual radial profile, supplied in separate files. -/
theorem bound_from_radial_estimates {n : ℕ} (hn : 4 ≤ n) (p lam : ℝ) (hp : 1 ≤ p)
    (F : Set (E n)) (y : E n) (hF : IsClosed F) (hy : y ∈ F) (hΩ : Fᶜ.Nonempty)
    (hLower : ∀ L ≥ 1, lam * HardyMass.cutMass p F y L ≤ energyCut p F y L)
    (hUpper : ∀ L ≥ 1, energyCut p F y L ^ (1 / p) ≤
      ((n:ℝ)-2)/p * HardyMass.cutMass p F y L ^ (1 / p) +
      (1 / L) * HardyMass.outerMass p F y L ^ (1 / p)) :
    lam ≤ (((n:ℝ)-2)/p)^p := by
  let M := HardyMass.cutMass p F y
  let O := HardyMass.outerMass p F y
  let En := energyCut p F y
  let C := ((n:ℝ)-2)/p
  let B := 10*(Real.exp 1)^n*(volume (closedBall (0:E n) 1)).toReal
  let core := fun L : ℝ => M (max 1 L)
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ C := div_nonneg (by linarith) hp0.le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨m, hm, hM⟩ := HardyMass.cutMass_pos_eventually p hp0 F y hF hy hΩ
  have hnneg (L : ℝ) : 0 ≤ O L := by
    exact integral_nonneg_of_ae (ae_of_all _ (HardyMass.weight_nonneg p F y))
  have hOb : ∀ᶠ L : ℝ in atTop, O L ≤ B*L := (eventually_ge_atTop (1:ℝ)).mono fun L hL =>
    (HardyMass.outer_bound p hp0 F y hF hy L hL).2
  have hcore : Monotone core := by
    intro a b hab
    exact HardyMass.cutMass_mono p hp0 F y hF hy (le_max_left 1 a) (max_le_max le_rfl hab)
  have hcoreM : ∀ᶠ L in atTop, core L ≤ M L := (eventually_ge_atTop (1:ℝ)).mono fun L hL => by
    simp [core, max_eq_right hL]
  have hOcore : ∀ᶠ L in atTop, O L ≤ core (2*L) :=
    (eventually_ge_atTop (1:ℝ)).mono fun L hL => by
      simpa only [core, max_eq_right (by linarith : 1 ≤ 2*L)] using
        HardyMass.outer_le_double_cut p hp0 F y hF hy L hL
  let T := { L : ℝ // 1 ≤ L }
  let v : ℝ → ℕ → T := fun L _ => ⟨max 1 L, le_max_left 1 L⟩
  apply HardyTestBridge.weighted_hardy_upper_bound n p lam m B
    (fun t : T => M t) (fun t : T => En t) v M En O core (fun L => 2*L)
    hn hp hm hB (fun t => hLower t t.2) ?_ hM
    (Filter.Eventually.of_forall hnneg) hOb
    ((eventually_ge_atTop (1:ℝ)).mono fun L hL => hUpper L hL)
    (fun _ => ⟨hcore,hcoreM,hOcore⟩)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  simp [v, max_eq_right hL]

#print axioms mass_matches
#print axioms bound_from_radial_estimates
end
end HardyMainPrelude

end AvkhadievHardyProblem8
