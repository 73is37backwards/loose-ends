module

public import problems.dfpp_circular_reconfiguration.lean.criterion
public import problems.dfpp_circular_reconfiguration.lean.metric

/-! A chord-distance formulation on the circle of perimeter one, with distinct points. -/

@[expose] public section

namespace PiecewiseRamsey

/-- Distinct vertices of a regular q-gon are separated by at least 1/q in arc distance. -/
theorem grid_arc_separation {q : ℕ} (qp : 0 < q) (t : ℝ)
    {i j : Fin q} (h : i ≠ j) :
    1/(q:ℝ) ≤ dist (liftPoint (t+gridPos i)) (liftPoint (t+gridPos j)) := by
  rw [coe_distance]
  have Q : 0 < (q:ℝ) := by exact_mod_cast qp
  have I : (i.val:ℝ) + 1 ≤ q := by
    exact_mod_cast (show i.val + 1 ≤ q from i.isLt)
  have J : (j.val:ℝ) + 1 ≤ q := by
    exact_mod_cast (show j.val + 1 ≤ q from j.isLt)
  have IN : 0 ≤ (i.val:ℝ) := by positivity
  have JN : 0 ≤ (j.val:ℝ) := by positivity
  have D : t + gridPos i - (t + gridPos j) = ((i.val:ℝ)-(j.val:ℝ))/q := by
    unfold gridPos
    rw [sub_div]
    ring
  rw [D]
  generalize round (((i.val:ℝ)-(j.val:ℝ))/q) = z
  have rewrite : ((i.val:ℝ)-(j.val:ℝ))/q - (z:ℝ) =
      ((i.val:ℝ)-(j.val:ℝ)-(z:ℝ)*(q:ℝ))/q := by
    field_simp
  rw [rewrite, abs_div, abs_of_pos Q]
  apply (div_le_div_iff_of_pos_right Q).2
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have Z : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have M : (z:ℝ)*(q:ℝ) ≤ (-1)*(q:ℝ) := mul_le_mul_of_nonneg_right Z Q.le
    exact (le_abs_self _).trans' (by linarith)
  · subst z
    push_cast
    simp only [zero_mul, sub_zero]
    have N : (i.val:ℤ) ≠ j.val := by
      intro N
      apply h
      exact Fin.ext (by exact_mod_cast N)
    have L : (1:ℤ) ≤ |(i.val:ℤ)-(j.val:ℤ)| := by
      rw [le_abs]
      omega
    exact_mod_cast L
  · have Z : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have M : (1:ℝ)*(q:ℝ) ≤ (z:ℝ)*(q:ℝ) := mul_le_mul_of_nonneg_right Z Q.le
    exact (neg_le_abs _).trans' (by linarith)


/-- Scaling the unit circle to perimeter one scales Euclidean chord distances by 1/(2π). -/
theorem unit_perimeter_chord_eq (p r : Circle) :
    dist ((p:ℂ)/((2*Real.pi:ℝ):ℂ)) ((r:ℂ)/((2*Real.pi:ℝ):ℂ)) =
      dist p r/(2*Real.pi) := by
  change _ = dist (p:ℂ) (r:ℂ)/(2*Real.pi)
  rw [dist_eq_norm, ←sub_div, norm_div, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]

/-- A monochromatic perturbation of an edge of a rotated regular q-gon.
Chord distances are normalized to the unit-perimeter circle, and the selected vertices
are distinct. -/
def ChordNearOrbit {q : ℕ} (H : Finset (Finset (Fin q))) : Prop :=
  ∀ C : Circle → Bool, ∀ ε > 0,
    ∃ (t : ℝ) (p : Fin q → Circle) (E : Finset (Fin q)) (b : Bool),
      E ∈ H ∧ Set.InjOn p ↑E ∧
        ∀ i ∈ E, dist (p i) (chordPoint (t+gridPos i))/(2*Real.pi) ≤ ε ∧ C (p i) = b

/-- Open-radius perturbations of real lifts and closed-radius distinct chord copies have
the same universal near-Ramsey property, without any regularity of the colouring. -/
theorem near_orbit_iff_chord_near_orbit {q : ℕ} (qp : 0 < q)
    {H : Finset (Finset (Fin q))} : NearOrbit H ↔ ChordNearOrbit H := by
  have co : UniformContinuous toComplex :=
    CompactSpace.uniformContinuous_of_continuous toComplex.continuous
  have inv : UniformContinuous toComplex.symm :=
    CompactSpace.uniformContinuous_of_continuous toComplex.continuous_symm
  have pi2 : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro hn C ε hε
    let D (t : ℝ) := C (toComplex (liftPoint t))
    have DP : PeriodOne D := by intro t m; unfold D; rw [addeq]
    obtain ⟨δ, hδ, U⟩ := Metric.uniformContinuous_iff.mp co (ε*(2*Real.pi)) (mul_pos hε pi2)
    have Q : 0 < (q:ℝ) := by exact_mod_cast qp
    let a : ℝ := 1/(q:ℝ)
    have ha : 0 < a := one_div_pos.mpr Q
    let d := min δ (a/3)
    have hd : 0 < d := lt_min hδ (by linarith only [ha])
    have dd : d ≤ δ := min_le_left _ _
    have da : d ≤ a/3 := min_le_right _ _
    obtain ⟨t, e, close, E, hE, b, common⟩ := hn D DP d hd
    let x (i : Fin q) := t+gridPos i
    let p (i : Fin q) := x i+e i
    have near : ∀ i, |p i-x i| < d := by
      intro i
      simpa only [p, add_sub_cancel_left] using close i
    have sep := lift_points_injective_of_separated x p (by linarith only [da,ha]) near
      (fun i j h => grid_arc_separation qp t h)
    refine ⟨t,fun i => toComplex (liftPoint (p i)),E,b,hE,
      (toComplex.injective.comp sep).injOn, ?_⟩
    intro i hi
    refine ⟨?_, common i hi⟩
    rw [←toComplex_apply]
    apply (div_le_iff₀ pi2).2
    exact (U ((coe_contracts _ _).trans_lt ((near i).trans_le dd))).le
  · intro hc C P ε hε
    have P' : Function.Periodic C (1:ℝ) := by
      intro x
      simpa only [Int.cast_one] using P x 1
    let D (p : Circle) := P'.lift (toComplex.symm p)
    obtain ⟨δ, hδ, U⟩ := Metric.uniformContinuous_iff.mp inv ε hε
    let η := (δ/2)/(2*Real.pi)
    have hη : 0 < η := div_pos (div_pos hδ (by norm_num)) pi2
    obtain ⟨t,p,E,b,hE,_,close⟩ := hc D η hη
    classical
    let x (i : Fin q) := t+gridPos i
    choose z Z M using fun i => choose_lift (toComplex.symm (p i)) (x i)
    let e (i : Fin q) := if i ∈ E then z i-x i else 0
    refine ⟨t,e,?_,E,hE,b,?_⟩
    · intro i
      by_cases hi : i ∈ E
      · rw [show e i = z i-x i from ite_eq_left hi, M i,
          ←toComplex.symm_apply_apply (liftPoint (x i)), toComplex_apply]
        apply U
        have hclose := (div_le_iff₀ pi2).mp ((close i hi).1)
        have ηeq : η*(2*Real.pi)=δ/2 := div_mul_cancel₀ _ (ne_of_gt pi2)
        rw [ηeq] at hclose
        exact hclose.trans_lt (by linarith)
      · simpa only [e, ite_eq_right hi, abs_zero] using hε
    · intro i hi
      have hh := (close i hi).2
      change P'.lift (toComplex.symm (p i)) = b at hh
      rw [←Z i] at hh
      change C (z i) = b at hh
      change C (x i+e i) = b
      have eq : x i+e i=z i := by
        rw [show e i=z i-x i from ite_eq_left hi]
        ring
      rw [eq]
      exact hh

/-- The recolouring criterion for the actual closed-chord near-Ramsey property. -/
theorem chord_nearly_rational_iff_no_cyclic_path {q : ℕ} {qp : 0 < q}
    {H : Finset (Finset (Fin q))}
    (orbit : ∀ (z : ℤ) (E : Finset (Fin q)), E ∈ H → E.image (shiftIndex qp z) ∈ H) :
    ChordNearOrbit H ↔ ¬HasCyclicPath qp (Proper H) :=
  (near_orbit_iff_chord_near_orbit qp).symm.trans (nearly_rational_iff_no_cyclic_path orbit)

end PiecewiseRamsey

namespace PiecewiseRamsey

/-- The Euclidean chord-distance criterion for any fixed rational family,
    specified as arbitrary vertex subsets of one common denominator grid. -/
theorem chord_rational_families_near_iff_no_cyclic_path {q : ℕ} (qp : 0 < q)
    (S : Finset (Finset (Fin q))) :
    ChordNearOrbit (orbitHull qp S) ↔ ¬HasCyclicPath qp (Proper (orbitHull qp S)) :=
  chord_nearly_rational_iff_no_cyclic_path (orbitHull_invariant qp S)

end PiecewiseRamsey
