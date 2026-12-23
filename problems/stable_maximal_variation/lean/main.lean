module

public import problems.stable_maximal_variation.lean.Averaging
public import problems.stable_maximal_variation.lean.RayFlow

@[expose] public section


set_option warningAsError true

open Set Filter Topology MeasureTheory
namespace StableMaximal

theorem bv_meas_bdd {f : ℝ → ℝ} (hf : BoundedVariationOn f univ) :
    Measurable f ∧ ∃ B, ∀ x, |f x|≤B := by
  let v := variationOnFromTo f univ 0
  have hv : Monotone v := by
    intro x y hxy
    exact variationOnFromTo.monotoneOn hf.locallyBoundedVariationOn (mem_univ 0)
      (mem_univ x) (mem_univ y) hxy
  have hvf : Monotone (v+f) := by
    intro x y hxy
    exact variationOnFromTo.add_self_monotoneOn hf.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ x) (mem_univ y) hxy
  have hmeas : Measurable f := by
    convert hvf.measurable.sub hv.measurable using 1
    funext x; simp [Pi.add_apply,Pi.sub_apply]
  refine ⟨hmeas, |f 0|+(eVariationOn f univ).toReal,?_⟩
  intro x
  have h := ENNReal.toReal_mono hf (eVariationOn.edist_le f (mem_univ x) (mem_univ 0))
  rw [← dist_edist,Real.dist_eq] at h
  have h' := abs_add_le (f x-f 0) (f 0)
  rw [sub_add_cancel] at h'
  linarith

theorem fullSup_eq_of_pos_eq (u v : ℝ → ℝ → ℝ) (h : ∀ t>0, ∀ x, u t x=v t x) :
    fullSup u=fullSup v := by
  funext x
  unfold fullSup
  congr 1
  ext z
  constructor <;> rintro ⟨t,ht,rfl⟩
  · exact ⟨t,ht,(h t ht x).symm⟩
  · exact ⟨t,ht,h t ht x⟩

theorem stable_ray_path_bound {α : ℝ} {P : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (h1 : 1<α) (h2 : α<2) (hP : ∀ t>0, IsStableDensity α t (P t))
    (hf : RaySpan f) (hBV : BoundedVariationOn f univ) :
    ∀ x l, pathOrdered x l →
      pathCost (fullSup (fun t => convolution (P t) f)) x l≤(eVariationOn f univ).toReal := by
  obtain ⟨M⟩ := raySpan_flow h1 h2 hP hf
  obtain ⟨hm,B,hB⟩ := bv_meas_bdd hBV
  have hU (t : ℝ) (ht : 0<t) (x : ℝ) : M.u t x≤B := by
    rw [← M.rep t ht x]
    exact (le_abs_self _).trans (avg_abs_le (P t) f (hP t ht).integ (hP t ht).nonneg
      (hP t ht).mass hm B hB x)
  have hV (t : ℝ) (ht : 0<t) : ∀ x l, pathOrdered x l →
      pathCost (M.u t) x l≤(eVariationOn f univ).toReal := by
    have he : M.u t=avg (P t) f := funext (fun x => (M.rep t ht x).symm)
    rw [he]
    exact avg_path_bound (P t) f (hP t ht).integ (hP t ht).nonneg
      (hP t ht).mass hm B _ hB (pathCost_le_eVariation f hBV)
  rw [fullSup_eq_of_pos_eq _ _ M.rep]
  exact fullSup_variation h1 h2 M.flow hU M.lim M.lipschitz hV

theorem pathCost_perturb (f g : ℝ → ℝ) (δ : ℝ) (hd : ∀ x, |f x-g x|≤δ)
    (a : ℝ) (l : List ℝ) :
    pathCost f a l≤pathCost g a l+2*(l.length : ℝ)*δ := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih =>
    have he : f b-f a=(f b-g b)+(g b-g a)-(f a-g a) := by ring
    have h := abs_add_le ((f b-g b)+(g b-g a)) (-(f a-g a))
    rw [← sub_eq_add_neg,abs_neg] at h
    have h' := abs_add_le (f b-g b) (g b-g a)
    rw [← he] at h
    simp only [pathCost,List.length_cons,Nat.cast_succ]
    linarith [ih b,hd a,hd b]

/-- Sharp variation contraction for the entire (new) intermediate stable
exponent interval, expressed for the actual convolution kernels. -/
theorem stable_positive_convolution_variation {α : ℝ} {P : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (h1 : 1<α) (h2 : α<2) (hP : ∀ t>0, IsStableDensity α t (P t))
    (hBV : BoundedVariationOn f univ) :
    eVariationOn (fullSup (fun t => convolution (P t) f)) univ≤eVariationOn f univ := by
  apply eVariation_le_of_pathComparison f _ hBV
  intro x l ho
  by_contra! hbad
  let V := (eVariationOn f univ).toReal
  let F := fullSup (fun t => convolution (P t) f)
  let δ := (pathCost F x l-V)/(2*(l.length : ℝ)+1)
  have hδ : 0<δ := div_pos (sub_pos.mpr hbad) (by positivity)
  have heq : (2*(l.length : ℝ)+1)*δ=pathCost F x l-V := by
    dsimp [δ]; field_simp
  obtain ⟨g,hg,hclose,hvar⟩ := bv_ray_approx hBV hδ
  have hgBV : BoundedVariationOn g univ := ne_top_of_le_ne_top hBV hvar
  obtain ⟨hfm,B,hB⟩ := bv_meas_bdd hBV
  obtain ⟨hgm,C,hC⟩ := bv_meas_bdd hgBV
  let G := fullSup (fun t => convolution (P t) g)
  have hU (t : ℝ) (ht : 0<t) (x : ℝ) : convolution (P t) f x≤B :=
    (le_abs_self _).trans (avg_abs_le _ _ (hP t ht).integ (hP t ht).nonneg (hP t ht).mass hfm B hB x)
  have hW (t : ℝ) (ht : 0<t) (x : ℝ) : convolution (P t) g x≤C :=
    (le_abs_self _).trans (avg_abs_le _ _ (hP t ht).integ (hP t ht).nonneg (hP t ht).mass hgm C hC x)
  have hd (x : ℝ) : |F x-G x|≤δ := by
    apply fullSup_uniform_le _ _ B C δ hU hW
    intro t ht y
    exact avg_uniform_le _ _ _ (hP t ht).integ (hP t ht).nonneg (hP t ht).mass
      hfm hgm B C δ hB hC (fun z => by rw [abs_sub_comm]; exact (hclose z).le) y
  have hpath := pathCost_perturb F G δ hd x l
  have hG := stable_ray_path_bound h1 h2 hP hg hgBV x l ho
  have hVR := ENNReal.toReal_mono hBV hvar
  change pathCost G x l≤_ at hG
  change pathCost F x l>V at hbad
  change (eVariationOn g univ).toReal≤V at hVR
  linarith

theorem abs_path_le (f : ℝ → ℝ) (x : ℝ) (l : List ℝ) :
    pathCost (fun x => |f x|) x l≤pathCost f x l := by
  induction l generalizing x with
  | nil => simp [pathCost]
  | cons y l ih => exact add_le_add (abs_abs_sub_abs_le_abs_sub _ _) (ih y)

theorem abs_variation_le (f : ℝ → ℝ) (hf : BoundedVariationOn f univ) :
    eVariationOn (fun x => |f x|) univ≤eVariationOn f univ :=
  eVariation_le_of_pathComparison f _ hf (fun x l hl =>
    (abs_path_le f x l).trans (pathCost_le_eVariation f hf x l hl))

/-- The actual unrestricted maximal operator, using the absolute value of
the original real input, cannot increase total variation. -/
theorem stable_maximal_variation {α : ℝ} {P : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (h1 : 1<α) (h2 : α<2) (hP : ∀ t>0, IsStableDensity α t (P t))
    (hf : BoundedVariationOn f univ) :
    eVariationOn (fullSup (fun t => convolution (P t) (fun x => |f x|))) univ
      ≤eVariationOn f univ := by
  have h := abs_variation_le f hf
  exact (stable_positive_convolution_variation h1 h2 hP (ne_top_of_le_ne_top hf h)).trans h

end StableMaximal
