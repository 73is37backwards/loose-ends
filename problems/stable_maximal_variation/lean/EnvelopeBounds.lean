module

public import problems.stable_maximal_variation.lean.UpperContact

@[expose] public section


set_option warningAsError true

open Set Filter Topology
namespace StableMaximal

def NoConcaveContact (f g : ℝ → ℝ) : Prop :=
  ∀ t, f t < g t → ∀ A B C : ℝ, A < 0 →
    ¬ IsLocalMax (fun u => g u-(A*u^2+B*u+C)) t

/-- An upper maximum principle on a compact interval for the envelope. -/
theorem envelope_bound_Icc (f g : ℝ → ℝ) (hg : Continuous g)
    (hc : NoConcaveContact f g) (a b M : ℝ)
    (ha : g a≤M) (hb : g b≤M) (hf : ∀ t∈Icc a b, f t≤M) :
    ∀ z∈Icc a b, g z≤M := by
  intro z hz
  by_contra! hbad
  have haz : a<z := by
    refine lt_of_le_of_ne hz.1 ?_
    intro e
    rw [← e] at hbad
    linarith
  have hzb : z<b := by
    refine lt_of_le_of_ne hz.2 ?_
    intro e
    rw [e] at hbad
    linarith
  let δ : ℝ := (g z-M)/(2*((z-a)*(b-z)))
  have hd : 0<δ := div_pos (by linarith) (by positivity)
  let φ : ℝ → ℝ := fun u => M+δ*(u-a)*(b-u)
  let h : ℝ → ℝ := fun u => g u-φ u
  have ha0 : h a≤0 := by simpa [h,φ] using sub_nonpos.mpr ha
  have hb0 : h b≤0 := by simpa [h,φ] using sub_nonpos.mpr hb
  have hzδ : δ*(z-a)*(b-z)=(g z-M)/2 := by dsimp [δ]; field_simp
  have hz0 : 0<h z := by dsimp [h,φ]; rw [hzδ]; linarith
  have hhcont : Continuous h := by dsimp [h,φ]; fun_prop
  obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (haz.trans hzb).le) hhcont.continuousOn
  have hzt : h z≤h t := htmax hz
  have hta : a<t := by
    by_contra! h'
    have e : t=a := le_antisymm h' ht.1
    rw [e] at hzt
    linarith
  have htb : t<b := by
    by_contra! h'
    have e : t=b := le_antisymm ht.2 h'
    rw [e] at hzt
    linarith
  have hφt : M≤φ t := by dsimp [φ]; nlinarith [mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]
  have hft : f t<g t := by
    have e : 0<h t := hz0.trans_le hzt
    dsimp [h] at e
    linarith [hf t ht]
  have hm := htmax.isLocalMax (Icc_mem_nhds hta htb)
  have he : h=(fun u => g u-((-δ)*u^2+δ*(a+b)*u+(M-δ*a*b))) := by
    funext u; dsimp [h,φ]; ring
  rw [he] at hm
  exact hc t hft _ _ _ (by linarith) hm

theorem interior_peak (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (a b c ε : ℝ) (hab : a<b) (hbc : b<c)
    (ha : g a<g b) (hcc : g c<g b) (hε : 0<ε) :
    ∃ t∈Icc a c, g b-ε<f t := by
  by_contra! h
  let M := max (max (g a) (g c)) (g b-ε)
  have hM : M<g b := by dsimp [M]; exact max_lt (max_lt ha hcc) (by linarith)
  have hbound := envelope_bound_Icc f g hg hc a c M
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (fun t ht => le_trans (h t ht) (le_max_right _ _)) b ⟨hab.le,hbc.le⟩
  exact (not_le_of_gt hM) hbound

theorem no_concave_sub_affine (f g : ℝ → ℝ) (hc : NoConcaveContact f g)
    (A B : ℝ) : NoConcaveContact (fun x => f x-(A*x+B)) (fun x => g x-(A*x+B)) := by
  intro t ht p q r hp hm
  have hfg : f t<g t := by linarith
  have he : (fun u => g u-(A*u+B)-(p*u^2+q*u+r)) =
      (fun u => g u-(p*u^2+(q+A)*u+(r+B))) := by funext u; ring
  rw [he] at hm
  exact hc t hfg p (q+A) (r+B) hp hm

/-- Bounds on the left half-line follow by a tiny affine tilt and the
compact maximum principle. -/
theorem envelope_bound_Iic (f g : ℝ → ℝ) (hg : Continuous g)
    (hc : NoConcaveContact f g) (b M U : ℝ) (hU : ∀ x, g x≤U)
    (hb : g b≤M) (hf : ∀ t≤b, f t≤M) :
    ∀ z≤b, g z≤M := by
  intro z hz
  by_contra! hbad
  have hzb : z<b := by
    refine lt_of_le_of_ne hz ?_
    intro e
    rw [e] at hbad
    linarith
  let δ : ℝ := (g z-M)/(2*(b-z))
  have hd : 0<δ := div_pos (by linarith) (by positivity)
  let a : ℝ := min z (b-(max 0 (U-M)+1)/δ)
  have haz : a≤z := min_le_left _ _
  have hab : a≤b := haz.trans hz
  have ha : g a-((-δ)*a+δ*b)≤M := by
    have h1 : a≤b-(max 0 (U-M)+1)/δ := min_le_right _ _
    have h2 : (max 0 (U-M)+1)/δ≤b-a := by linarith
    have h3 := (div_le_iff₀ hd).mp h2
    have h4 : U-M≤max 0 (U-M) := le_max_right _ _
    nlinarith [hU a]
  have hbb : g b-((-δ)*b+δ*b)≤M := by linarith
  have hfb (t : ℝ) (ht : t∈Icc a b) : f t-((-δ)*t+δ*b)≤M := by
    have h1 := mul_nonneg hd.le (sub_nonneg.mpr ht.2)
    nlinarith [hf t ht.2]
  have hgc : Continuous (fun x => g x-((-δ)*x+δ*b)) := by fun_prop
  have h := envelope_bound_Icc (fun x=>f x-((-δ)*x+δ*b))
    (fun x=>g x-((-δ)*x+δ*b)) hgc (no_concave_sub_affine f g hc (-δ) (δ*b)) a b M
    ha hbb hfb z ⟨haz,hz⟩
  have hδz : δ*(b-z)=(g z-M)/2 := by dsimp [δ]; field_simp
  nlinarith

theorem left_peak (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (U a b ε : ℝ) (hU : ∀ x, g x≤U) (hab : a<b)
    (ha : g b<g a) (hε : 0<ε) :
    ∃ t≤b, g a-ε<f t := by
  by_contra! h
  let M := max (g b) (g a-ε)
  have hM : M<g a := by dsimp [M]; exact max_lt ha (by linarith)
  have hbound := envelope_bound_Iic f g hg hc b M U hU (le_max_left _ _)
    (fun t ht => le_trans (h t ht) (le_max_right _ _)) a hab.le
  exact (not_le_of_gt hM) hbound

theorem envelope_bound_Ici (f g : ℝ → ℝ) (hg : Continuous g)
    (hc : NoConcaveContact f g) (a M U : ℝ) (hU : ∀ x, g x≤U)
    (ha : g a≤M) (hf : ∀ t≥a, f t≤M) :
    ∀ z≥a, g z≤M := by
  intro z hz
  by_contra! hbad
  have haz : a<z := by
    refine lt_of_le_of_ne hz ?_
    intro e
    rw [← e] at hbad
    linarith
  let δ : ℝ := (g z-M)/(2*(z-a))
  have hd : 0<δ := div_pos (by linarith) (by positivity)
  let b : ℝ := max z (a+(max 0 (U-M)+1)/δ)
  have hzb : z≤b := le_max_left _ _
  have hb : g b-(δ*b-δ*a)≤M := by
    have h1 : a+(max 0 (U-M)+1)/δ≤b := le_max_right _ _
    have h2 : (max 0 (U-M)+1)/δ≤b-a := by linarith
    have h3 := (div_le_iff₀ hd).mp h2
    have h4 : U-M≤max 0 (U-M) := le_max_right _ _
    nlinarith [hU b]
  have haa : g a-(δ*a-δ*a)≤M := by linarith
  have hfb (t : ℝ) (ht : t∈Icc a b) : f t-(δ*t-δ*a)≤M := by
    have h1 := mul_nonneg hd.le (sub_nonneg.mpr ht.1)
    nlinarith [hf t ht.1]
  have hgc : Continuous (fun x => g x-(δ*x+(-δ*a))) := by fun_prop
  have h := envelope_bound_Icc (fun x=>f x-(δ*x+(-δ*a)))
    (fun x=>g x-(δ*x+(-δ*a))) hgc (no_concave_sub_affine f g hc δ (-δ*a)) a b M
    (by simpa only [neg_mul, ← sub_eq_add_neg] using haa)
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hb)
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hfb) z ⟨hz,hzb⟩
  have hδz : δ*(z-a)=(g z-M)/2 := by dsimp [δ]; field_simp
  nlinarith

theorem right_peak (f g : ℝ → ℝ) (hg : Continuous g) (hc : NoConcaveContact f g)
    (U a b ε : ℝ) (hU : ∀ x, g x≤U) (hab : a<b)
    (hb : g a<g b) (hε : 0<ε) :
    ∃ t≥a, g b-ε<f t := by
  by_contra! h
  let M := max (g a) (g b-ε)
  have hM : M<g b := by dsimp [M]; exact max_lt hb (by linarith)
  have hbound := envelope_bound_Ici f g hg hc a M U hU (le_max_left _ _)
    (fun t ht => le_trans (h t ht) (le_max_right _ _)) b hab.le
  exact (not_le_of_gt hM) hbound

end StableMaximal
