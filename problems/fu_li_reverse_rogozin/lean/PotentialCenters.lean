module

public import problems.fu_li_reverse_rogozin.lean.LayerOrientation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

/-- A strictly convex potential on the positive half-line, with curvature
decreasing toward the right and unbounded values toward both ends. -/
structure PotentialData where
  V : ℝ→ℝ
  D : ℝ→ℝ
  DD : ℝ→ℝ
  m : ℝ
  hm : 0<m
  modeD : D m = 0
  derivV : ∀ x>0, HasDerivAt V (D x) x
  derivD : ∀ x>0, HasDerivAt D (DD x) x
  curvature : ∀ x>0, 0<DD x
  curvature_anti : AntitoneOn DD (Ioi 0)
  left_unbounded : ∀ v, ∃ x∈Ioo 0 m, v<V x
  right_unbounded : ∀ v, ∃ x∈Ioi m, v<V x

namespace PotentialData
variable (P : PotentialData)

lemma D_strict : StrictMonoOn P.D (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (P.derivD x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(P.derivD x hx).deriv]
    exact P.curvature x hx

lemma D_left {x : ℝ} (hx : 0<x) (hm : x≤P.m) : P.D x≤0 := by
  rw [←P.modeD]
  exact P.D_strict.monotoneOn hx P.hm hm

lemma D_right {x : ℝ} (hx : P.m≤x) : 0≤P.D x := by
  rw [←P.modeD]
  exact P.D_strict.monotoneOn P.hm (P.hm.trans_le hx) hx

lemma V_left : StrictAntiOn P.V (Ioc 0 P.m) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun x hx => (P.derivV x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(P.derivV x hx.1).deriv,←P.modeD]
    exact P.D_strict hx.1 P.hm hx.2

lemma V_right : StrictMonoOn P.V (Ici P.m) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (P.derivV x (P.hm.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(P.derivV x (P.hm.trans hx)).deriv,←P.modeD]
    exact P.D_strict P.hm (P.hm.trans hx) hx

lemma V_min {x : ℝ} (hx:0<x) : P.V P.m≤P.V x := by
  by_cases h : x≤P.m
  · exact P.V_left.antitoneOn ⟨hx,h⟩ ⟨P.hm,le_rfl⟩ h
  · exact P.V_right.monotoneOn (show P.m ∈ Ici P.m by simp) (le_of_not_ge h) (le_of_not_ge h)

/-- An equal-potential interval of a specified length straddling the mode. -/
structure LevelPair (P : PotentialData) (t : ℝ) where
  A : ℝ
  hA : 0<A
  hAm : A≤P.m
  hBm : P.m≤A+t
  eqV : P.V A=P.V (A+t)

theorem pair_exists (t : ℝ) (ht : 0≤t) : Nonempty (LevelPair P t) := by
  by_cases hz : t=0
  · subst t
    exact ⟨⟨P.m,P.hm,le_rfl,by simp,by simp⟩⟩
  have ht' : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
  have hstart : ∃ a : ℝ, 0<a ∧ a≤P.m ∧ P.m≤a+t ∧ 0≤P.V a-P.V (a+t) := by
    by_cases htm : t<P.m
    · refine ⟨P.m-t,by linarith,by linarith,by linarith,?_⟩
      rw [show P.m-t+t=P.m by ring]
      exact sub_nonneg.mpr (P.V_min (by linarith))
    · obtain ⟨a,ha,hv⟩ := P.left_unbounded (P.V (P.m+t))
      have hma : P.m≤a+t := by linarith [ha.1]
      have hV := P.V_right.monotoneOn hma (show P.m≤P.m+t by linarith) (show a+t≤P.m+t by linarith [ha.2])
      exact ⟨a,ha.1,ha.2.le,hma,by linarith⟩
  obtain ⟨a,ha,ham,hat,hV⟩ := hstart
  let W := fun x => P.V x-P.V (x+t)
  have hw : ContinuousOn W (Icc a P.m) := by
    intro x hx
    exact ((P.derivV x (ha.trans_le hx.1)).sub ((P.derivV (x+t) (by linarith [hx.1])).comp x ((hasDerivAt_id x).add_const t))).continuousAt.continuousWithinAt
  have hWm : W P.m≤0 := by
    dsimp [W]
    exact sub_nonpos.mpr (P.V_min (by linarith [P.hm]))
  obtain ⟨z,hz',hW⟩ := intermediate_value_Icc' ham hw (show (0:ℝ)∈Icc (W P.m) (W a) from ⟨hWm,hV⟩)
  refine ⟨⟨z,ha.trans_le hz'.1,hz'.2,by linarith [hz'.1],?_⟩⟩
  dsimp [W] at hW
  linarith

def left (t : ℝ) : ℝ := if h:0≤t then (Classical.choice (P.pair_exists t h)).A else P.m

def right (t : ℝ) : ℝ := P.left t+t

def center (t : ℝ) : ℝ := (P.left t+P.right t)/2

lemma left_pos (t : ℝ) (ht:0≤t) : 0<P.left t := by
  rw [left,dite_eq_left ht]; exact (Classical.choice (P.pair_exists t ht)).hA

lemma left_le (t : ℝ) (ht:0≤t) : P.left t≤P.m := by
  rw [left,dite_eq_left ht]; exact (Classical.choice (P.pair_exists t ht)).hAm

lemma mode_le_right (t : ℝ) (ht:0≤t) : P.m≤P.right t := by
  rw [right,left,dite_eq_left ht]; exact (Classical.choice (P.pair_exists t ht)).hBm

lemma roots_equal (t:ℝ) (ht:0≤t) : P.V (P.left t)=P.V (P.right t) := by
  rw [right,left,dite_eq_left ht]; exact (Classical.choice (P.pair_exists t ht)).eqV

/-- Any two equal-potential intervals, with the smaller width first, are
nested. In particular the interval of a given width is unique. -/
theorem pairs_nested {s t : ℝ} (A : LevelPair P s) (B : LevelPair P t) (hst : s≤t) :
    B.A≤A.A ∧ A.A+s≤B.A+t := by
  constructor
  · by_contra! h
    have H := P.V_left ⟨A.hA,A.hAm⟩ ⟨B.hA,B.hAm⟩ h
    have H' := P.V_right A.hBm B.hBm (show A.A+s<B.A+t by linarith)
    rw [A.eqV,B.eqV] at H
    linarith
  · by_contra! h
    have H := P.V_left ⟨B.hA,B.hAm⟩ ⟨A.hA,A.hAm⟩ (show B.A<A.A by linarith)
    have H' := P.V_right B.hBm A.hBm h
    rw [A.eqV,B.eqV] at H
    linarith

def chosenPair (t : ℝ) (ht:0≤t) : LevelPair P t :=
  ⟨P.left t,P.left_pos t ht,P.left_le t ht,P.mode_le_right t ht,P.roots_equal t ht⟩

lemma nested {s t : ℝ} (hs:0≤s) (hst:s≤t) :
    P.left t≤P.left s ∧ P.right s≤P.right t :=
  P.pairs_nested (P.chosenPair s hs) (P.chosenPair t (hs.trans hst)) hst

theorem center_lip (s t:ℝ) (hs:0≤s) (ht:0≤t) :
    |P.center s-P.center t|≤|s-t|/2 := by
  rcases le_total s t with H|H
  · obtain ⟨h1,h2⟩:=P.nested hs H
    rw [abs_le,abs_of_nonpos (sub_nonpos.mpr H)]
    dsimp [center,right] at h1 h2 ⊢
    constructor <;> linarith
  · obtain ⟨h1,h2⟩:=P.nested ht H
    rw [abs_le,abs_of_nonneg (sub_nonneg.mpr H)]
    dsimp [center,right] at h1 h2 ⊢
    constructor <;> linarith

/-- Equal-potential endpoints have a left slope at least as large in magnitude
as the right slope. This uses a direct antitone auxiliary function rather than
differentiating inverse level functions. -/
theorem slope_compare {a b : ℝ} (ha : 0<a) (ham:a≤P.m) (hmb:P.m≤b)
    (hV : P.V a=P.V b) : P.D b ≤ -P.D a := by
  let W := fun x => P.D x^2-2*P.DD P.m*P.V x
  have hW (x:ℝ) (hx:0<x) : HasDerivAt W (2*P.D x*(P.DD x-P.DD P.m)) x := by
    convert ((P.derivD x hx).pow 2).sub ((P.derivV x hx).const_mul (2*P.DD P.m)) using 1
    ring
  have hanti : AntitoneOn W (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (hW x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hW x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hW x hx).deriv]
      by_cases h : x≤P.m
      · have hD := P.D_left hx h
        have hDD := P.curvature_anti hx P.hm h
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hDD)
      · have hD := P.D_right (le_of_not_ge h)
        have hDD := P.curvature_anti P.hm hx (le_of_not_ge h)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hDD)
  have hh := hanti ha (ha.trans_le (ham.trans hmb)) (ham.trans hmb)
  dsimp [W] at hh
  rw [hV] at hh
  have hD₁ := P.D_left ha ham
  have hD₂ := P.D_right hmb
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0<P.D b-P.D a by linarith)
  nlinarith

/-- Monotonicity of the center with the length. Compare slopes at equal
potential and then compare equal outward displacements, using decreasing
curvature. -/
theorem center_mono : MonotoneOn P.center (Ici 0) := by
  intro s hs t ht hst
  obtain ⟨hleft,hright⟩ := P.nested hs hst
  let a := P.left s
  let b := P.right s
  let a' := P.left t
  let b' := P.right t
  let δ := a-a'
  have hδ : 0≤δ := sub_nonneg.mpr hleft
  have ha : 0<a := P.left_pos s hs
  have ha' : 0<a' := P.left_pos t ht
  have hb : 0<b := P.hm.trans_le (P.mode_le_right s hs)
  have hab : a≤b := (P.left_le s hs).trans (P.mode_le_right s hs)
  have hsl := P.slope_compare ha (P.left_le s hs) (P.mode_le_right s hs) (P.roots_equal s hs)
  let R := fun x : ℝ => -P.D (a-x)-P.D (b+x)
  have hR (x:ℝ) (hx:x∈Icc 0 δ) : HasDerivAt R (P.DD (a-x)-P.DD (b+x)) x := by
    have hp : 0<a-x := by dsimp [δ] at hx; linarith [hx.2,ha']
    have hq : 0<b+x := by linarith [hx.1]
    convert (((P.derivD (a-x) hp).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))).neg).sub
      ((P.derivD (b+x) hq).comp x ((hasDerivAt_id x).const_add b)) using 1
    · rfl
    · ring
  have hRm : MonotoneOn R (Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hR x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hR x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hR x hx').deriv]
      have hp : 0<a-x := by dsimp [δ] at hx'; linarith [hx'.2,ha']
      have hq : 0<b+x := by linarith [hx'.1]
      have hab' : a-x≤b+x := by linarith [hx'.1]
      exact sub_nonneg.mpr (P.curvature_anti hp hq hab')
  have hRp (x:ℝ) (hx:x∈Icc 0 δ) : 0≤R x := by
    have H := hRm ⟨le_rfl,hδ⟩ hx hx.1
    have h0 : 0≤R 0 := by dsimp [R]; simp; linarith
    exact h0.trans H
  let H := fun x : ℝ => P.V (a-x)-P.V (b+x)
  have hH (x:ℝ) (hx:x∈Icc 0 δ) : HasDerivAt H (R x) x := by
    have hp : 0<a-x := by dsimp [δ] at hx; linarith [hx.2,ha']
    have hq : 0<b+x := by linarith [hx.1]
    convert ((P.derivV (a-x) hp).comp x ((hasDerivAt_const x a).sub (hasDerivAt_id x))).sub
      ((P.derivV (b+x) hq).comp x ((hasDerivAt_id x).const_add b)) using 1
    · rfl
    · dsimp [R]; ring
  have hHm : MonotoneOn H (Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hH x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hH x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hH x (interior_subset hx)).deriv]
      exact hRp x (interior_subset hx)
  have hHV := hHm ⟨le_rfl,hδ⟩ ⟨hδ,le_rfl⟩ hδ
  have h0 : H 0=0 := by dsimp [H,a,b]; simp [P.roots_equal s hs]
  have hδa : a-δ=a' := by dsimp [δ]; ring
  rw [h0] at hHV
  dsimp [H] at hHV
  rw [hδa] at hHV
  have hVb : P.V a'=P.V b' := P.roots_equal t ht
  rw [hVb] at hHV
  have hcompare : b+δ≤b' := by
    by_contra! hn
    have H := P.V_right (P.mode_le_right t ht) (show P.m≤b+δ by linarith [P.mode_le_right s hs]) hn
    linarith
  change (a+b)/2≤(a'+b')/2
  dsimp [δ] at hcompare
  linarith

theorem center_cont : ContinuousOn P.center (Ici 0) := by
  apply LipschitzOnWith.continuousOn (K:=1/2)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  simp only [Real.dist_eq]
  have h := P.center_lip s t hs ht
  change |P.center s-P.center t|≤(1/2:ℝ)*|s-t|
  linarith

lemma center_lower (t:ℝ) (ht:0≤t) : t/2≤P.center t := by
  dsimp [center,right]
  linarith [P.left_pos t ht]


lemma band_center (t:ℝ) : band (P.center t) t = Icc (P.left t) (P.right t) := by
  unfold band center right
  congr 1 <;> ring

lemma V_left_value (v : ℝ) (hv : P.V P.m < v) : ∃ a∈Ioo 0 P.m, P.V a=v := by
  obtain ⟨x,hx,hxv⟩ := P.left_unbounded v
  have hc : ContinuousOn P.V (Icc x P.m) :=
    fun z hz => (P.derivV z (hx.1.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' hx.2.le hc (show v∈Icc (P.V P.m) (P.V x) from ⟨hv.le,hxv.le⟩)
  have ham : a<P.m := lt_of_le_of_ne ha.2 (by intro h; rw [h] at he; linarith)
  exact ⟨a,⟨hx.1.trans_le ha.1,ham⟩,he⟩

lemma V_right_value (v : ℝ) (hv : P.V P.m < v) : ∃ b∈Ioi P.m, P.V b=v := by
  obtain ⟨x,hx,hxv⟩ := P.right_unbounded v
  have hc : ContinuousOn P.V (Icc P.m x) :=
    fun z hz => (P.derivV z (P.hm.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hx.le hc (show v∈Icc (P.V P.m) (P.V x) from ⟨hv.le,hxv.le⟩)
  have hmb : P.m<b := lt_of_le_of_ne hb.1 (by intro h; rw [← h] at he; linarith)
  exact ⟨b,hmb,he⟩

lemma level_of_value (v : ℝ) (hv : P.V P.m<v) : ∃ t≥0,
    P.V (P.left t)=v ∧ P.left t<P.m ∧ P.m<P.right t := by
  obtain ⟨a,ha,hA⟩ := P.V_left_value v hv
  obtain ⟨b,hb,hB⟩ := P.V_right_value v hv
  have hb' : P.m<b := hb
  let t := b-a
  have ht : 0≤t := by dsimp [t]; linarith [ha.2,hb']
  let R : LevelPair P t := ⟨a,ha.1,ha.2.le,by dsimp [t]; linarith [hb'],hA.trans (by rw [show a+t=b by dsimp [t];ring,hB])⟩
  have h1 := (P.pairs_nested R (P.chosenPair t ht) (le_refl t)).1
  have h2 := (P.pairs_nested (P.chosenPair t ht) R (le_refl t)).1
  have he : P.left t=a := le_antisymm h1 h2
  refine ⟨t,ht,by rwa [he],by rw [he]; exact ha.2,?_⟩
  rw [right,he]
  dsimp [t]; linarith [hb']

lemma level_interval {t : ℝ} (ht:0≤t) {x:ℝ} (hx:0<x) :
    P.V x < P.V (P.left t) ↔ x∈Ioo (P.left t) (P.right t) := by
  have ha := P.left_pos t ht
  have ham := P.left_le t ht
  have hmb := P.mode_le_right t ht
  have he := P.roots_equal t ht
  constructor
  · intro H
    constructor
    · by_contra! h
      have hh := P.V_left.antitoneOn ⟨hx,h.trans ham⟩ ⟨ha,ham⟩ h
      linarith
    · by_contra! h
      have hh := P.V_right.monotoneOn hmb (hmb.trans h) h
      linarith
  · intro H
    by_cases h : x≤P.m
    · exact P.V_left ⟨ha,ham⟩ ⟨hx,h⟩ H.1
    · have hh := P.V_right (le_of_not_ge h) hmb H.2
      linarith

/-- Turn the abstract potential into the level interval model required by
the actual layer-cake convolution comparison. Only the single point 0 and
interval endpoints are ignored. -/
def toLevelModel (f:ℝ→ℝ) (hpos:∀x>0,0<f x) (hzero:∀x<0,f x=0)
    (hlog:∀x>0,P.V x = -Real.log (f x)) : LevelModel f where
  center := P.center
  mono := P.center_mono
  cont := P.center_cont
  lower := P.center_lower
  lip := fun s hs t ht => P.center_lip s t hs ht
  levels := by
    intro u hu
    let v := -Real.log u
    have H (x:ℝ) (hx:0<x) : u<f x ↔ P.V x<v := by
      rw [hlog x hx,show v= -Real.log u from rfl,neg_lt_neg_iff,Real.log_lt_log_iff hu (hpos x hx)]
    by_cases hv : P.V P.m<v
    · obtain ⟨t,ht,he,_,_⟩ := P.level_of_value v hv
      refine ⟨t,ht,?_⟩
      rw [P.band_center t]
      filter_upwards [Measure.ae_ne (volume:Measure ℝ) 0,
        Measure.ae_ne (volume:Measure ℝ) (P.left t),
        Measure.ae_ne (volume:Measure ℝ) (P.right t)] with x hx hxa hxb
      by_cases hp : 0<x
      · rw [H x hp,←he,P.level_interval ht hp]
        simp only [mem_Ioo,mem_Icc]
        exact ⟨fun h=>⟨h.1.le,h.2.le⟩,fun h=>⟨lt_of_le_of_ne h.1 hxa.symm,lt_of_le_of_ne h.2 hxb⟩⟩
      · rw [hzero x (lt_of_le_of_ne (le_of_not_gt hp) hx)]
        have hh := P.left_pos t ht
        simp only [mem_Icc]
        constructor
        · intro H'; linarith
        · intro H'; linarith [H'.1]
    · refine ⟨0,le_rfl,?_⟩
      filter_upwards [Measure.ae_ne (volume:Measure ℝ) 0,Measure.ae_ne (volume:Measure ℝ) (P.center 0)] with x hx hxc
      have hband : x∉band (P.center 0) 0 := by
        simp [band,hxc]
      rw [iff_false_intro hband]
      by_cases hp : 0<x
      · rw [H x hp]
        exact iff_false_intro (fun hh => hv ((P.V_min hp).trans_lt hh))
      · rw [hzero x (lt_of_le_of_ne (le_of_not_gt hp) hx)]
        exact iff_false_intro (not_lt_of_ge hu.le)

end PotentialData

/-- The single exponential, including either chosen density value at 0. -/
def exponentialLevelModel (f:ℝ→ℝ) (r:ℝ) (hr:0<r)
    (hpos:∀x>0,f x=r*Real.exp (-r*x)) (hzero:∀x<0,f x=0) : LevelModel f where
  center := fun t => t/2
  mono := by intro s hs t ht hst; linarith
  cont := (continuous_id.div_const 2).continuousOn
  lower := by simp
  lip := by
    intro s hs t ht
    rw [show s/2-t/2=(s-t)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  levels := by
    intro u hu
    by_cases h : u<r
    · let t := Real.log (r/u)/r
      have ht : 0<t := div_pos (Real.log_pos ((one_lt_div hu).mpr h)) hr
      refine ⟨t,ht.le,?_⟩
      have he : band (t/2) t=Icc 0 t := by unfold band; congr 1 <;> ring
      rw [he]
      filter_upwards [Measure.ae_ne (volume:Measure ℝ) 0,Measure.ae_ne (volume:Measure ℝ) t] with x hx hxt
      by_cases hp : 0<x
      · rw [hpos x hp]
        have hh : u<r*Real.exp (-r*x) ↔ x<t := by
          rw [← Real.log_lt_log_iff hu (mul_pos hr (Real.exp_pos _)),Real.log_mul hr.ne' (Real.exp_ne_zero _),Real.log_exp]
          dsimp [t]
          rw [lt_div_iff₀ hr,Real.log_div hr.ne' hu.ne']
          constructor <;> intro H <;> linarith
        rw [hh]
        exact ⟨fun H => ⟨hp.le,H.le⟩,fun H=>lt_of_le_of_ne H.2 hxt⟩
      · rw [hzero x (lt_of_le_of_ne (le_of_not_gt hp) hx)]
        constructor
        · intro H; linarith
        · intro H; exact (hp (lt_of_le_of_ne H.1 hx.symm)).elim
    · refine ⟨0,le_rfl,?_⟩
      filter_upwards [Measure.ae_ne (volume:Measure ℝ) 0] with x hx
      have hband : x∉band (0/2) 0 := by simp [band,hx]
      rw [iff_false_intro hband]
      by_cases hp : 0<x
      · rw [hpos x hp]
        have H : Real.exp (-r*x)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hprod := mul_le_mul_of_nonneg_left H hr.le
        exact iff_false_intro (not_lt_of_ge (by linarith))
      · rw [hzero x (lt_of_le_of_ne (le_of_not_gt hp) hx)]
        exact iff_false_intro (not_lt_of_ge hu.le)

end ReverseRogozin.Heterogeneous

#print axioms ReverseRogozin.Heterogeneous.PotentialData.toLevelModel

#print axioms ReverseRogozin.Heterogeneous.exponentialLevelModel
