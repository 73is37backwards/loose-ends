module

public import problems.stable_maximal_variation.lean.Density
public import problems.stable_maximal_variation.lean.RayApprox
public import problems.stable_maximal_variation.lean.ProfileBounds

@[expose] public section

set_option warningAsError true
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace StableMaximal

theorem upperClass {s : Set ℝ} (hs : IsUpperSet s) :
    s=∅ ∨ s=univ ∨ ∃ b, s=Ici b ∨ s=Ioi b := by
  by_cases hn : s=∅
  · exact Or.inl hn
  by_cases hu : s=univ
  · exact Or.inr (Or.inl hu)
  obtain ⟨q,hq⟩ := (ne_univ_iff_exists_notMem _).mp hu
  have hb : BddBelow s := ⟨q,fun y hy => le_of_not_gt (fun h => hq (hs h.le hy))⟩
  have hne := Set.nonempty_iff_ne_empty.mpr hn
  let b := sInf s
  have hl (y : ℝ) (hy : y∈s) : b≤y := csInf_le hb hy
  have hr (y : ℝ) (hy : b<y) : y∈s := by
    obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt hne hy
    exact hs hzy.le hz
  refine Or.inr (Or.inr ⟨b,?_⟩)
  by_cases h : b∈s
  · left; ext y;exact ⟨hl y,fun hby => hs hby h⟩
  · right; ext y;exact ⟨fun hy => (hl y hy).lt_of_ne (by rintro rfl; exact h hy),hr y⟩

theorem upperMeasurable {s : Set ℝ} (hs : IsUpperSet s) : MeasurableSet s := by
  rcases upperClass hs with rfl|rfl|⟨b,rfl|rfl⟩ <;> measurability

def ray (s : Set ℝ) := s.indicator (fun _ => (1:ℝ))
theorem rayBound (s : Set ℝ) (x : ℝ) : |ray s x|≤1 := by
  by_cases hx : x∈s <;> simp [ray,hx]
theorem rayMeas {s : Set ℝ} (hs : IsUpperSet s) : Measurable (ray s) := measurable_const.indicator (upperMeasurable hs)

theorem raySpan_meas_bdd {f : ℝ → ℝ} (hf : RaySpan f) : Measurable f ∧ ∃ M, ∀ x, |f x|≤M := by
  induction hf with
  | const a => exact ⟨measurable_const, |a|,fun _ => le_rfl⟩
  | add f _ s hs c ih =>
    obtain ⟨hm,M,hM⟩ := ih
    refine ⟨hm.add ((rayMeas hs).const_mul c),M+|c|,?_⟩
    intro x
    calc _ ≤ |f x|+|c| * |ray s x| := by rw [← abs_mul];exact abs_add_le _ _
         _ ≤ _ := add_le_add (hM x) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (rayBound s x) (abs_nonneg c))

structure Model (α : ℝ) (P : ℝ → ℝ → ℝ) (f : ℝ → ℝ) where
  u : ℝ → ℝ → ℝ
  ux : ℝ → ℝ → ℝ
  uxx : ℝ → ℝ → ℝ
  ut : ℝ → ℝ → ℝ
  m : ℝ
  flow : CurvatureFlow α u ux uxx ut
  rep : ∀ t>0, ∀ x, convolution (P t) f x=u t x
  lim : ∀ x, Tendsto (fun t => u t x) atTop (𝓝 m)
  dxBound : ∀ a>0, ∃ L, ∀ t≥a, ∀ x, |ux t x|≤L

theorem Model.lipschitz {α P f} (h : Model α P f) :
    ∀ a>0, ∃ L : NNReal, ∀t≥a, LipschitzWith L (h.u t) := by
  intro a ha
  obtain ⟨L,hL⟩ := h.dxBound a ha
  have hL0 := (abs_nonneg _).trans (hL a le_rfl 0)
  refine ⟨⟨L,hL0⟩,?_⟩
  intro t ht
  have hd := h.flow.dx t (ha.trans_le ht)
  apply lipschitzWith_of_nnNorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  change ‖deriv (h.u t) x‖≤L
  rw [(hd x).deriv,Real.norm_eq_abs]
  exact hL t ht x

def constModel {α P} (hP : ∀t>0, IsStableDensity α t (P t)) (c : ℝ) :
    Model α P (fun _ => c) where
  u := fun _ _ => c
  ux := 0
  uxx := 0
  ut := 0
  m := c
  flow := const_flow α c
  rep := by intro t ht x; simp [convolution,integral_mul_const,(hP t ht).mass]
  lim := fun _ => tendsto_const_nhds
  dxBound := by intro a _; exact ⟨0,fun _ _ _ => by simp⟩

def shiftedModel {α P} (h1 : 1<α) (h2 : α<2) (hP : ∀t>0, IsStableDensity α t (P t)) (b : ℝ) :
    Model α P (halfLine b) where
  u := fun t x => profile α t (x-b)
  ux := fun t x => px α t (x-b)
  uxx := fun t x => pxx α t (x-b)
  ut := fun t x => pt α t (x-b)
  m := 1/2
  flow := shifted_profile_isFlow h1 h2 b
  rep := fun _ ht x => stable_halfLine (by linarith) ht (hP _ ht) b x
  lim := fun x => profile_tends_half (by linarith) (x-b)
  dxBound := by intro a ha; exact ⟨_,fun t ht x => profile_px_bound (by linarith) ha ht (x-b)⟩

def Model.transfer {α P f g} (h : Model α P f) (he : ∀t>0, ∀x, convolution (P t) g x=convolution (P t) f x) :
    Model α P g := {h with rep := fun t ht x => (he t ht x).trans (h.rep t ht x)}

theorem ray_model {α P} (h1 : 1<α) (h2 : α<2) (hP : ∀t>0, IsStableDensity α t (P t)) {s : Set ℝ} (hs : IsUpperSet s) :
    Nonempty (Model α P (ray s)) := by
  rcases upperClass hs with rfl|rfl|⟨b,rfl|rfl⟩
  · exact ⟨(constModel hP 0).transfer (by intros; simp [convolution,ray])⟩
  · exact ⟨(constModel hP 1).transfer (by intros; simp [convolution,ray])⟩
  · refine ⟨(shiftedModel h1 h2 hP b).transfer ?_⟩
    intro t ht x;apply integral_congr_ae;apply Eventually.of_forall;intro y
    by_cases h : b≤x-y <;> simp [ray,halfLine,h]
  · refine ⟨(shiftedModel h1 h2 hP b).transfer ?_⟩
    intro t ht x;apply integral_congr_ae
    filter_upwards [volume.ae_ne (x-b)] with y hy
    have hh : b<x-y ↔ b≤x-y := ⟨le_of_lt,fun H => H.lt_of_ne (by intro h;apply hy;linarith)⟩
    by_cases h : b≤x-y
    · simp [ray,halfLine,h,hh.mpr h]
    · have hnot : x-y ∉ Ioi b := fun H => h (le_of_lt H)
      simp only [ray,Set.indicator_of_notMem hnot,halfLine,ite_eq_right h]

theorem conv_integrable_bdd {p f : ℝ → ℝ} (hi : Integrable p) (hm : Measurable f) {M : ℝ} (hb : ∀x,|f x|≤M) (x : ℝ) :
    Integrable (fun y => p y*f (x-y)) :=
  hi.mul_bdd (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs];exact hb _))

def addScaledModel {α P f g} (hP : ∀t>0, IsStableDensity α t (P t)) (c : ℝ)
    (hf : Model α P f) (hg : Model α P g) (fMeas : Measurable f) (gMeas : Measurable g)
    {Mf Mg : ℝ} (bf : ∀x, |f x|≤Mf) (bg : ∀x, |g x|≤Mg) :
    Model α P (fun x => f x+c*g x) where
  u := fun t x => hf.u t x+c*hg.u t x
  ux := fun t x => hf.ux t x+c*hg.ux t x
  uxx := fun t x => hf.uxx t x+c*hg.uxx t x
  ut := fun t x => hf.ut t x+c*hg.ut t x
  m := hf.m+c*hg.m
  flow := add_scaled_flow hf.flow hg.flow c
  rep := by
    intro t ht x; rw [← hf.rep t ht x,← hg.rep t ht x]
    unfold convolution
    have he (y : ℝ) : P t y*(f (x-y)+c*g (x-y))=P t y*f (x-y)+c*(P t y*g (x-y)) := by ring
    simp_rw [he]
    rw [integral_add (conv_integrable_bdd (hP t ht).integ fMeas bf x)
       ((conv_integrable_bdd (hP t ht).integ gMeas bg x).const_mul c),integral_const_mul]
  lim := fun x => (hf.lim x).add ((hg.lim x).const_mul c)
  dxBound := by
    intro a ha;obtain ⟨L,hL⟩ := hf.dxBound a ha;obtain ⟨K,hK⟩ := hg.dxBound a ha
    refine ⟨L+|c| * K,?_⟩;intro t ht x
    calc _ ≤ |hf.ux t x|+|c*hg.ux t x| := abs_add_le _ _
         _ ≤ _ := by rw [abs_mul]; exact add_le_add (hL t ht x) (mul_le_mul_of_nonneg_left (hK t ht x) (abs_nonneg _))

theorem raySpan_flow {α P f} (h1 : 1<α) (h2 : α<2) (hP : ∀t>0, IsStableDensity α t (P t)) (hf : RaySpan f) :
    Nonempty (Model α P f) := by
  induction hf with
  | const c => exact ⟨constModel hP c⟩
  | add f hf s hs c ih =>
    obtain ⟨F⟩ := ih
    obtain ⟨G⟩ := ray_model h1 h2 hP hs
    obtain ⟨fM,M,hM⟩ := raySpan_meas_bdd hf
    exact ⟨addScaledModel hP c F G fM (rayMeas hs) hM (rayBound s)⟩

end StableMaximal
