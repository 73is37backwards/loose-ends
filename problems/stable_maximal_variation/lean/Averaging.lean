module

public import problems.stable_maximal_variation.lean.VariationBridge
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


set_option warningAsError true

open Set Filter Topology MeasureTheory
namespace StableMaximal

/-- Written locally to be definitionally identical to the stable density
convolution, avoiding an import cycle. -/
noncomputable def avg (p f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, p y * f (x-y)

theorem translated_path_ordered (a y : ℝ) (l : List ℝ) (ho : pathOrdered a l) :
    pathOrdered (a-y) (l.map (·-y)) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih =>
    exact ⟨sub_le_sub_right ho.1 y,ih b ho.2⟩

theorem weighted_integrable (p f : ℝ → ℝ) (hp : Integrable p)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x|≤B) (x : ℝ) :
    Integrable (fun y => p y*f (x-y)) := by
  apply (hp.norm.const_mul B).mono'
  · exact (hp.aestronglyMeasurable.mul (hf.comp (by fun_prop)).aestronglyMeasurable)
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hB (x-y)) (abs_nonneg _)).trans (by ring_nf; rfl)

theorem avg_path_integrable (p f : ℝ → ℝ) (hp : Integrable p) (hp0 : ∀ y, 0≤p y)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x|≤B) (a : ℝ) (l : List ℝ) :
    Integrable (fun y => p y*pathCost f (a-y) (l.map (·-y))) := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih =>
    have h := (weighted_integrable p f hp hf B hB b).sub (weighted_integrable p f hp hf B hB a)
    have h' : Integrable (fun y => p y*(f (b-y)-f (a-y))) := by
      convert h using 1; funext y; simp only [Pi.sub_apply]; ring
    have hi : Integrable (fun y => p y*|f (b-y)-f (a-y)|) := by
      simpa only [abs_mul,abs_of_nonneg (hp0 _)] using h'.abs
    convert hi.add (ih b) using 1
    funext y; simp only [List.map_cons,pathCost,Pi.add_apply]; ring

theorem avg_path_cost_le_integral (p f : ℝ → ℝ) (hp : Integrable p)
    (hp0 : ∀ y, 0≤p y) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x|≤B)
    (a : ℝ) (l : List ℝ) :
    pathCost (avg p f) a l≤∫ y, p y*pathCost f (a-y) (l.map (·-y)) := by
  induction l generalizing a with
  | nil => simp [pathCost]
  | cons b l ih =>
    have hb := weighted_integrable p f hp hf B hB b
    have ha := weighted_integrable p f hp hf B hB a
    have hi : Integrable (fun y => p y*(f (b-y)-f (a-y))) := by
      convert hb.sub ha using 1; funext y; simp only [Pi.sub_apply]; ring
    have hdiff : avg p f b-avg p f a=∫ y, p y*(f (b-y)-f (a-y)) := by
      rw [avg,avg,← integral_sub hb ha]; congr 1; funext y; ring
    have hbound := norm_integral_le_integral_norm (μ := volume) (f := fun y => p y*(f (b-y)-f (a-y)))
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp0 _)] at hbound
    rw [← hdiff] at hbound
    have hfirst : Integrable (fun y => p y*|f (b-y)-f (a-y)|) := by
      simpa only [abs_mul,abs_of_nonneg (hp0 _)] using hi.abs
    simp only [pathCost,List.map_cons,mul_add]
    rw [integral_add hfirst (avg_path_integrable p f hp hp0 hf B hB b l)]
    exact add_le_add hbound (ih b)

theorem avg_path_bound (p f : ℝ → ℝ) (hp : Integrable p)
    (hp0 : ∀ y, 0≤p y) (hp1 : ∫ y, p y=1)
    (hf : Measurable f) (B V : ℝ) (hB : ∀ x, |f x|≤B)
    (hV : ∀ a l, pathOrdered a l → pathCost f a l≤V) :
    ∀ a l, pathOrdered a l → pathCost (avg p f) a l≤V := by
  intro a l ho
  apply (avg_path_cost_le_integral p f hp hp0 hf B hB a l).trans
  have hh : (∫ y, p y*pathCost f (a-y) (l.map (·-y)))≤∫ y, p y*V := by
    apply integral_mono (avg_path_integrable p f hp hp0 hf B hB a l) (hp.mul_const V)
    intro y
    exact mul_le_mul_of_nonneg_left (hV _ _ (translated_path_ordered a y l ho)) (hp0 y)
  simpa only [integral_mul_const,hp1,one_mul] using hh

theorem avg_uniform_le (p f g : ℝ → ℝ) (hp : Integrable p) (hp0 : ∀ y, 0≤p y)
    (hp1 : ∫ y, p y=1) (hf : Measurable f) (hg : Measurable g)
    (B C δ : ℝ) (hB : ∀ x, |f x|≤B) (hC : ∀ x, |g x|≤C)
    (hd : ∀ x, |f x-g x|≤δ) (x : ℝ) : |avg p f x-avg p g x|≤δ := by
  have hfi := weighted_integrable p f hp hf B hB x
  have hgi := weighted_integrable p g hp hg C hC x
  have hdif : avg p f x-avg p g x=∫ y, p y*(f (x-y)-g (x-y)) := by
    rw [avg,avg,← integral_sub hfi hgi]; congr 1; funext y; ring
  have hi : Integrable (fun y => p y*(f (x-y)-g (x-y))) := by
    convert hfi.sub hgi using 1; funext y; simp only [Pi.sub_apply]; ring
  have hfirst := norm_integral_le_integral_norm (μ := volume) (f := fun y => p y*(f (x-y)-g (x-y)))
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp0 _)] at hfirst
  rw [← hdif] at hfirst
  have hsecond : (∫ y, p y*|f (x-y)-g (x-y)|)≤∫ y, p y*δ := by
    apply integral_mono (by simpa only [abs_mul,abs_of_nonneg (hp0 _)] using hi.abs) (hp.mul_const δ)
    intro y; exact mul_le_mul_of_nonneg_left (hd (x-y)) (hp0 y)
  exact hfirst.trans (by simpa only [integral_mul_const,hp1,one_mul] using hsecond)

theorem avg_abs_le (p f : ℝ → ℝ) (hp : Integrable p) (hp0 : ∀ y, 0≤p y)
    (hp1 : ∫ y, p y=1) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, |f x|≤B) (x : ℝ) : |avg p f x|≤B := by
  simpa [avg] using avg_uniform_le p f (fun _=>0) hp hp0 hp1 hf measurable_const B 0 B hB (by simp) (by simpa using hB) x

theorem fullSup_uniform_le (u v : ℝ → ℝ → ℝ) (U V δ : ℝ)
    (hU : ∀ t>0, ∀ x, u t x≤U) (hV : ∀ t>0, ∀ x, v t x≤V)
    (hd : ∀ t>0, ∀ x, |u t x-v t x|≤δ) (x : ℝ) :
    |fullSup u x-fullSup v x|≤δ := by
  have huv : fullSup u x≤fullSup v x+δ := by
    change sSup ((fun t => u t x) '' Ioi 0)≤_
    have hn : ((fun t => u t x) '' Ioi 0).Nonempty := ⟨u 1 x,1,by norm_num,rfl⟩
    apply csSup_le hn
    rintro _ ⟨t,ht,rfl⟩
    have hh := le_csSup (fullSup_bddAbove v x V hV) ⟨t,ht,rfl⟩
    change v t x≤fullSup v x at hh
    change u t x≤fullSup v x+δ
    linarith [le_abs_self (u t x-v t x),hd t ht x]
  have hvu : fullSup v x≤fullSup u x+δ := by
    change sSup ((fun t => v t x) '' Ioi 0)≤_
    have hn : ((fun t => v t x) '' Ioi 0).Nonempty := ⟨v 1 x,1,by norm_num,rfl⟩
    apply csSup_le hn
    rintro _ ⟨t,ht,rfl⟩
    have hh := le_csSup (fullSup_bddAbove u x U hU) ⟨t,ht,rfl⟩
    change u t x≤fullSup u x at hh
    change v t x≤fullSup u x+δ
    linarith [neg_le_abs (u t x-v t x),hd t ht x]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end StableMaximal
