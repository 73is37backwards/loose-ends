module

public import problems.dense_cyclic_sums.lean.KahnLight
public import problems.dense_cyclic_sums.lean.RoundingThresholds

@[expose] public section

noncomputable section

namespace DenseCyclicSums

open Finset FinLaw
open scoped BigOperators

variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G] [DecidableEq C]
  [AddCommGroup G]

omit [Fintype C] [DecidableEq C] [AddCommGroup G] in
lemma multiplicity_sum (I : DenseInstance G C) : ∑ a : G, I.multiplicity a = I.X.card := by
  classical
  unfold DenseInstance.multiplicity
  -- Count each occurrence exactly once, at its own label.
  calc
    (∑ a : G, (I.X.filter (fun x => I.label x=a)).card) =
        ∑ a : G, ∑ x ∈ I.X, if I.label x=a then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      simp
    _ = _ := by rw [sum_comm]; simp

/-- All internal facts produced by cutting a scaled low-weight fractional
matching according to a threshold pack and the Cayley partition. -/
structure RoundingSetup (I : DenseInstance G C) (w : Edge G C → ℝ)
    (Cbound η κ : ℝ) (T : RoundingThresholds I.multiplicity Cbound η κ) where
  cls : G → G
  heavy : Edge G C → ℝ
  light : Edge G C → ℝ
  heavyNonneg : ∀ e, 0≤heavy e
  heavyOff : ∀ e ∉ I.edges, heavy e=0
  heavyCap : ∀ v, load heavy v≤1
  heavyLabel : ∀ e, I.label e.1 ∉ heavyLabels I.multiplicity T.high → heavy e=0
  heavyInternal : ∀ x y z, cls y≠cls z → heavy (x,y,z)=0
  lightLabel : ∀ e, I.label e.1 ∈ heavyLabels I.multiplicity T.high → light e=0
  data : LightData I light (pairMass heavy) cls η (Cbound/(Fintype.card G:ℝ))
      (Cbound*T.low) (clusterBound T.K η)
  mass_bound : mass w-5*η*(Fintype.card G:ℝ)≤mass heavy+mass light

set_option maxHeartbeats 800000 in
theorem prepare_rounding (I : DenseInstance G C) (w : Edge G C → ℝ)
    (Cbound η κ : ℝ) (hC : 0≤Cbound) (hη : 0<η) (hη' : η<1)
    (T : RoundingThresholds I.multiplicity Cbound η κ)
    (hw : IsFractionalMatching I.edges w) (hc : Fintype.card C≤Fintype.card G)
    (hbound : ∀ e, w e≤Cbound/(Fintype.card G:ℝ)) :
    Nonempty (RoundingSetup I w Cbound η κ T) := by
  classical
  let n : ℝ := Fintype.card G
  have hn : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α:=G)
  have hnc : (Fintype.card C:ℝ)≤n := by dsimp [n]; exact_mod_cast hc
  let H := heavyLabels I.multiplicity T.high
  let M := middleLabels I.multiplicity T.high T.low
  let u := T.high*n
  let t := T.low*n
  let B := clusterBound T.K η
  have ht0 : 0≤t := mul_nonneg T.low_pos.le hn.le
  have htu : t≤u := mul_le_mul_of_nonneg_right T.low_lt_high.le hn.le
  have hH (a : G) : a∈H ↔ u<(I.multiplicity a:ℝ) := by simp [H, u, n, heavyLabels]
  have hM (a : G) : a∈M ↔ t<(I.multiplicity a:ℝ) ∧ (I.multiplicity a:ℝ)≤u := by
    simp [M, t, u, n, middleLabels]
  obtain ⟨cls,bad,hbad,hcluster,hsep⟩ := cayley_clusters H T.K η T.heavy_card hη
  let wS : Edge G C → ℝ := fun e => (1-η)*w e
  have hwS0 (e : Edge G C) : 0≤wS e := mul_nonneg (sub_nonneg.mpr hη'.le) (hw.nonneg e)
  have hwSoff (e : Edge G C) (he : e∉I.edges) : wS e=0 := by simp [wS,hw.zero_off e he]
  have hwScap (v : RoundingVertex G C) : load wS v≤1-η := by
    change load (fun e => (1-η)*w e) v ≤ _
    rw [load_scale]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hη'.le) ((frac_iff_full.mp hw).2.2 v)
  have hwScap' (v : RoundingVertex G C) : load wS v≤1 := (hwScap v).trans (by linarith)
  have hwSb (e : Edge G C) : wS e≤Cbound/n := by
    apply le_trans _ (hbound e)
    dsimp [wS]
    exact mul_le_of_le_one_left (hw.nonneg e) (by linarith)
  let wH := heavyWeight I wS H bad cls
  let wL := lightWeight I wS t cls
  have hH0 (e : Edge G C) : 0≤wH e := keepWeight_nonneg hwS0 _ e
  have hL0 (e : Edge G C) : 0≤wL e := keepWeight_nonneg hwS0 _ e
  have hHle (e : Edge G C) : wH e≤wS e := keepWeight_le hwS0 _ e
  have hLle (e : Edge G C) : wL e≤wS e := keepWeight_le hwS0 _ e
  have hHoff (e : Edge G C) (he : e∉I.edges) : wH e=0 := le_antisymm ((hHle e).trans (hwSoff e he).le) (hH0 e)
  have hLoff (e : Edge G C) (he : e∉I.edges) : wL e=0 := le_antisymm ((hLle e).trans (hwSoff e he).le) (hL0 e)
  have hHcap (v : RoundingVertex G C) : load wH v≤1-η := (load_mono hHle v).trans (hwScap v)
  have hLcap (v : RoundingVertex G C) : load wL v≤1-η := (load_mono hLle v).trans (hwScap v)
  have hHlabel (e : Edge G C) (he : I.label e.1∉H) : wH e=0 := by simp [wH, heavyWeight, keepWeight, he]
  have hHinternal (x : C) (y z : G) (he : cls y≠cls z) : wH (x,y,z)=0 := by
    simp [wH,heavyWeight,keepWeight,he]
  have hLint (x : C) (y z : G) (he : cls y=cls z) : wL (x,y,z)=0 := by
    simp [wL,lightWeight,keepWeight,he]
  have hLlabel (e : Edge G C) (he : I.label e.1∈H) : wL e=0 := by
    have hh := htu.trans_lt ((hH _).mp he)
    simp [wL,lightWeight,keepWeight, not_le_of_gt hh]
  have hLmult (e : Edge G C) (he : t<(I.multiplicity (I.label e.1):ℝ)) : wL e=0 := by
    simp [wL,lightWeight,keepWeight, not_le_of_gt he]
  have hsum (v : RoundingVertex G C) : load wH v+load wL v≤1-η := by
    rw [← load_add]
    apply (load_mono (w:=wS) (fun e => heavy_light_sum_le I hwS0 H bad cls t
      (fun a ha => htu.trans_lt ((hH _).mp ha)) e) v).trans (hwScap v)
  let p := pairMass wH
  have hpinternal (y z : G) (h : 0<p y z) : cls y=cls z := by
    by_contra hne
    have hh : p y z=0 := sum_eq_zero (fun x _ => hHinternal x y z hne)
    linarith
  have hpY (y : G) : η≤survivalY p y := by
    change η≤1-∑ z,p y z
    rw [show (∑ z,p y z)=loadY wH y from pairMass_row wH y]
    have hh := hHcap (.inr (.inl y))
    change loadY wH y≤1-η at hh
    linarith
  have hpZ (z : G) : η≤survivalZ p z := by
    change η≤1-∑ y,p y z
    rw [show (∑ y,p y z)=loadZ wH z from pairMass_col wH z]
    have hh := hHcap (.inr (.inr z))
    change loadZ wH z≤1-η at hh
    linarith
  have hcY (y : G) : loadY wL y≤survivalY p y := by
    change loadY wL y≤1-∑ z,p y z
    rw [show (∑ z,p y z)=loadY wH y from pairMass_row wH y]
    have hh := hsum (.inr (.inl y))
    change loadY wH y+loadY wL y≤1-η at hh
    linarith
  have hcZ (z : G) : loadZ wL z≤survivalZ p z := by
    change loadZ wL z≤1-∑ y,p y z
    rw [show (∑ y,p y z)=loadZ wH z from pairMass_col wH z]
    have hh := hsum (.inr (.inr z))
    change loadZ wH z+loadZ wL z≤1-η at hh
    linarith
  have hb : 0≤Cbound/n := div_nonneg hC hn.le
  have hd : 0≤Cbound*T.low := mul_nonneg hC T.low_pos.le
  have hratio : t*(Cbound/n)=Cbound*T.low := by dsimp [t]; field_simp
  have hLpair (y z : G) : pairMass wL y z≤Cbound*T.low := by
    rw [← hratio]
    exact pairMass_light_bound I (Cbound/n) t hb ht0 hLoff (fun e => (hLle e).trans (hwSb e)) hLmult y z
  have hcutpair (y z : G) : pairMass (keepWeight wS (fun e => (I.multiplicity (I.label e.1):ℝ)≤t)) y z≤Cbound*T.low := by
    rw [← hratio]
    apply pairMass_light_bound I (Cbound/n) t hb ht0
    · intro e he
      simp [keepWeight,hwSoff e he]
    · intro e
      exact (keepWeight_le hwS0 _ e).trans (hwSb e)
    · intro e he
      simp [keepWeight, not_le_of_gt he]
  have hpart := partition_mass_loss I hwS0 hwSoff hwScap' H M bad cls u t (Cbound*T.low)
    htu hd B hH hM (fun y z hy hz hh => hsep y z hy hz (Or.inl hh)) hcluster hcutpair
  have hmed : ∑ a∈M, (I.multiplicity a:ℝ)≤η*n := T.medium_mass
  have hint : n*(B:ℝ)*(Cbound*T.low)≤η*n := by
    have hh : (B:ℝ)*Cbound*T.low≤η := T.light_mass
    nlinarith [mul_le_mul_of_nonneg_left hh hn.le]
  have hmassW : mass w≤n := by
    rw [mass_sum_X]
    calc
      _ ≤ ∑ _x : C, (1:ℝ) := sum_le_sum (fun x _ => (frac_iff_full.mp hw).2.2 (.inl x))
      _ ≤ n := by simpa using hnc
  have hmassS : mass wS=(1-η)*mass w := mass_scale w _
  change mass wS≤mass wH+mass wL+(∑ a∈M,(I.multiplicity a:ℝ))+2*(bad.card:ℝ)+n*(B:ℝ)*(Cbound*T.low) at hpart
  have hmass : mass w-5*η*n≤mass wH+mass wL := by
    nlinarith [mul_le_mul_of_nonneg_left hmassW hη.le, hmed, hbad, hint, hmassS]
  refine ⟨⟨cls,wH,wL,hH0,hHoff,(fun v => (hHcap v).trans (by linarith)),hHlabel,
    hHinternal,hLlabel,?_,hmass⟩⟩
  exact ⟨hη,hb,hd,hL0,hLoff,(fun x => (hLcap (.inl x)).trans (by linarith)),
    (fun e => (hLle e).trans (hwSb e)),hLpair,hLint,hpinternal,hpY,hpZ,hcY,hcZ,hcluster⟩

end DenseCyclicSums
