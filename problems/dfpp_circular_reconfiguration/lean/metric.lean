module

public import problems.dfpp_circular_reconfiguration.lean.half_core
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Equivalence of real-lift and distinct Euclidean chord approximations, and its specialization to semicircle-gap quadrilaterals. -/

@[expose] public section


namespace PiecewiseRamsey

noncomputable def liftPoint (x : ℝ) : UnitAddCircle := x

noncomputable def chordPoint (x : ℝ) : Circle := Circle.exp (2*Real.pi*x)

def LiftNear {ι : Type*} (Shape : (ι → ℝ) → Prop) : Prop :=
  ∀ C : ℝ → Bool, PeriodOne C → ∀ ε > 0,
    ∃ (x p : ι → ℝ) (b : Bool), Shape x ∧ (∀ i, |p i-x i| < ε) ∧ ∀ i, C (p i)=b

def ChordNear {ι : Type*} (Shape : (ι → ℝ) → Prop) : Prop :=
  ∀ C : Circle → Bool, ∀ ε > 0,
    ∃ (x : ι → ℝ) (p : ι → Circle) (b : Bool),
      Shape x ∧ Function.Injective p ∧ (∀ i, dist (p i) (chordPoint (x i))/(2*Real.pi) ≤ ε) ∧
        ∀ i, C (p i)=b

theorem coe_distance (x y : ℝ) :
    dist (liftPoint x) (liftPoint y) = |x-y-(round (x-y):ℤ)| := by
  rw [dist_eq_norm]
  unfold liftPoint
  rw [←AddCircle.coe_sub,UnitAddCircle.norm_eq]

theorem coe_contracts (x y : ℝ) :
    dist (liftPoint x) (liftPoint y) ≤ |x-y| := by
  rw [coe_distance]
  simpa only [Int.cast_zero,sub_zero] using round_le (x-y) 0

theorem addeq (x : ℝ) (m : ℤ) : liftPoint (x+m)=liftPoint x := by
  have E : liftPoint m=0 := by
    apply (AddCircle.coe_eq_zero_iff (1:ℝ)).2
    exact ⟨m,by simp [zsmul_eq_mul]⟩
  rw [show liftPoint (x+m)=liftPoint x+liftPoint m from AddCircle.coe_add (1:ℝ) x m,
    E,add_zero]

theorem choose_lift (p : UnitAddCircle) (x : ℝ) :
    ∃ y : ℝ, liftPoint y=p ∧ |y-x|=dist p (liftPoint x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective p
  change ∃ y : ℝ, liftPoint y=liftPoint z ∧ |y-x|=dist (liftPoint z) (liftPoint x)
  refine ⟨z+((-round (z-x):ℤ):ℝ),addeq _ _,?_⟩
  rw [coe_distance]
  push_cast
  congr 1
  ring

noncomputable def toComplex : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero

theorem toComplex_apply (x : ℝ) : toComplex (liftPoint x)=chordPoint x := by
  unfold toComplex liftPoint chordPoint
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]

theorem lift_points_injective_of_separated {ι : Type*} (x p : ι → ℝ) {a δ : ℝ}
    (δa : 2*δ < a) (close : ∀ i, |p i-x i| < δ)
    (wide : ∀ i j, i ≠ j → a ≤ dist (liftPoint (x i)) (liftPoint (x j))) :
    Function.Injective (fun i => liftPoint (p i)) := by
  intro i j E
  change liftPoint (p i)=liftPoint (p j) at E
  by_contra h
  have Δ := wide i j h
  have D1 := (coe_contracts (p i) (x i)).trans_lt (close i)
  have D2 := (coe_contracts (p j) (x j)).trans_lt (close j)
  rw [←E] at D2
  have step := dist_triangle (liftPoint (x i)) (liftPoint (p i)) (liftPoint (x j))
  rw [dist_comm (liftPoint (x i)) (liftPoint (p i))] at step
  linarith only [δa,Δ,D1,D2,step]

theorem lift_near_iff_chord {ι : Type*} {Shape : (ι → ℝ) → Prop} {a : ℝ} (pa : 0 < a)
    (wide : ∀ x, Shape x → ∀ i j, i ≠ j → a ≤ dist (liftPoint (x i)) (liftPoint (x j))) :
    LiftNear Shape ↔ ChordNear Shape := by
  have co : UniformContinuous toComplex := CompactSpace.uniformContinuous_of_continuous toComplex.continuous
  have inv : UniformContinuous toComplex.symm :=
    CompactSpace.uniformContinuous_of_continuous toComplex.continuous_symm
  have pi2 : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro H C ε pε
    let D (t : ℝ) := C (toComplex (liftPoint t))
    have DP : PeriodOne D := by intro t m; unfold D; rw [addeq]
    obtain ⟨δ,pδ,U⟩ := Metric.uniformContinuous_iff.mp co (ε*(2*Real.pi)) (mul_pos pε pi2)
    let d := min δ (a/3)
    have pd : 0 < d := lt_min pδ (by linarith only [pa])
    have dd : d ≤ δ := min_le_left _ _
    have da : d ≤ a/3 := min_le_right _ _
    obtain ⟨x,p,b,S,close,common⟩ := H D DP d pd
    have ninj := lift_points_injective_of_separated x p (by linarith only [da,pa]) close (wide _ S)
    refine ⟨x,fun i => toComplex (liftPoint (p i)),b,S,(toComplex.injective.comp ninj),?_,common⟩
    intro i
    rw [←toComplex_apply]
    apply (div_le_iff₀ pi2).2
    exact (U ((coe_contracts _ _).trans_lt ((close i).trans_le dd))).le
  · intro H C P ε pε
    have P' : Function.Periodic C (1:ℝ) := by
      intro x
      simpa only [Int.cast_one] using P x 1
    let D (p : Circle) := P'.lift (toComplex.symm p)
    obtain ⟨δ,pδ,U⟩ := Metric.uniformContinuous_iff.mp inv ε pε
    let e := (δ/2)/(2*Real.pi)
    have ep : 0 < e := div_pos (div_pos pδ (by norm_num)) pi2
    obtain ⟨x,p,b,S,_,close,common⟩ := H D e ep
    classical
    choose z Z M using fun i => choose_lift (toComplex.symm (p i)) (x i)
    refine ⟨x,z,b,S,?_,?_⟩
    · intro i
      rw [M i,←toComplex.symm_apply_apply (liftPoint (x i)),toComplex_apply]
      apply U
      have hh := (div_le_iff₀ pi2).mp (close i)
      have eE : e*(2*Real.pi)=δ/2 := div_mul_cancel₀ _ (ne_of_gt pi2)
      rw [eE] at hh
      linarith only [hh,pδ]
    · intro i
      have E := common i
      change P'.lift (toComplex.symm (p i))=b at E
      rw [←Z i] at E
      exact E

end PiecewiseRamsey


namespace PiecewiseRamsey

noncomputable def corners (x u v : ℝ) : Fin 4 → ℝ := ![x,x+u,x+u+v,x+1/2]

def HalfShape (a b c : ℝ) (z : Fin 4 → ℝ) : Prop :=
  ∃ (x u v w : ℝ), Gaps3 a b c u v w ∧ z=corners x u v

theorem half_iff_lifts (a b c : ℝ) : HalfNear a b c ↔ LiftNear (HalfShape a b c) := by
  constructor
  · intro h C P ε pe
    obtain ⟨x,u,v,w,p,q,r,s,G,hp,hq,hr,hs,P1,P2,P3⟩ := h C P ε pe
    refine ⟨corners x u v, ![p,q,r,s], C s, ⟨x,u,v,w,G,rfl⟩, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
      · exact hs
    · intro i
      fin_cases i
      · exact P1.trans (P2.trans P3)
      · exact P2.trans P3
      · exact P3
      · rfl
  · intro h C P ε pe
    obtain ⟨_,p,B,⟨x,u,v,w,G,rfl⟩,cl,m⟩ := h C P ε pe
    exact ⟨x,u,v,w,p 0,p 1,p 2,p 3,G,cl 0,cl 1,cl 2,cl 3,
      (m 0).trans (m 1).symm,(m 1).trans (m 2).symm,(m 2).trans (m 3).symm⟩

private theorem unit_gap_lower (x g a : ℝ) (ga : a ≤ g) (g1 : g ≤ 1-a) :
    a ≤ dist (liftPoint x) (liftPoint (x+g)) := by
  rw [coe_distance,show x-(x+g)= -g by ring]
  let k := round (-g)
  change a ≤ |-g-(k:ℝ)|
  by_cases K : 0 ≤ k
  · have R : 0 ≤ (k:ℝ) := by exact_mod_cast K
    exact (show a≤ -(-g-(k:ℝ)) by linarith only [R,ga]).trans (neg_le_abs _)
  · have KK : k≤ -1 := by omega
    have R : (k:ℝ)≤ -1 := by exact_mod_cast KK
    exact (show a≤ -g-(k:ℝ) by linarith only [R,g1]).trans (le_abs_self _)

private theorem ordered_gaps {a b c u v w : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (sum : a+b+c=1/2) (H : Gaps3 a b c u v w) :
    a ≤ u ∧ a ≤ v ∧ a ≤ w ∧ u+v+w=1/2 := by
  have hc := ab.trans bc
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    exact ⟨by linarith only [ab,hc],by linarith only [ab,hc],
      by linarith only [ab,hc],by linarith only [sum]⟩

private theorem half_sharp_separation {a b c : ℝ}
    (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (sum : a+b+c=1/2) :
    ∀ z, HalfShape a b c z → ∀ i j, i ≠ j → a ≤ dist (liftPoint (z i)) (liftPoint (z j)) := by
  rintro z ⟨x,u,v,w,G,rfl⟩ i j ne
  obtain ⟨U,V,W,total⟩ := ordered_gaps ab bc sum G
  let Z := corners x u v
  have sorted (i j : Fin 4) (h : i < j) : a ≤ Z j-Z i ∧ Z j-Z i ≤ 1-a := by
    fin_cases i <;> fin_cases j
    all_goals first
      | (exact (not_lt_of_ge (by decide)) h |>.elim)
      | (constructor <;> norm_num [Z,corners] <;> linarith only [pa,U,V,W,total])
  rcases lt_or_gt_of_ne ne with D|D
  · obtain ⟨l,r⟩ := sorted i j D
    have hh := unit_gap_lower (Z i) (Z j-Z i) a l r
    rw [show Z i+(Z j-Z i)=Z j by ring] at hh
    exact hh
  · rw [dist_comm]
    obtain ⟨l,r⟩ := sorted j i D
    have hh := unit_gap_lower (Z j) (Z i-Z j) a l r
    rw [show Z j+(Z i-Z j)=Z i by ring] at hh
    exact hh

theorem half_iff_chord (a b c : ℝ) (pa : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (sum : a+b+c=1/2) :
    HalfNear a b c ↔ ChordNear (HalfShape a b c) :=
  (half_iff_lifts a b c).trans (lift_near_iff_chord pa (half_sharp_separation pa ab bc sum))

end PiecewiseRamsey
