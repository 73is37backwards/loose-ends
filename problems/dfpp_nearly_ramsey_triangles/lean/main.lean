module

public import problems.dfpp_nearly_ramsey_triangles.lean.rational
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Damásdi–Frankl–Pach–Pálvölgyi Conjecture 4.1 on nearly Ramsey triangles, including the paper's distinct vertexwise chord formulation. -/

@[expose] public section


/-! The public statement uses real lifts of the circumference-one circle.
    Periodicity makes the colours independent of the lift. The exact
    triangle uses gaps (u,v,w) in one of the six orders. -/
namespace NearlyRamseyCircle
open NearlyRamseyLattice NearlyRamseyUniform

def Periodic (C : ℝ → Bool) : Prop := ∀ x : ℝ, ∀ k : ℤ, C (x+k) = C x

def GapOrder (a b c u v w : ℝ) : Prop :=
  (u=a ∧ v=b ∧ w=c) ∨ (u=a ∧ v=c ∧ w=b) ∨
  (u=b ∧ v=a ∧ w=c) ∨ (u=b ∧ v=c ∧ w=a) ∨
  (u=c ∧ v=a ∧ w=b) ∨ (u=c ∧ v=b ∧ w=a)

def Near (a b c : ℝ) : Prop :=
  ∀ C : ℝ → Bool, Periodic C → ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w p q r : ℝ), GapOrder a b c u v w ∧
      |p-x|<ε ∧ |q-(x+u)|<ε ∧ |r-(x+u+v)|<ε ∧ C p=C q ∧ C q=C r

private theorem residue_order (t : ℤ) {a b c u v w : ℝ}
    (S : GapOrder a b c u v w)
    (A : NearlyRamseyUniform.Small ((t:ℝ)*a)) (B : NearlyRamseyUniform.Small ((t:ℝ)*b)) (C : NearlyRamseyUniform.Small ((t:ℝ)*c)) :
    NearlyRamseyUniform.Small ((t:ℝ)*u) ∧ NearlyRamseyUniform.Small ((t:ℝ)*v) ∧ NearlyRamseyUniform.Small ((t:ℝ)*w) := by
  rcases S with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨A,B,C⟩
  · exact ⟨A,C,B⟩
  · exact ⟨B,A,C⟩
  · exact ⟨B,C,A⟩
  · exact ⟨C,A,B⟩
  · exact ⟨C,B,A⟩

private theorem order_sum {a b c u v w : ℝ} (S : GapOrder a b c u v w)
    (h : a+b+c=1) : u+v+w=1 := by
  rcases S with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linarith only [h]

private theorem periodic_uniform (t : ℤ) : Periodic (colour t) := by
  intro x k
  unfold colour
  congr 1
  rw [mul_add,←Int.cast_mul,Int.fract_add_intCast]

private theorem diff_near {a b p q e : ℝ} (h1 : |p-a|<e) (h2 : |q-b|<e) :
    |(q-p)-(b-a)|<2*e := by
  rw [show (q-p)-(b-a)=(q-b)-(p-a) by ring]
  have h := abs_sub_le (q-b) 0 (p-a)
  simp only [sub_zero,zero_sub,abs_neg] at h
  exact h.trans_lt (by linarith only [h1,h2])

theorem negative {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sum : a+b+c=1) (N : ¬ ListedPair a b) : ¬ Near a b c := by
  obtain ⟨t,A,B,D⟩ := avoiding_multiplier a b ha hab (by linarith only [sum,hbc]) N
  have C : NearlyRamseyUniform.Small ((t:ℝ)*c) := by rwa [show c=1-a-b by linarith only [sum]]
  intro H
  let e := radius t a b c / 2
  have pe : 0 < e := div_pos (avoids_approximate_explicit t a b c A B C).1 (by norm_num)
  obtain ⟨x,u,v,w,p,q,r,order,ep,eq,er,H1,H2⟩ := H (colour t) (periodic_uniform t) e pe
  obtain ⟨U,V,W⟩ := residue_order t order A B C
  have sameRadius : radius t a b c = radius t u v w := by
    rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      simp only [radius,min_assoc,min_left_comm,min_comm]
  have f1 : |q-p-u|<2*e := by
    convert diff_near ep eq using 1
    congr 1
    ring
  have f2 : |r-q-v|<2*e := by
    convert diff_near eq er using 1
    congr 1
    ring
  have f3 : |p+1-r-w|<2*e := by
    have ep' : |(p+1)-(x+1)|<e := by convert ep using 1; congr 1; ring
    convert diff_near er ep' using 1
    congr 1
    linarith only [order_sum order sum]
  have e2 : 2*e=radius t u v w := by
    dsimp [e]
    linarith only [sameRadius]
  rw [e2] at f1 f2 f3
  exact (avoids_approximate_explicit t u v w U V W).2 p q r f1 f2 f3 ⟨H1,H2⟩

end NearlyRamseyCircle


namespace NearlyRamseyCircle
open NearlyRamseyLattice NearlyRamseyUniform NearlyRamseyFinite

/-- Two lifts describe the same circle point when they differ by an integer.
    This proximity relation is independent of the chosen lifts. -/
def CircleClose (x y ε : ℝ) : Prop := ∃ k : ℤ, |x+k-y|<ε

def NearOnCircle (a b c : ℝ) : Prop :=
  ∀ C : ℝ → Bool, Periodic C → ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w p q r : ℝ), GapOrder a b c u v w ∧
      CircleClose p x ε ∧ CircleClose q (x+u) ε ∧ CircleClose r (x+u+v) ε ∧
      C p=C q ∧ C q=C r

theorem near_iff_on_circle (a b c : ℝ) : Near a b c ↔ NearOnCircle a b c := by
  constructor
  · intro H C P ε e
    obtain ⟨x,u,v,w,p,q,r,U,V,W,X,Y,Z⟩ := H C P ε e
    exact ⟨x,u,v,w,p,q,r,U,⟨0,by simpa using V⟩,⟨0,by simpa using W⟩,
      ⟨0,by simpa using X⟩,Y,Z⟩
  · intro H C P ε e
    obtain ⟨x,u,v,w,p,q,r,U,⟨i,V⟩,⟨j,W⟩,⟨k,X⟩,Y,Z⟩ := H C P ε e
    exact ⟨x,u,v,w,p+i,q+j,r+k,U,V,W,X,by rw [P p i, P q j]; exact Y,by rw [P q j, P r k]; exact Z⟩

private def Boundary (C : ℝ → Bool) (x : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ k : Bool, ∃ y : ℝ, |y-x|<e ∧ C y=k

private theorem segment_boundary (C : ℝ → Bool) (p q : ℝ) (P : p ≤ q)
    (N : C p≠C q) : ∃ x : ℝ, Boundary C x := by
  let S : Set ℝ := {x | p ≤ x ∧ x ≤ q ∧ C x=C p}
  have non : S.Nonempty := ⟨p,le_rfl,P,rfl⟩
  have bdd : BddAbove S := ⟨q,fun x H=>H.2.1⟩
  let x := sSup S
  have px : p ≤ x := le_csSup bdd (show p∈S from ⟨le_rfl,P,rfl⟩)
  have xq : x ≤ q := csSup_le non (fun y H=>H.2.1)
  refine ⟨x,?_⟩
  intro e ep k
  by_cases h : k=C p
  · obtain ⟨y,Y,Y0⟩ := exists_lt_of_lt_csSup non (show x-e < x by linarith)
    have Y1 : y ≤ x := le_csSup bdd Y
    exact ⟨y,abs_lt.mpr ⟨by linarith,by linarith⟩,Y.2.2.trans h.symm⟩
  · by_cases eq : x=q
    · refine ⟨q,by simp [eq,ep],?_⟩
      cases k <;> cases pq:C p <;> cases qq:C q <;> simp_all
    · let y := x+min e (q-x)/2
      have ey : 0 < min e (q-x) := lt_min ep (sub_pos.mpr (lt_of_le_of_ne xq eq))
      have yx : x < y := by dsimp [y]; linarith
      have Yq : y ≤ q := by dsimp [y]; linarith [min_le_right e (q-x)]
      have Yn : C y≠C p := by
        intro A
        exact (not_le_of_gt yx) (le_csSup bdd (show y∈S from ⟨px.trans yx.le,Yq,A⟩))
      refine ⟨y,abs_lt.mpr ⟨by linarith only [yx,ep],?_⟩,?_⟩
      · dsimp [y]; linarith [min_le_left e (q-x)]
      · cases k <;> cases pq:C p <;> cases yq:C y <;> simp_all

private theorem boundary_or_constant (C : ℝ → Bool) :
    (∃ k : Bool, ∀ x : ℝ, C x=k) ∨ ∃ x : ℝ, Boundary C x := by
  classical
  by_cases Q : ∀ x : ℝ, C x=C 0
  · exact Or.inl ⟨C 0,Q⟩
  · push Not at Q
    obtain ⟨q,hq⟩ := Q
    right
    rcases le_total 0 q with le|ge
    · exact segment_boundary C 0 q le hq.symm
    · exact segment_boundary C q 0 ge hq

private theorem cast_gapNat {n a b c u v w : ℕ} (H : GapNat a b c u v w) :
    GapOrder ((a:ℝ)/n) ((b:ℝ)/n) ((c:ℝ)/n) ((u:ℝ)/n) ((v:ℝ)/n) ((w:ℝ)/n) := by
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))))

theorem positive_regular (n a b c : ℕ) (D : Cert n a b c) :
    Near ((a:ℝ)/n) ((b:ℝ)/n) ((c:ℝ)/n) := by
  intro C P ε ep
  rcases boundary_or_constant C with ⟨k,K⟩|⟨p,H⟩
  · refine ⟨0, (a:ℝ)/n,(b:ℝ)/n,(c:ℝ)/n,0,(a:ℝ)/n,(a:ℝ)/n+(b:ℝ)/n,
      Or.inl ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩
    all_goals simp [K,ep]
  · let pt := fun i : ℕ => p+i/(n:ℝ)
    obtain ⟨⟨x,y,z⟩,k,⟨xy,yz,zn,G⟩,u,v,w⟩ := D (fun i => C (pt i))
    have get (i : ℕ) (U : i=0 ∨ C (pt i)=k) : ∃ X : ℝ, |X-pt i|<ε ∧ C X=k := by
      rcases U with rfl|a
      · have E0 : pt 0=p := by simp [pt]
        rw [E0]
        exact H ε ep k
      · exact ⟨pt i,by simp [ep],a⟩
    obtain ⟨X,PX,CX⟩ := get x u
    obtain ⟨Y,PY,CY⟩ := get y v
    obtain ⟨Z,PZ,CZ⟩ := get z w
    have e1 : pt y=pt x+((y-x:ℕ):ℝ)/n := by
      unfold pt
      rw [Nat.cast_sub xy.le,sub_div]
      ring
    have e2 : pt z=pt y+((z-y:ℕ):ℝ)/n := by
      unfold pt
      rw [Nat.cast_sub yz.le,sub_div]
      ring
    rw [e1] at e2
    exact ⟨pt x,((y-x:ℕ):ℝ)/n,((z-y:ℕ):ℝ)/n,((n+x-z:ℕ):ℝ)/n,
      X,Y,Z,cast_gapNat G,PX,by rwa [←e1],by rwa [←e2],CX.trans CY.symm,CY.trans CZ.symm⟩

theorem positive_half (a b c : ℝ) (H : c=1/2) (S : a+b+c=1) : Near a b c := by
  intro C P ε ep
  rcases boundary_or_constant C with ⟨k,K⟩|⟨p,K⟩
  · refine ⟨0,a,b,c,0,a,a+b,Or.inl ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_,?_⟩ <;> simp [ep,K]
  · let q := p+a
    let r := p+c
    let s := p+a+c
    have make (u v w y z : ℝ) (ord : GapOrder a b c u v w)
        (hy : y=p+u) (hz : z=p+u+v) (E : C y=C z) :
        ∃ (x u v w p' q' r' : ℝ), GapOrder a b c u v w ∧
          |p'-x|<ε ∧ |q'-(x+u)|<ε ∧ |r'-(x+u+v)|<ε ∧ C p'=C q' ∧ C q'=C r' := by
      obtain ⟨P0,HP,CP⟩ := K ε ep (C y)
      exact ⟨p,u,v,w,P0,y,z,ord,HP,by simp [hy,ep],by simp [hz,ep],CP,E⟩
    by_cases Q : C q=C r
    · exact make a b c q r (Or.inl ⟨rfl,rfl,rfl⟩) rfl (by dsimp [r]; linarith only [H,S]) Q
    · by_cases R : C q=C s
      · exact make a c b q s (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) rfl rfl R
      · have F : C r=C s := by cases he:C q <;> cases hr:C r <;> cases hs:C s <;> simp_all
        exact make c a b r s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))))) rfl
          (by dsimp [s]; ring) F

/-- Exact answer to Damásdi–Frankl–Pach–Pálvölgyi, Conjecture 4.1.
    The input gaps are the three positive sorted arc lengths summing to
    one; the largest is `c` in this increasing-order convention. -/
theorem classification (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sum : a+b+c=1) : NearOnCircle a b c ↔ ListedPair a b := by
  rw [←near_iff_on_circle]
  constructor
  · intro H
    by_contra N
    exact negative ha hab hbc sum N H
  · rintro (hc|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩|⟨A,B⟩)
    · exact positive_half a b c (by linarith only [sum,hc]) sum
    · have C : c=(4:ℝ)/7 := by linarith only [sum,A,B]
      simpa [A,B,C] using positive_regular 7 1 2 4 cert124
    · have C : c=(5:ℝ)/8 := by linarith only [sum,A,B]
      simpa [A,B,C] using positive_regular 8 1 2 5 cert125
    · have C : c=(9:ℝ)/12 := by linarith only [sum,A,B]
      simpa [A,B,C] using positive_regular 12 1 2 9 cert129
    · have C : c=(7:ℝ)/12 := by linarith only [sum,A,B]
      simpa [A,B,C] using positive_regular 12 2 3 7 cert237

end NearlyRamseyCircle


namespace NearlyRamseyCircle

noncomputable def liftPoint (x : ℝ) : UnitAddCircle := x

theorem dist_lifts (x y : ℝ) :
    dist (liftPoint x) (liftPoint y) = |x-y-(round (x-y):ℤ)| := by
  rw [dist_eq_norm]
  unfold liftPoint
  rw [←AddCircle.coe_sub,UnitAddCircle.norm_eq]

theorem circleClose_iff_dist (x y ε : ℝ) :
    CircleClose x y ε ↔ dist (liftPoint x) (liftPoint y) < ε := by
  rw [dist_lifts]
  constructor
  · rintro ⟨k,K⟩
    have H := round_le (x-y) (-k)
    have E : x-y-((-k:ℤ):ℝ)=x+k-y := by push_cast; ring
    rw [E] at H
    exact H.trans_lt K
  · intro H
    refine ⟨-round (x-y),?_⟩
    push_cast
    convert H using 1
    congr 1
    ring

private theorem coe_int_zero (k : ℤ) : liftPoint k = 0 := by
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).2
  exact ⟨k,by simp [zsmul_eq_mul]⟩

private theorem cast_periodic (x : ℝ) (k : ℤ) : liftPoint (x+k) = liftPoint x := by
  rw [show liftPoint (x+k)=liftPoint x+liftPoint k from AddCircle.coe_add (1:ℝ) x k,
    coe_int_zero, add_zero]

def NearModel {X : Type*} [PseudoMetricSpace X] (points : ℝ → X) (a b c : ℝ) : Prop :=
  ∀ C : X → Bool, ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w : ℝ) (p q r : X), GapOrder a b c u v w ∧
      dist p (points x) < ε ∧ dist q (points (x+u)) < ε ∧ dist r (points (x+u+v)) < ε ∧
      C p=C q ∧ C q=C r

def NearModelWeak {X : Type*} [PseudoMetricSpace X] (points : ℝ → X) (a b c : ℝ) : Prop :=
  ∀ C : X → Bool, ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w : ℝ) (p q r : X), GapOrder a b c u v w ∧
      dist p (points x) ≤ ε ∧ dist q (points (x+u)) ≤ ε ∧ dist r (points (x+u+v)) ≤ ε ∧
      C p=C q ∧ C q=C r

theorem near_iff_unit_model (a b c : ℝ) : NearOnCircle a b c ↔ NearModel liftPoint a b c := by
  constructor
  · intro H C ε E
    let C' (x : ℝ) := C (liftPoint x)
    have P : Periodic C' := by intro x k; unfold C'; rw [cast_periodic]
    obtain ⟨x,u,v,w,p,q,r,U,V,W,X,Y,Z⟩ := H C' P ε E
    exact ⟨x,u,v,w,liftPoint p,liftPoint q,liftPoint r,U,(circleClose_iff_dist ..).1 V,
      (circleClose_iff_dist ..).1 W,(circleClose_iff_dist ..).1 X,Y,Z⟩
  · intro H C P ε E
    have P' : Function.Periodic C (1:ℝ) := by
      intro x
      simpa only [Int.cast_one] using P x 1
    obtain ⟨x,u,v,w,p,q,r,U,V,W,X,Y,Z⟩ := H P'.lift ε E
    obtain ⟨p',rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨q',rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r',rfl⟩ := QuotientAddGroup.mk_surjective r
    exact ⟨x,u,v,w,p',q',r',U,(circleClose_iff_dist ..).2 V,(circleClose_iff_dist ..).2 W,
      (circleClose_iff_dist ..).2 X,Y,Z⟩

theorem near_transport
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X → Y) (he : UniformContinuous e) (points : ℝ → X) (a b c : ℝ)
    (H : NearModel points a b c) : NearModel (e ∘ points) a b c := by
  intro C ε E
  obtain ⟨δ,P,U⟩ := Metric.uniformContinuous_iff.1 he ε E
  obtain ⟨x,u,v,w,p,q,r,G,A,B,D,L,R⟩ := H (C ∘ e) δ P
  exact ⟨x,u,v,w,e p,e q,e r,G,U A,U B,U D,L,R⟩

theorem near_transport_iff
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ Y) (he : UniformContinuous e) (hf : UniformContinuous e.symm)
    (points : ℝ → X) (a b c : ℝ) : NearModel points a b c ↔ NearModel (e ∘ points) a b c := by
  constructor
  · exact near_transport e he points a b c
  · intro H
    simpa [Function.comp_def] using near_transport e.symm hf (e ∘ points) a b c H

theorem weak_equiv
    {X : Type*} [PseudoMetricSpace X] (points : ℝ → X) (a b c : ℝ) :
    NearModel points a b c ↔ NearModelWeak points a b c := by
  constructor
  · intro H C ε E
    obtain ⟨x,u,v,w,p,q,r,G,P,Q,R,Eq1,Eq2⟩ := H C ε E
    exact ⟨x,u,v,w,p,q,r,G,P.le,Q.le,R.le,Eq1,Eq2⟩
  · intro H C ε E
    have P : 0 < ε/2 := by linarith only [E]
    have K : ε/2 < ε := by linarith only [E]
    obtain ⟨x,u,v,w,p,q,r,G,X,Y,Z,Eq1,Eq2⟩ := H C (ε/2) P
    exact ⟨x,u,v,w,p,q,r,G,X.trans_lt K,Y.trans_lt K,Z.trans_lt K,Eq1,Eq2⟩

end NearlyRamseyCircle


namespace NearlyRamseyCircle

noncomputable def chordPoint (x : ℝ) : Circle := Circle.exp (2*Real.pi*x)

private theorem parametric (x : ℝ) :
    AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero (liftPoint x) = chordPoint x := by
  rw [AddCircle.homeomorphCircle_apply]
  unfold liftPoint chordPoint
  rw [AddCircle.toCircle_apply_mk,div_one]

theorem near_iff_chord (a b c : ℝ) : NearOnCircle a b c ↔ NearModelWeak chordPoint a b c := by
  rw [near_iff_unit_model, ←weak_equiv]
  let e := AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
  have E : UniformContinuous e.toEquiv := CompactSpace.uniformContinuous_of_continuous e.continuous
  have Ei : UniformContinuous e.toEquiv.symm := CompactSpace.uniformContinuous_of_continuous e.continuous_symm
  have pts : e.toEquiv ∘ liftPoint = chordPoint := funext parametric
  rw [←pts]
  exact near_transport_iff e.toEquiv E Ei liftPoint a b c

/-- Use the unit-radius realization of the circle, normalizing its chord distances
    to the unit-perimeter convention by division by `2 * π`. -/
def NearUnitPerimeter (a b c : ℝ) : Prop :=
  ∀ C : Circle → Bool, ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w : ℝ) (p q r : Circle), GapOrder a b c u v w ∧
      dist p (chordPoint x)/(2*Real.pi) ≤ ε ∧
      dist q (chordPoint (x+u))/(2*Real.pi) ≤ ε ∧
      dist r (chordPoint (x+u+v))/(2*Real.pi) ≤ ε ∧ C p=C q ∧ C q=C r

theorem near_iff_unit_perimeter (a b c : ℝ) : NearOnCircle a b c ↔ NearUnitPerimeter a b c := by
  rw [near_iff_chord]
  have P : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  constructor
  · intro H C ε E
    obtain ⟨x,u,v,w,p,q,r,U,X,Y,Z,H1,H2⟩ := H C (ε*(2*Real.pi)) (mul_pos E P)
    exact ⟨x,u,v,w,p,q,r,U,(div_le_iff₀ P).2 X,(div_le_iff₀ P).2 Y,(div_le_iff₀ P).2 Z,H1,H2⟩
  · intro H C ε E
    obtain ⟨x,u,v,w,p,q,r,U,X,Y,Z,H1,H2⟩ := H C (ε/(2*Real.pi)) (div_pos E P)
    rw [div_le_div_iff_of_pos_right P] at X Y Z
    exact ⟨x,u,v,w,p,q,r,U,X,Y,Z,H1,H2⟩

end NearlyRamseyCircle


namespace NearlyRamseyCircle

private theorem unit_gap_lower (x g a : ℝ) (ga : a ≤ g) (g1 : g ≤ 1-a) :
    a ≤ dist (liftPoint x) (liftPoint (x+g)) := by
  rw [dist_lifts,show x-(x+g)= -g by ring]
  let k := round (-g)
  change a ≤ |-g-(k:ℝ)|
  by_cases K : 0 ≤ k
  · have R : 0 ≤ (k:ℝ) := by exact_mod_cast K
    exact (show a≤ -(-g-(k:ℝ)) by linarith only [R,ga]).trans (neg_le_abs _)
  · have KK : k≤ -1 := by omega
    have R : (k:ℝ)≤ -1 := by exact_mod_cast KK
    exact (show a≤ -g-(k:ℝ) by linarith only [R,g1]).trans (le_abs_self _)

private theorem ordered_gaps {a b c u v w : ℝ} (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sum : a+b+c=1) (H : GapOrder a b c u v w) :
    a ≤ u ∧ a ≤ v ∧ a ≤ w ∧ u+v+w=1 := by
  have hc := hab.trans hbc
  rcases H with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    exact ⟨by linarith only [hab,hc],by linarith only [hab,hc],
      by linarith only [hab,hc],by linarith only [sum]⟩

private theorem exact_triangle_distances {a b c x u v w : ℝ}
    (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (sum : a+b+c=1) (H : GapOrder a b c u v w) :
    a ≤ dist (liftPoint x) (liftPoint (x+u)) ∧
    a ≤ dist (liftPoint (x+u)) (liftPoint (x+u+v)) ∧
    a ≤ dist (liftPoint x) (liftPoint (x+u+v)) := by
  obtain ⟨hu,hv,hw,E⟩ := ordered_gaps pa hab hbc sum H
  refine ⟨unit_gap_lower x u a hu (by linarith only [E,hv,hw,pa]),
    unit_gap_lower (x+u) v a hv (by linarith only [E,hu,hw,pa]),?_⟩
  rw [add_assoc x u v]
  exact unit_gap_lower x (u+v) a (by linarith only [hu,hv,pa]) (by linarith only [E,hw])

private theorem separate_two {a δ : ℝ} (small : 2*δ < a) {p q P Q : UnitAddCircle}
    (hp : dist p P < δ) (hq : dist q Q < δ) (exact_sep : a ≤ dist P Q) : p≠q := by
  rintro rfl
  have T := dist_triangle P p Q
  rw [dist_comm P p] at T
  linarith only [small,hp,hq,exact_sep,T]

/-- The vertexwise chord formulation with three distinct approximating vertices. -/
def NearUnitPerimeterDistinct (a b c : ℝ) : Prop :=
  ∀ C : Circle → Bool, ∀ ε : ℝ, 0 < ε →
    ∃ (x u v w : ℝ) (p q r : Circle), GapOrder a b c u v w ∧
      dist p (chordPoint x)/(2*Real.pi) ≤ ε ∧
      dist q (chordPoint (x+u))/(2*Real.pi) ≤ ε ∧
      dist r (chordPoint (x+u+v))/(2*Real.pi) ≤ ε ∧
      C p=C q ∧ C q=C r ∧ p≠q ∧ q≠r ∧ p≠r

theorem near_iff_unit_perimeter_distinct (a b c : ℝ) (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sum : a+b+c=1) :
    NearOnCircle a b c ↔ NearUnitPerimeterDistinct a b c := by
  constructor
  · intro H C ε E
    let e := AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
    have eu : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
    have hpt (x : ℝ) : e (liftPoint x) = chordPoint x := by
      unfold e liftPoint chordPoint
      rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one]
    have P : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
    obtain ⟨δ,pδ,U⟩ := Metric.uniformContinuous_iff.mp eu (ε*(2*Real.pi)) (mul_pos E P)
    let d := min δ (a/3)
    have pd : 0 < d := lt_min pδ (by linarith only [pa])
    have dd : d ≤ δ := min_le_left _ _
    have da : d ≤ a/3 := min_le_right _ _
    have ds : 2*d < a := by linarith only [da,pa]
    obtain ⟨x,u,v,w,p,q,r,G,X,Y,Z,H1,H2⟩ := (near_iff_unit_model a b c).1 H (C ∘ e) d pd
    obtain ⟨D1,D2,D3⟩ := exact_triangle_distances pa hab hbc sum G
    have R1 := separate_two ds X Y D1
    have R2 := separate_two ds Y Z D2
    have R3 := separate_two ds X Z D3
    have B1 := (U (X.trans_le dd)).le
    have B2 := (U (Y.trans_le dd)).le
    have B3 := (U (Z.trans_le dd)).le
    rw [hpt] at B1 B2 B3
    exact ⟨x,u,v,w,e p,e q,e r,G,(div_le_iff₀ P).2 B1,(div_le_iff₀ P).2 B2,
      (div_le_iff₀ P).2 B3,H1,H2,fun e1 => R1 (e.injective e1),
      fun e2 => R2 (e.injective e2),fun e3 => R3 (e.injective e3)⟩
  · intro H
    apply (near_iff_unit_perimeter a b c).2
    intro C ε E
    obtain ⟨x,u,v,w,p,q,r,U,V,W,X,Y,Z,_⟩ := H C ε E
    exact ⟨x,u,v,w,p,q,r,U,V,W,X,Y,Z⟩

end NearlyRamseyCircle

namespace NearlyRamseyCircle
open NearlyRamseyLattice

/-- Literal vertexwise chord-distance classification of Conjecture 4.1 of
Damásdi–Frankl–Pach–Pálvölgyi (arXiv:2504.10687v2), with the gaps listed in
ascending rather than descending order. Approximate vertices are distinct. -/
theorem classification_chord (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (sum : a+b+c=1) : NearUnitPerimeterDistinct a b c ↔ ListedPair a b :=
  (near_iff_unit_perimeter_distinct a b c ha hab hbc sum).symm.trans (classification a b c ha hab hbc sum)

end NearlyRamseyCircle

namespace NearlyRamseyCircle
open NearlyRamseyLattice

theorem listed_as_stated {d₁ d₂ d₃ : ℝ} (sum : d₁+d₂+d₃=1) :
    ListedPair d₃ d₂ ↔ d₁=1/2 ∨
      (d₁=4/7 ∧ d₂=2/7 ∧ d₃=1/7) ∨ (d₁=5/8 ∧ d₂=1/4 ∧ d₃=1/8) ∨
      (d₁=3/4 ∧ d₂=1/6 ∧ d₃=1/12) ∨ (d₁=7/12 ∧ d₂=1/4 ∧ d₃=1/6) := by
  constructor
  · rintro (h|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
    · exact Or.inl (by linarith only [sum,h])
    · exact Or.inr (Or.inl ⟨by linarith only [sum,a,b],b,a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [sum,a,b],by linarith only [b],a⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [sum,a,b],by linarith only [b],a⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith only [sum,a,b],by linarith only [b],by linarith only [a]⟩)))
  · rintro (h|⟨c,b,a⟩|⟨c,b,a⟩|⟨c,b,a⟩|⟨c,b,a⟩)
    · exact Or.inl (by linarith only [sum,h])
    · exact Or.inr (Or.inl ⟨a,b⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,by linarith only [b]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,by linarith only [b]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith only [a],by linarith only [b]⟩)))

end NearlyRamseyCircle
namespace NearlyRamseyCircle
open NearlyRamseyLattice

/-- The order and rational triples of Conjecture 4.1 exactly as printed. -/
theorem conjecture41 (d₁ d₂ d₃ : ℝ) (pos : 0 < d₃) (h12 : d₂ ≤ d₁) (h23 : d₃ ≤ d₂)
    (sum : d₁+d₂+d₃=1) :
    NearUnitPerimeterDistinct d₃ d₂ d₁ ↔ d₁=1/2 ∨
      (d₁=4/7 ∧ d₂=2/7 ∧ d₃=1/7) ∨ (d₁=5/8 ∧ d₂=1/4 ∧ d₃=1/8) ∨
      (d₁=3/4 ∧ d₂=1/6 ∧ d₃=1/12) ∨ (d₁=7/12 ∧ d₂=1/4 ∧ d₃=1/6) :=
  (classification_chord d₃ d₂ d₁ pos h23 h12 (by linarith only [sum])).trans (listed_as_stated sum)

end NearlyRamseyCircle
