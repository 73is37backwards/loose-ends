module

public import problems.eberhart_quadrisection_nonagon.lean.CornerCuts
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Data.Set.Card

@[expose] public section


noncomputable section
set_option maxHeartbeats 1500000
open Set
namespace Eberhart

/-- The nine rational vertices in counterclockwise order. -/
def vertex (i:Fin 9):P := ![(12,3),(10,10),(3,12),(-6,12),(-12,6),(-12,-6),(-6,-12),(6,-12),(12,-6)] i

def vertices : Finset P := Finset.univ.image vertex

lemma vertex_mem_vertices (i:Fin 9):vertex i∈vertices:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

lemma vertex_injective : Function.Injective vertex :=by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [vertex] at h <;> rfl

theorem vertices_card : vertices.card=9 :=by
  rw [vertices,Finset.card_image_of_injective _ vertex_injective,Finset.card_univ,Fintype.card_fin]

lemma vertex_mem_nonagon (i:Fin 9):vertex i∈nonagon:=by
  fin_cases i <;> norm_num [vertex,nonagon,common,square,Set.mem_Icc]

lemma vertices_subset_nonagon : (vertices:Set P)⊆nonagon:=by
  intro p hp
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (show p∈vertices from hp)
  exact vertex_mem_nonagon i

lemma halfPlane_convex (u v c:ℝ):Convex ℝ {p:P | u*p.1+v*p.2≤c}:=by
  intro x hx y hy a b ha hb hab
  change u*x.1+v*x.2≤c at hx
  change u*y.1+v*y.2≤c at hy
  change u*(a*x.1+b*y.1)+v*(a*x.2+b*y.2)≤c
  calc
    _ = a*(u*x.1+v*x.2)+b*(u*y.1+v*y.2):=by ring
    _ ≤ a*c+b*c:=add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _=c:=by rw [←add_mul,hab,one_mul]

lemma nonagon_convex : Convex ℝ nonagon :=by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨⟨hp0,hp1,hp2,hp3⟩,hp4,hp5⟩
  rcases hq with ⟨⟨hq0,hq1,hq2,hq3⟩,hq4,hq5⟩
  have hs : Convex ℝ square := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨⟨hs hp0 hq0 ha hb hab,?_,?_,?_⟩,?_,?_⟩
  · have H:=halfPlane_convex 1 (-1) 18 (x:=p) (y:=q)
      (by simpa only [mem_ofPred_eq,one_mul,neg_one_mul,←sub_eq_add_neg] using hp1)
      (by simpa only [mem_ofPred_eq,one_mul,neg_one_mul,←sub_eq_add_neg] using hq1) ha hb hab
    simpa only [mem_ofPred_eq,one_mul,neg_one_mul,←sub_eq_add_neg] using H
  · have H:=halfPlane_convex (-1) 1 18 (x:=p) (y:=q)
      (by simpa only [mem_ofPred_eq,one_mul,neg_one_mul,add_comm (-p.1),←sub_eq_add_neg] using hp2)
      (by simpa only [mem_ofPred_eq,one_mul,neg_one_mul,add_comm (-q.1),←sub_eq_add_neg] using hq2) ha hb hab
    simpa only [mem_ofPred_eq,one_mul,neg_one_mul,add_comm (-(a • p + b • q).1),←sub_eq_add_neg] using H
  · have H:=halfPlane_convex (-1) (-1) 18 (x:=p) (y:=q)
      (by simpa only [mem_ofPred_eq,neg_one_mul,←sub_eq_add_neg] using hp3)
      (by simpa only [mem_ofPred_eq,neg_one_mul,←sub_eq_add_neg] using hq3) ha hb hab
    simpa only [mem_ofPred_eq,neg_one_mul,←sub_eq_add_neg] using H
  · exact halfPlane_convex 7 2 90 (x:=p) (y:=q) hp4 hq4 ha hb hab
  · exact halfPlane_convex 2 7 90 (x:=p) (y:=q) hp5 hq5 ha hb hab

lemma vertex_mem_hull (i:Fin 9):vertex i∈convexHull ℝ (vertices:Set P):=
  subset_convexHull ℝ _ (vertex_mem_vertices i)

lemma hull_blend (i j:Fin 9) {t:ℝ} (ht:0≤t) (ht1:t≤1):
    ((1-t)*(vertex i).1+t*(vertex j).1,(1-t)*(vertex i).2+t*(vertex j).2)∈convexHull ℝ (vertices:Set P) :=
  convex_convexHull ℝ _ (vertex_mem_hull i) (vertex_mem_hull j) (sub_nonneg.mpr ht1) ht (by ring)

/-- Lower and upper vertical boundary functions of the nine-sided region. -/
def lower (x:ℝ):ℝ:=if x≤ -6 then -x-18 else if x≤6 then -12 else x-18

def upper (x:ℝ):ℝ:=if x≤ -6 then x+18 else if x≤3 then 12 else if x≤10 then (90-2*x)/7 else (90-7*x)/2

lemma lower_mem_hull {x:ℝ} (hx₁:-12≤x) (hx₂:x≤12):
    (x,lower x)∈convexHull ℝ (vertices:Set P) :=by
  by_cases h:x≤ -6
  · rw [lower,ite_eq_left h]
    have H:=hull_blend 5 6 (t:=(x+12)/6) (by linarith) (by linarith)
    convert H using 1
    apply Prod.ext <;> norm_num [vertex] <;> ring
  · by_cases h':x≤6
    · rw [lower,ite_eq_right h,ite_eq_left h']
      have H:=hull_blend 6 7 (t:=(x+6)/12) (by linarith) (by linarith)
      convert H using 1
      apply Prod.ext <;> norm_num [vertex] <;> ring
    · rw [lower,ite_eq_right h,ite_eq_right h']
      have H:=hull_blend 7 8 (t:=(x-6)/6) (by linarith) (by linarith)
      convert H using 1
      apply Prod.ext <;> norm_num [vertex] <;> ring

lemma upper_mem_hull {x:ℝ} (hx₁:-12≤x) (hx₂:x≤12):
    (x,upper x)∈convexHull ℝ (vertices:Set P) :=by
  by_cases h:x≤ -6
  · rw [upper,ite_eq_left h]
    have H:=hull_blend 4 3 (t:=(x+12)/6) (by linarith) (by linarith)
    convert H using 1
    apply Prod.ext <;> norm_num [vertex] <;> ring
  · by_cases h':x≤3
    · rw [upper,ite_eq_right h,ite_eq_left h']
      have H:=hull_blend 3 2 (t:=(x+6)/9) (by linarith) (by linarith)
      convert H using 1
      apply Prod.ext <;> norm_num [vertex] <;> ring
    · by_cases h'':x≤10
      · rw [upper,ite_eq_right h,ite_eq_right h',ite_eq_left h'']
        have H:=hull_blend 2 1 (t:=(x-3)/7) (by linarith) (by linarith)
        convert H using 1
        apply Prod.ext <;> norm_num [vertex] <;> ring
      · rw [upper,ite_eq_right h,ite_eq_right h',ite_eq_right h'']
        have H:=hull_blend 1 0 (t:=(x-10)/2) (by linarith) (by linarith)
        convert H using 1
        apply Prod.ext <;> norm_num [vertex] <;> ring

lemma mem_between_vertical {x α β y:ℝ} (hα:α≤y) (hβ:y≤β)
    (ha:(x,α)∈convexHull ℝ (vertices:Set P)) (hb:(x,β)∈convexHull ℝ (vertices:Set P)):
    (x,y)∈convexHull ℝ (vertices:Set P) :=by
  by_cases h:α=β
  · have hy:y=α:=by linarith
    rwa [hy]
  · have hpos:0<β-α:=by exact sub_pos.mpr (lt_of_le_of_ne (hα.trans hβ) h)
    let t:ℝ:=(y-α)/(β-α)
    have ht:0≤t:=div_nonneg (sub_nonneg.mpr hα) hpos.le
    have ht1:t≤1:=(div_le_one hpos).mpr (by linarith)
    have H:=convex_convexHull ℝ _ ha hb (sub_nonneg.mpr ht1) ht (by ring)
    have he:(1-t) • ((x,α):P)+t • ((x,β):P)=(x,y):=by
      apply Prod.ext
      · change (1-t)*x+t*x=x
        ring
      · change (1-t)*α+t*β=y
        dsimp [t]
        field_simp [hpos.ne']
        ring
    rwa [he] at H

/-- Exact equality between the half-plane region and the convex hull of
these nine explicit rational vertices. -/
theorem nonagon_eq_hull : nonagon=convexHull ℝ (vertices:Set P) :=by
  apply Set.Subset.antisymm _ (convexHull_min vertices_subset_nonagon nonagon_convex)
  intro p hp
  rcases p with ⟨x,y⟩
  rcases hp with ⟨⟨⟨hx,hy⟩,h1,h2,h3⟩,h4,h5⟩
  change -12≤x ∧ x≤12 at hx
  change -12≤y ∧ y≤12 at hy
  have hl:lower x≤y:=by
    unfold lower
    split_ifs <;> linarith
  have hu:y≤upper x:=by
    unfold upper
    split_ifs <;> linarith
  exact mem_between_vertical hl hu (lower_mem_hull hx.1 hx.2) (upper_mem_hull hx.1 hx.2)

/-- Outward normals formed by summing the incident two facet normals. -/
def vertexNormal (i:Fin 9):P:= ![(8,2),(9,9),(2,8),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2),(2,-1)] i

def dot (u p:P):ℝ:=u.1*p.1+u.2*p.2

lemma vertex_max (i:Fin 9) (p:P) (hp:p∈nonagon):dot (vertexNormal i) p≤dot (vertexNormal i) (vertex i) :=by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨⟨⟨hx,hy⟩,h1,h2,h3⟩,h4,h5⟩
  change -12≤x ∧ x≤12 at hx
  change -12≤y ∧ y≤12 at hy
  rcases hx with ⟨hx1,hx2⟩
  rcases hy with ⟨hy1,hy2⟩
  fin_cases i <;> norm_num [dot,vertexNormal,vertex] <;> linarith

lemma vertex_unique_max (i:Fin 9) (p:P) (hp:p∈nonagon)
    (h:dot (vertexNormal i) (vertex i)≤dot (vertexNormal i) p):p=vertex i :=by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨⟨⟨hx,hy⟩,h1,h2,h3⟩,h4,h5⟩
  change -12≤x ∧ x≤12 at hx
  change -12≤y ∧ y≤12 at hy
  rcases hx with ⟨hx1,hx2⟩
  rcases hy with ⟨hy1,hy2⟩
  fin_cases i <;> norm_num [dot,vertexNormal,vertex] at h ⊢ <;>
    constructor <;> linarith

/-- All nine vertices are exposed, hence extreme, with the displayed
linear maximizing functionals. -/
theorem vertex_exposed (i:Fin 9):vertex i∈nonagon.exposedPoints ℝ :=by
  rw [exposed_point_def]
  let L : P→L[ℝ]ℝ := (vertexNormal i).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (vertexNormal i).2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL (p:P):L p=dot (vertexNormal i) p:=by
    simp [L,dot,smul_eq_mul]
  refine ⟨vertex_mem_nonagon i,L,fun p hp=>⟨?_,?_⟩⟩
  · simpa only [hL] using vertex_max i p hp
  · intro hp'
    exact vertex_unique_max i p hp (by simpa only [hL] using hp')

theorem extreme_points_nonagon : nonagon.extremePoints ℝ=(vertices:Set P) :=by
  apply Set.Subset.antisymm
  · rw [nonagon_eq_hull]
    exact extremePoints_convexHull_subset
  · intro p hp
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (show p∈vertices from hp)
    exact exposedPoints_subset_extremePoints (vertex_exposed i)

lemma ball_subset_nonagon : Metric.ball (0:P) 1⊆nonagon :=by
  intro p hp
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def] at hp
  have h1:|p.1|<1:=(le_max_left _ _).trans_lt hp
  have h2:|p.2|<1:=(le_max_right _ _).trans_lt hp
  have hx:=abs_lt.mp h1
  have hy:=abs_lt.mp h2
  exact ⟨⟨⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩,
    by linarith [hx.2,hy.1],by linarith [hy.2,hx.1],by linarith [hx.1,hy.1]⟩,
    by linarith [hx.2,hy.2],by linarith [hx.2,hy.2]⟩

theorem nonagon_interior_nonempty : (interior nonagon).Nonempty :=by
  refine ⟨0,?_⟩
  have H:=interior_mono ball_subset_nonagon
  rw [Metric.isOpen_ball.interior_eq] at H
  exact H (by simp)

end Eberhart
#print axioms Eberhart.vertices_card
#print axioms Eberhart.nonagon_eq_hull
#print axioms Eberhart.extreme_points_nonagon
#print axioms Eberhart.nonagon_interior_nonempty
