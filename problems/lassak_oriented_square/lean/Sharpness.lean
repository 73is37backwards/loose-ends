module

public import problems.lassak_oriented_square.lean.WidthBound
public import problems.lassak_oriented_square.lean.HellyReduction
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
set_option warningAsError true
@[expose] public section

open Set
namespace LassakWidth.Sharp

noncomputable def a : ℝ := LassakWidth.C/2
noncomputable def b : ℝ := (Real.sqrt 3-1)/(2*Real.sqrt 2)

lemma ab_pos : 0 < a ∧ 0 < b ∧ b<a := by
  have ht : 1 < Real.sqrt 3 := by
    have := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have := Real.sqrt_nonneg 3
    nlinarith
  have h2 : 0 < Real.sqrt 2 := by positivity
  have he : a=(Real.sqrt 3+1)/(2*Real.sqrt 2) := by
    unfold a LassakWidth.C
    ring
  rw [he]
  refine ⟨by positivity, ?_, ?_⟩
  · unfold b; positivity
  · unfold b
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

lemma a_sq_add_b_sq : a^2+b^2=1 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h2p : 0 < Real.sqrt 2 := by positivity
  unfold a b LassakWidth.C
  field_simp [h2p.ne']
  nlinarith only [h2,h3]

lemma a_mul_b : a*b = 1/4 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h2p : 0 < Real.sqrt 2 := by positivity
  unfold a b LassakWidth.C
  field_simp [h2p.ne']
  nlinarith only [h2,h3]

noncomputable def n0 : ℝ×ℝ := (a,b)
noncomputable def n1 : ℝ×ℝ := (-b,-a)
noncomputable def n2 : ℝ×ℝ := (b-a,a-b)

noncomputable def v0 : ℝ×ℝ := (-2*a/3,-2*b/3)
noncomputable def v1 : ℝ×ℝ := (2*b/3,2*a/3)
noncomputable def v2 : ℝ×ℝ := (2*(a-b)/3,2*(b-a)/3)

def dot (n x : ℝ×ℝ) : ℝ := n.1*x.1+n.2*x.2
noncomputable def len (n : ℝ×ℝ) : ℝ := Real.sqrt (n.1^2+n.2^2)

noncomputable def K : Set (ℝ×ℝ) := convexHull ℝ {v0,v1,v2}

lemma K_convex : Convex ℝ K := convex_convexHull ℝ _
lemma K_compact : IsCompact K :=
  Set.Finite.isCompact_convexHull ℝ (Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton _)))
lemma v0_mem : v0∈K := subset_convexHull ℝ _ (by simp)
lemma v1_mem : v1∈K := subset_convexHull ℝ _ (by simp)
lemma v2_mem : v2∈K := subset_convexHull ℝ _ (by simp)
lemma K_nonempty : K.Nonempty := ⟨v0,v0_mem⟩

lemma normal_dot_vertices :
    dot n0 v0 = -2/3 ∧ dot n0 v1 = 1/3 ∧ dot n0 v2 = 1/3 ∧
    dot n1 v0 = 1/3 ∧ dot n1 v1 = -2/3 ∧ dot n1 v2 = 1/3 ∧
    dot n2 v0 = 1/3 ∧ dot n2 v1 = 1/3 ∧ dot n2 v2 = -2/3 := by
  unfold dot n0 n1 n2 v0 v1 v2
  dsimp
  repeat' constructor
  all_goals nlinarith only [a_sq_add_b_sq,a_mul_b]

lemma halfplane_convex (n : ℝ×ℝ) (h : ℝ) : Convex ℝ {x : ℝ×ℝ | dot n x ≤ h} := by
  intro x hx y hy d e hd he hde
  change dot n x ≤ h at hx
  change dot n y ≤ h at hy
  change dot n (d • x + e • y) ≤ h
  have h1 := mul_le_mul_of_nonneg_left hx hd
  have h2 := mul_le_mul_of_nonneg_left hy he
  have h3 := congrArg (fun t : ℝ => t*h) hde
  simp only [dot] at h1 h2
  change n.1*(d*x.1+e*y.1)+n.2*(d*x.2+e*y.2)≤h
  nlinarith only [h1,h2,h3]

lemma mem_halfplanes {x : ℝ×ℝ} (hx : x∈K) :
    dot n0 x ≤ 1/3 ∧ dot n1 x ≤ 1/3 ∧ dot n2 x ≤ 1/3 := by
  rcases normal_dot_vertices with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  constructor
  · apply convexHull_min _ (halfplane_convex n0 (1/3)) hx
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with he|he|he <;> subst y <;> change dot n0 _ ≤ 1/3 <;> linarith
  constructor
  · apply convexHull_min _ (halfplane_convex n1 (1/3)) hx
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with he|he|he <;> subst y <;> change dot n1 _ ≤ 1/3 <;> linarith
  · apply convexHull_min _ (halfplane_convex n2 (1/3)) hx
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with he|he|he <;> subst y <;> change dot n2 _ ≤ 1/3 <;> linarith

lemma dot_sub_rev (n p q : ℝ×ℝ) : dot n (q-p) = -dot n (p-q) := by
  simp [dot]
  ring

lemma pair_of_abs (p q : ℝ×ℝ) (hp : p∈K) (hq : q∈K) (n : ℝ×ℝ)
    (h : len n ≤ |dot n (p-q)|) :
    ∃ p'∈K, ∃ q'∈K, len n ≤ dot n (p'-q') := by
  rcases le_total 0 (dot n (p-q)) with hh|hh
  · exact ⟨p,hp,q,hq,by rwa [abs_of_nonneg hh] at h⟩
  · exact ⟨q,hq,p,hp,by rwa [dot_sub_rev n p q, ← abs_of_nonpos hh]⟩

lemma abs_ge_of_sq (x y : ℝ) (_hx : 0≤x) (h : x^2≤y^2) : x≤|y| := by
  have hy := abs_nonneg y
  have he := sq_abs y
  nlinarith

lemma projection_sum_sq (n : ℝ×ℝ) :
    (dot n (v0-v1))^2+(dot n (v1-v2))^2+(dot n (v2-v0))^2 =
      2*(len n)^2 := by
  rcases n with ⟨x,y⟩
  have he : (dot (x,y) (v0-v1))^2+(dot (x,y) (v1-v2))^2+(dot (x,y) (v2-v0))^2 =
      8/3*(a^2+b^2-a*b)*(x^2+y^2)+8/3*(4*a*b-(a^2+b^2))*x*y := by
    simp only [dot,v0,v1,v2,Prod.fst_sub,Prod.snd_sub]
    ring
  simp only [he,a_sq_add_b_sq,a_mul_b, show 4*a*b=4*(a*b) by ring]
  unfold len
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma projection_sum_zero (n : ℝ×ℝ) :
    dot n (v0-v1)+dot n (v1-v2)+dot n (v2-v0)=0 := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

lemma same_sign_pair (x y z : ℝ) : 0≤x*y ∨ 0≤y*z ∨ 0≤z*x := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz
  all_goals first
    | exact Or.inl (mul_nonneg hx hy)
    | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos hx hy)
    | exact Or.inr (Or.inl (mul_nonneg hy hz))
    | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos hy hz))
    | exact Or.inr (Or.inr (mul_nonneg hz hx))
    | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos hz hx))

/-- The example has Euclidean width at least one in every direction. -/
theorem K_width_pair (n : ℝ×ℝ) : ∃ p∈K, ∃ q∈K, len n ≤ dot n (p-q) := by
  let x := dot n (v0-v1)
  let y := dot n (v1-v2)
  let z := dot n (v2-v0)
  have hz : x+y+z=0 := projection_sum_zero n
  have hs : x^2+y^2+z^2=2*(len n)^2 := projection_sum_sq n
  have hl := Real.sqrt_nonneg (n.1^2+n.2^2)
  rcases same_sign_pair x y z with hxy|hyz|hzx
  · have hh : (x+y)^2=z^2 := by rw [show x+y= -z by linarith]; ring
    have hb : (len n)^2≤z^2 := by nlinarith only [hs,hxy,hh]
    exact pair_of_abs v2 v0 v2_mem v0_mem n (abs_ge_of_sq _ _ hl hb)
  · have hh : (y+z)^2=x^2 := by rw [show y+z= -x by linarith]; ring
    have hb : (len n)^2≤x^2 := by nlinarith only [hs,hyz,hh]
    exact pair_of_abs v0 v1 v0_mem v1_mem n (abs_ge_of_sq _ _ hl hb)
  · have hh : (z+x)^2=y^2 := by rw [show z+x= -y by linarith]; ring
    have hb : (len n)^2≤y^2 := by nlinarith only [hs,hzx,hh]
    exact pair_of_abs v1 v2 v1_mem v2_mem n (abs_ge_of_sq _ _ hl hb)

/-- For the fixed coordinate orientation, no square of side >1/C fits in K. -/
theorem sharp_square_bound (r : ℝ) (hr : 0≤r)
    (hfit : ∃ c : ℝ×ℝ, ∀ v : ℝ×ℝ, |v.1|≤r → |v.2|≤r → c+v∈K) :
    2*r ≤ 1/LassakWidth.C := by
  obtain ⟨c,hc⟩ := hfit
  have h0 := (mem_halfplanes (hc (r,r) (by simp [abs_of_nonneg hr]) (by simp [abs_of_nonneg hr]))).1
  have h1 := (mem_halfplanes (hc (-r,-r) (by simp [abs_of_nonneg hr]) (by simp [abs_of_nonneg hr]))).2.1
  have h2 := (mem_halfplanes (hc (-r,r) (by simp [abs_of_nonneg hr]) (by simp [abs_of_nonneg hr]))).2.2
  have h : 4*a*r ≤ 1 := by
    simp only [dot,n0,n1,n2,Prod.fst_add,Prod.snd_add] at h0 h1 h2
    nlinarith only [h0,h1,h2]
  apply (le_div_iff₀ LassakWidth.C_pos).2
  unfold a at h
  nlinarith only [h]

/-- The three supporting inequalities describe exactly the triangle K.
The coefficients 1/3 - nᵢ·x are its barycentric coordinates. -/
theorem mem_of_halfplanes {x : ℝ×ℝ}
    (h0 : dot n0 x ≤ 1/3) (h1 : dot n1 x ≤ 1/3) (h2 : dot n2 x ≤ 1/3) : x∈K := by
  let w : Fin 3 → ℝ := ![1/3-dot n0 x,1/3-dot n1 x,1/3-dot n2 x]
  let v : Fin 3 → ℝ×ℝ := ![v0,v1,v2]
  have hw (i : Fin 3) : 0≤w i := by
    fin_cases i <;> simp [w] <;> linarith
  have hsum : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three,w,dot,n0,n1,n2]
    ring
  have hv (i : Fin 3) : v i∈K := by
    fin_cases i
    · exact v0_mem
    · exact v1_mem
    · exact v2_mem
  have h := K_convex.sum_mem (t:=Finset.univ) (fun i _ => hw i) hsum (fun i _ => hv i)
  have he : ∑ i : Fin 3, w i • v i = x := by
    rw [Fin.sum_univ_three]
    apply Prod.ext
    · change (1/3-dot n0 x)*(-2*a/3)+(1/3-dot n1 x)*(2*b/3)+
        (1/3-dot n2 x)*(2*(a-b)/3)=x.1
      unfold dot n0 n1 n2
      dsimp
      calc
        _ = (4/3)*(a^2+b^2-a*b)*x.1 + (2/3)*(4*a*b-(a^2+b^2))*x.2 := by ring
        _ = x.1 := by simp only [a_sq_add_b_sq,a_mul_b,show 4*a*b=4*(a*b) by ring]; ring
    · change (1/3-dot n0 x)*(-2*b/3)+(1/3-dot n1 x)*(2*a/3)+
        (1/3-dot n2 x)*(2*(b-a)/3)=x.2
      unfold dot n0 n1 n2
      dsimp
      calc
        _ = (4/3)*(a^2+b^2-a*b)*x.2 + (2/3)*(4*a*b-(a^2+b^2))*x.1 := by ring
        _ = x.2 := by simp only [a_sq_add_b_sq,a_mul_b,show 4*a*b=4*(a*b) by ring]; ring
  rwa [he] at h

lemma K_interior : (interior K).Nonempty := by
  have ha0 : 0<a := ab_pos.1
  have hb0 : 0<b := ab_pos.2.1
  have hab : b<a := ab_pos.2.2
  have ha1 : a≤1 := by nlinarith [a_sq_add_b_sq]
  have hb1 : b≤1 := by nlinarith [a_sq_add_b_sq]
  let O : Set (ℝ×ℝ) := Set.Ioo (-(1/10:ℝ)) (1/10) ×ˢ Set.Ioo (-(1/10:ℝ)) (1/10)
  have hopen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hmem : (0:ℝ×ℝ)∈O := by norm_num [O]
  have hsub : O⊆K := by
    intro x hx
    change x.1∈Set.Ioo (-(1/10:ℝ)) (1/10) ∧ x.2∈Set.Ioo (-(1/10:ℝ)) (1/10) at hx
    apply mem_of_halfplanes <;> simp only [dot,n0,n1,n2]
    · have h1 := mul_le_mul_of_nonneg_left hx.1.2.le ha0.le
      have h2 := mul_le_mul_of_nonneg_left hx.2.2.le hb0.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hx.1.1.le hb0.le
      have h2 := mul_le_mul_of_nonneg_left hx.2.1.le ha0.le
      linarith
    · have hd : 0≤a-b := by linarith
      have h1 := mul_le_mul_of_nonneg_left hx.1.1.le hd
      have h2 := mul_le_mul_of_nonneg_left hx.2.2.le hd
      nlinarith only [h1,h2,ha1,hb0]
  exact ⟨0, interior_maximal hsub hopen hmem⟩

/-- All three side vectors of the sharp triangle have squared length 4/3. -/
theorem sharp_vertices_equidistant :
    len (v0-v1)^2=4/3 ∧ len (v1-v2)^2=4/3 ∧ len (v2-v0)^2=4/3 := by
  unfold len
  repeat' constructor
  all_goals rw [Real.sq_sqrt (by positivity)]
  all_goals simp only [v0,v1,v2,Prod.fst_sub,Prod.snd_sub]
  all_goals nlinarith only [a_sq_add_b_sq,a_mul_b]

/-- The prescribed triangle with vertices r nᵢ has squared side length 3r². -/
theorem normal_vertices_equidistant (r : ℝ) :
    len (r • n0-r • n1)^2=3*r^2 ∧ len (r • n1-r • n2)^2=3*r^2 ∧
      len (r • n2-r • n0)^2=3*r^2 := by
  unfold len
  repeat' constructor
  all_goals rw [Real.sq_sqrt (by positivity)]
  all_goals simp only [n0,n1,n2,Prod.smul_def,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
  all_goals nlinarith only [congrArg (fun t : ℝ => r^2*t) a_sq_add_b_sq,
    congrArg (fun t : ℝ => r^2*t) a_mul_b]

/-- The equal-side triangle of circumradius r whose vertices point toward
the three supporting normals cannot fit if its height 3r/2 exceeds 1/2. -/
theorem sharp_triangle_bound (r : ℝ) (c : ℝ×ℝ)
    (h0 : c+r • n0∈K) (h1 : c+r • n1∈K) (h2 : c+r • n2∈K) :
    3*r/2≤1/2 := by
  have he0 := (mem_halfplanes h0).1
  have he1 := (mem_halfplanes h1).2.1
  have he2 := (mem_halfplanes h2).2.2
  change a*(c.1+r*a)+b*(c.2+r*b)≤1/3 at he0
  change -b*(c.1+r*(-b))+-a*(c.2+r*(-a))≤1/3 at he1
  change (b-a)*(c.1+r*(b-a))+(a-b)*(c.2+r*(a-b))≤1/3 at he2
  nlinarith only [he0,he1,he2,congrArg (fun t : ℝ => r*t) a_sq_add_b_sq,
    congrArg (fun t : ℝ => r*t) a_mul_b]

lemma K_width_one : LassakWidth.Helly.WidthAtLeast K 1 := by
  apply (LassakWidth.Helly.width_iff K_compact K_nonempty 1).2
  intro n
  simpa only [one_mul,len,dot,LassakWidth.Helly.dot] using K_width_pair n

/-- The example has minimal width exactly one (not just at least one). -/
theorem K_width_exact {w : ℝ} (hw : LassakWidth.Helly.WidthAtLeast K w) : w≤1 := by
  obtain ⟨p,hp,q,hq,hineq⟩ := (LassakWidth.Helly.width_iff K_compact K_nonempty w).1 hw n0
  have hn : Real.sqrt (n0.1^2+n0.2^2)=1 := by
    change Real.sqrt (a^2+b^2)=1
    rw [a_sq_add_b_sq,Real.sqrt_one]
  rw [hn,mul_one] at hineq
  have hp0 := (mem_halfplanes hp).1
  have hq1 := (mem_halfplanes hq).2.1
  have hq2 := (mem_halfplanes hq).2.2
  simp only [dot,LassakWidth.Helly.dot,n0,n1,n2,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [hineq,hp0,hq1,hq2]

lemma reciprocal_C_eq : 1/LassakWidth.C = Real.sqrt (2-Real.sqrt 3) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h2p := Real.sqrt_nonneg 2
  have h3p := Real.sqrt_nonneg 3
  have h3lt : Real.sqrt 3<2 := by nlinarith
  have he : (1/LassakWidth.C)^2 = 2-Real.sqrt 3 := by
    unfold LassakWidth.C
    have hh2 : Real.sqrt 2≠0 := by positivity
    have hh3 : Real.sqrt 3+1≠0 := by positivity
    field_simp [hh2,hh3]
    nlinarith only [h2,h3,congrArg (fun t : ℝ => t*Real.sqrt 3) h3]
  have hs := Real.sq_sqrt (show 0≤2-Real.sqrt 3 by linarith)
  have hp := Real.sqrt_nonneg (2-Real.sqrt 3)
  have hcp : 0<1/LassakWidth.C := one_div_pos.mpr LassakWidth.C_pos
  nlinarith

/-- Literal sharpness against a square of side 2r in the chosen orientation. -/
theorem sharp_square_bound_literal (r : ℝ) (hr : 0≤r) (hf : LassakWidth.Helly.Fits K r) :
    2*r ≤ Real.sqrt (2-Real.sqrt 3) := by
  rw [←reciprocal_C_eq]
  exact sharp_square_bound r hr hf

end LassakWidth.Sharp
