module
public import problems.ornstein_uhlenbeck_torsion.lean.PlanarPolynomialAlgebra
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section

namespace OrnsteinUhlenbeckTorsion

open Set Metric

abbrev PlanarPoint := ℝ × ℝ

theorem planarH_pos : 0 < planarH := by norm_num [planarH]
theorem planarH_small : planarH ≤ 1/8 := by norm_num [planarH]

def planarT (p : PlanarPoint) : ℝ := (p.2+1)/planarH

def planarDomain : Set PlanarPoint :=
  {p | -2 < p.1 ∧ p.1 < 2 ∧ -(1+planarH*p.1) < planarT p ∧
    planarT p < 1+planarH*p.1}

def planarClosed : Set PlanarPoint :=
  {p | -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -(1+planarH*p.1) ≤ planarT p ∧
    planarT p ≤ 1+planarH*p.1}

theorem planarDomain_open : IsOpen planarDomain := by
  unfold planarDomain
  have hc : Continuous planarT := by unfold planarT; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (by fun_prop) hc).inter (isOpen_lt hc (by fun_prop))))

theorem planarClosed_closed : IsClosed planarClosed := by
  unfold planarClosed
  have hc : Continuous planarT := by unfold planarT; fun_prop
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (by fun_prop) hc).inter (isClosed_le hc (by fun_prop))))

theorem planarDomain_convex : Convex ℝ planarDomain := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1,hp2,hp3,hp4⟩
  rcases hq with ⟨hq1,hq2,hq3,hq4⟩
  have aux (v w : ℝ) (hv : 0 < v) (hw : 0 < w) : 0 < a*v+b*w := by
    by_cases hz : a = 0
    · have hbp : 0 < b := by linarith
      simpa [hz] using mul_pos hbp hw
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      exact add_pos_of_pos_of_nonneg (mul_pos hap hv) (mul_nonneg hb hw.le)
  change -2 < a*p.1+b*q.1 ∧ a*p.1+b*q.1 < 2 ∧
    -(1+planarH*(a*p.1+b*q.1)) < (a*p.2+b*q.2+1)/planarH ∧
    (a*p.2+b*q.2+1)/planarH < 1+planarH*(a*p.1+b*q.1)
  have he : (a*p.2+b*q.2+1)/planarH = a*planarT p+b*planarT q := by
    unfold planarT
    field_simp [planarH_pos.ne']
    linear_combination -hab
  rw [he]
  refine ⟨?_,?_,?_,?_⟩
  · have := aux (p.1+2) (q.1+2) (by linarith) (by linarith)
    nlinarith
  · have := aux (2-p.1) (2-q.1) (by linarith) (by linarith)
    nlinarith
  · have := aux (1+planarH*p.1+planarT p) (1+planarH*q.1+planarT q)
      (by linarith) (by linarith)
    linear_combination this + hab
  · have := aux (1+planarH*p.1-planarT p) (1+planarH*q.1-planarT q)
      (by linarith) (by linarith)
    linear_combination this + hab

theorem planarClosure_subset : closure planarDomain ⊆ planarClosed := by
  apply closure_minimal _ planarClosed_closed
  intro p hp
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

theorem planarClosed_bounds {p : PlanarPoint} (hp : p ∈ planarClosed) :
    |p.1| ≤ 2 ∧ |planarT p| ≤ 5/4 ∧ |p.2| ≤ 37/32 := by
  rcases hp with ⟨h1,h2,h3,h4⟩
  have hx : |p.1| ≤ 2 := abs_le.mpr ⟨h1,h2⟩
  have hh := planarH_small
  have hpos := planarH_pos
  have hprod := mul_le_mul_of_nonneg_left h2 hpos.le
  have ht : |planarT p| ≤ 5/4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : p.2 = -1+planarH*planarT p := by
    unfold planarT
    field_simp [hpos.ne']
    ring
  have hh1 := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hpos.le
  have hh2 := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hpos.le
  exact ⟨hx,ht,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem planarDomain_bounded : Bornology.IsBounded planarDomain := by
  apply (isBounded_closedBall (x := (0 : PlanarPoint)) (r := 2)).subset
  intro p hp
  obtain ⟨hx,_,hy⟩ := planarClosed_bounds (planarClosure_subset (subset_closure hp))
  rw [mem_closedBall, dist_eq_norm, sub_zero, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le hx (hy.trans (by norm_num))

theorem planar_frontier {p : PlanarPoint} (hp : p ∈ frontier planarDomain) :
    p.1 = -2 ∨ p.1 = 2 ∨ planarT p = -(1+planarH*p.1) ∨
      planarT p = 1+planarH*p.1 := by
  have hn : p ∉ planarDomain := by
    rw [frontier, planarDomain_open.interior_eq] at hp
    exact hp.2
  obtain ⟨h1,h2,h3,h4⟩ := planarClosure_subset (frontier_subset_closure hp)
  by_contra h
  push Not at h
  exact hn ⟨lt_of_le_of_ne h1 h.1.symm, lt_of_le_of_ne h2 h.2.1,
    lt_of_le_of_ne h3 h.2.2.1.symm, lt_of_le_of_ne h4 h.2.2.2⟩

def planarTest (s : ℝ) : PlanarPoint := (s,-1-planarH*(1+planarH*s)/2)

@[simp] theorem planarTest_fst (s : ℝ) : (planarTest s).1 = s := rfl
@[simp] theorem planarTest_T (s : ℝ) : planarT (planarTest s) = -(1+planarH*s)/2 := by
  unfold planarT planarTest
  dsimp
  field_simp [planarH_pos.ne']
  ring

theorem planarTest_mem {s : ℝ} (hs : |s| ≤ 1) : planarTest s ∈ planarDomain := by
  have hh := planarH_small
  have hpos := planarH_pos
  have hl := (abs_le.mp hs).1
  have hu := (abs_le.mp hs).2
  have hw : 0 < 1+planarH*s := by
    have := mul_le_mul_of_nonneg_left hl hpos.le
    linarith
  change -2 < (planarTest s).1 ∧ (planarTest s).1 < 2 ∧
    -(1+planarH*(planarTest s).1) < planarT (planarTest s) ∧
    planarT (planarTest s) < 1+planarH*(planarTest s).1
  simp only [planarTest_fst, planarTest_T]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem planarDomain_nonempty : planarDomain.Nonempty :=
  ⟨planarTest 0,planarTest_mem (by norm_num)⟩

theorem planarTest_midpoint :
    (1/2:ℝ) • planarTest (-1)+(1/2:ℝ) • planarTest 1 = planarTest 0 := by
  ext
  · simp [planarTest]
  · simp [planarTest]
    ring

def planarW (p : PlanarPoint) : ℝ := planarH^2 * planarU planarH p.1 (planarT p)

theorem planarP_bounds {h x t : ℝ} (h0 : 0 ≤ h) (hh : h ≤ 1/8)
    (hx : |x| ≤ 2) (ht : |t| ≤ 2) :
    3/4 ≤ planarP h x t ∧ planarP h x t ≤ 5/4 := by
  have hp2 := pow_le_pow_left₀ h0 hh 2
  have hp3 := pow_le_pow_left₀ h0 hh 3
  have ht2 : t^2 ≤ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    norm_num [sq_abs] at this
    exact this
  have h1 : |-(h*t/6)| ≤ (1/8:ℝ)*2/6 := by
    rw [abs_neg,abs_div,abs_mul,abs_of_nonneg h0,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
    gcongr
  have h2 : |h^2*(8*t^2+3)/72| ≤ (1/8:ℝ)^2*35/72 := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    linarith
  have ht3 : |t^3| ≤ 8 := by
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg t) ht 3
    norm_num at this
    exact this
  have ha : |-(17*t^3/540)| ≤ (17:ℝ)*8/540 := by
    rw [abs_neg,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤17),
      abs_of_nonneg (by norm_num : (0:ℝ)≤540)]
    gcongr
  have hb : |t/80| ≤ (2:ℝ)/80 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤80)]
    gcongr
  have hc : |5*x/12| ≤ (5:ℝ)*2/12 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5),
      abs_of_nonneg (by norm_num : (0:ℝ)≤12)]
    gcongr
  have hinner : |-(17*t^3/540)+t/80-5*x/12| ≤
      (17:ℝ)*8/540+2/80+5*2/12 := by
    calc
      _ ≤ |-(17*t^3/540)+t/80|+|5*x/12| := abs_sub _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc
  have h3 : |h^3*(-17*t^3/540+t/80-5*x/12)| ≤
      (1/8:ℝ)^3*((17:ℝ)*8/540+2/80+5*2/12) := by
    rw [abs_mul,abs_pow,abs_of_nonneg h0]
    gcongr
    convert hinner using 1; ring_nf
  have he : planarP h x t-1 = -(h*t/6)+h^2*(8*t^2+3)/72+
      h^3*(-17*t^3/540+t/80-5*x/12) := by unfold planarP; ring
  have hab : |planarP h x t-1| ≤ 1/4 := by
    rw [he]
    calc
      _ ≤ (1/8:ℝ)*2/6+(1/8)^2*35/72+(1/8)^3*(17*8/540+2/80+5*2/12) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      _ ≤ _ := by norm_num
  have hab' := abs_le.mp hab
  constructor <;> linarith

theorem planarW_closed {p : PlanarPoint} (hp : p ∈ planarClosed) :
    0 ≤ planarW p ∧ planarW p ≤ 2*planarH^2 := by
  obtain ⟨hx,ht,_⟩ := planarClosed_bounds hp
  have h0 := planarH_pos
  have hh := planarH_small
  have hb := planarP_bounds h0.le hh hx (ht.trans (by norm_num))
  have hs : 0 ≤ 1+planarH*p.1 := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 h0.le
    linarith
  have hs' : 1+planarH*p.1 ≤ 5/4 := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 h0.le
    linarith
  have hd : 0 ≤ planarD planarH p.1 (planarT p) := by
    unfold planarD
    have hh1 := abs_le.mpr ⟨hp.2.2.1,hp.2.2.2⟩
    have := pow_le_pow_left₀ (abs_nonneg _) hh1 2
    simpa [sq_abs, sub_nonneg] using this
  have hd' : planarD planarH p.1 (planarT p) ≤ (5/4)^2 := by
    unfold planarD
    have := pow_le_pow_left₀ hs hs' 2
    nlinarith [sq_nonneg (planarT p)]
  unfold planarW planarU
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ planarH^2*((5/4)^2*(5/4)^2/2) := by gcongr <;> linarith
    _ ≤ _ := by nlinarith [sq_nonneg planarH]

theorem planarW_slant {p : PlanarPoint}
    (hp : planarT p = -(1+planarH*p.1) ∨ planarT p = 1+planarH*p.1) :
    planarW p = 0 := by
  unfold planarW planarU planarD
  rcases hp with h|h <;> rw [h] <;> ring

end OrnsteinUhlenbeckTorsion
