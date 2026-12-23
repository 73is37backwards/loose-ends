module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section


set_option warningAsError true

open Set Filter Topology
namespace StableMaximal

/-- A continuous real function with no strictly concave quadratic upper
contact at interior points is convex. The proof uses a perturbed chord and
an interior maximum on a compact interval. -/
theorem convex_of_no_concave_contact (g : ℝ → ℝ) (s : Set ℝ)
    (hg : Continuous g) (hs : Convex ℝ s)
    (hcontact : ∀ t ∈ s, ∀ A B C : ℝ, A < 0 →
      ¬ IsLocalMax (fun u => g u-(A*u^2+B*u+C)) t) :
    ConvexOn ℝ s g := by
  have chord (x y z : ℝ) (hx : x∈s) (hy : y∈s) (hxy : x<y)
      (hxz : x<z) (hzy : z<y) :
      g z ≤ g x + (g y-g x)/(y-x)*(z-x) := by
    by_contra! hbad
    let l : ℝ → ℝ := fun u => g x+(g y-g x)/(y-x)*(u-x)
    let δ : ℝ := (g z-l z)/(2*((z-x)*(y-z)))
    have hd : 0<δ := by
      have hh : 0<g z-l z := by dsimp [l]; linarith
      exact div_pos hh (by positivity)
    let φ : ℝ → ℝ := fun u => l u+δ*(u-x)*(y-u)
    let h : ℝ → ℝ := fun u => g u-φ u
    have hlx : l x=g x := by simp [l]
    have hly : l y=g y := by dsimp [l]; field_simp; ring
    have hx0 : h x=0 := by simp [h,φ,hlx]
    have hy0 : h y=0 := by simp [h,φ,hly]
    have hzδ : δ*(z-x)*(y-z)=(g z-l z)/2 := by dsimp [δ]; field_simp
    have hz0 : 0<h z := by dsimp [h,φ]; rw [hzδ]; dsimp [l]; linarith
    have hhcont : Continuous h := by dsimp [h,φ,l]; fun_prop
    obtain ⟨t,ht,htmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hxy.le) hhcont.continuousOn
    have hzt : h z≤h t := htmax ⟨hxz.le,hzy.le⟩
    have htx : x<t := by
      by_contra! hx'
      have e : t=x := le_antisymm hx' ht.1
      rw [e,hx0] at hzt
      linarith
    have hty : t<y := by
      by_contra! hy'
      have e : t=y := le_antisymm ht.2 hy'
      rw [e,hy0] at hzt
      linarith
    have hts : t∈s := by
      have ha : 0≤(y-t)/(y-x) := div_nonneg (by linarith) (by linarith)
      have hb : 0≤(t-x)/(y-x) := div_nonneg (by linarith) (by linarith)
      have hab : (y-t)/(y-x)+(t-x)/(y-x)=1 := by field_simp; ring
      have he : (y-t)/(y-x)*x+(t-x)/(y-x)*y=t := by field_simp; ring
      simpa only [smul_eq_mul,he] using hs hx hy ha hb hab
    have hm : IsLocalMax h t := htmax.isLocalMax (Icc_mem_nhds htx hty)
    have hφ : h = (fun u => g u-((-δ)*u^2+
        ((g y-g x)/(y-x)+δ*(x+y))*u+(g x-(g y-g x)/(y-x)*x-δ*x*y))) := by
      funext u; dsimp [h,φ,l]; ring
    rw [hφ] at hm
    exact hcontact t hts _ _ _ (by linarith) hm
  rw [convexOn_iff_pairwise_pos]
  refine ⟨hs,?_⟩
  intro x hx y hy hne a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · have hxz : x<a*x+b*y := by nlinarith [mul_pos hb (sub_pos.mpr hxy), congrArg (fun t : ℝ => t*x) hab]
    have hzy : a*x+b*y<y := by nlinarith [mul_pos ha (sub_pos.mpr hxy), congrArg (fun t : ℝ => t*y) hab]
    have hh := chord x y (a*x+b*y) hx hy hxy hxz hzy
    have he : g x+(g y-g x)/(y-x)*(a*x+b*y-x)=a*g x+b*g y := by
      have h : b=1-a := by linarith
      rw [h]; field_simp; ring
    rwa [he] at hh
  · have hyz : y<b*y+a*x := by nlinarith [mul_pos ha (sub_pos.mpr hyx), congrArg (fun t : ℝ => t*y) hab]
    have hzx : b*y+a*x<x := by nlinarith [mul_pos hb (sub_pos.mpr hyx), congrArg (fun t : ℝ => t*x) hab]
    have hh := chord y x (b*y+a*x) hy hx hyx hyz hzx
    have he : g y+(g x-g y)/(x-y)*(b*y+a*x-y)=b*g y+a*g x := by
      have h : b=1-a := by linarith
      rw [h]; field_simp; ring
    rw [he] at hh
    simpa [add_comm] using hh

end StableMaximal
