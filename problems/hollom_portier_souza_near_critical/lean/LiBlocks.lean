module
public import problems.hollom_portier_souza_near_critical.lean.LiHereditary
public import Mathlib.Analysis.Convex.Function
@[expose] public section
namespace RLONearCritical
noncomputable section
open scoped Classical
open Real

def liGap (x : ℝ) : ℝ := 1 - sqrt (1-x^2)

theorem li_gap_even (x : ℝ) : liGap (-x)=liGap x := by simp [liGap]

theorem li_gap_convex : ConvexOn ℝ (Set.Icc (-1:ℝ) 1) liGap := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx2 : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hy2 : 0 ≤ 1-y^2 := by nlinarith [hy.1,hy.2]
  let u := sqrt (1-x^2)
  let v := sqrt (1-y^2)
  have hu : u^2=1-x^2 := sq_sqrt hx2
  have hv : v^2=1-y^2 := sq_sqrt hy2
  have E : (a*x+b*y)^2+(a*u+b*v)^2 + a*b*((x-y)^2+(u-v)^2)
      = (a+b)*(a*(x^2+u^2)+b*(y^2+v^2)) := by ring
  rw [hu,hv,hab] at E
  have H : (a*u+b*v)^2 ≤ 1-(a*x+b*y)^2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (u-v)))]
  have K := le_sqrt_of_sq_le H
  simp only [liGap,smul_eq_mul]
  change 1-sqrt (1-(a*x+b*y)^2) ≤ a*(1-u)+b*(1-v)
  linarith

theorem li_gap_pair {s t z:ℝ} (hz:|z|≤s) (hst:s+|t|≤1):
    liGap (z+t)+liGap (z-t)≤liGap (s+t)+liGap (s-t):=by
  have hs :0≤s := (abs_nonneg z).trans hz
  let f : ℝ→ℝ := fun x => liGap (x+t)+liGap (x-t)
  have domain (x:ℝ) (hx:x∈Set.Icc (-s) s) :
      x+t∈Set.Icc (-1:ℝ) 1 ∧ x-t∈Set.Icc (-1:ℝ) 1 := by
    obtain ⟨h1,h2⟩:=hx
    constructor <;> constructor <;> linarith [le_abs_self t,neg_abs_le t]
  have hf : ConvexOn ℝ (Set.Icc (-s) s) f := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have H := li_gap_convex.2 (domain x hx).1 (domain y hy).1 ha hb hab
    have K := li_gap_convex.2 (domain x hx).2 (domain y hy).2 ha hb hab
    simp only [smul_eq_mul] at H K ⊢
    rw [show a*(x+t)+b*(y+t)=a*x+b*y+t by linear_combination t*hab] at H
    rw [show a*(x-t)+b*(y-t)=a*x+b*y-t by linear_combination (-t)*hab] at K
    dsimp [f]
    linarith
  have h := hf.le_on_segment (Set.left_mem_Icc.mpr (by linarith : -s≤s))
    (Set.right_mem_Icc.mpr (by linarith : -s≤s))
    (show z∈segment ℝ (-s) s by rw [segment_eq_Icc (by linarith : -s≤s)]; exact abs_le.mp hz)
  have he : f (-s)=f s := by
    dsimp [f]
    rw [show -s+t= -(s-t) by ring, show -s-t= -(s+t) by ring, li_gap_even,li_gap_even,add_comm]
  simpa only [he,max_self] using h

/-- Two gap thresholds cannot both exceed their horizontal moduli
when their sum is bounded by the difference in horizontal coordinates. -/
theorem li_gap_separate {p q x y:ℝ} (h:liGap x+liGap y≤p-q):
    liGap x≤|p| ∨ liGap y≤|q|:=by
  by_contra! hfail
  linarith [le_abs_self p,neg_abs_le q]

def liBlockX (A h k:ℝ)(x y:Bool):ℝ := A+liSign x*h+liSign y*k
def liBlockY (B t u:ℝ)(x y:Bool):ℝ := B+liSign x*t-liSign y*u

theorem li_block_two (A B h k t u:ℝ)
  (ht:0≤t)(hu:0≤u)(ht':t≤1/2)(hu':u≤1/2)
  (hb:|B|≤t+u)(hh:liGap (2*t)≤2*h)(hk:liGap (2*u)≤2*k):
  2≤∑ x:Bool,∑ y:Bool,(if liGap (liBlockY B t u x y)≤|liBlockX A h k x y| then 1 else 0 : ℕ):=by
  let G (x y:Bool):Prop := liGap (liBlockY B t u x y)≤|liBlockX A h k x y|
  have hD : G true true ∨ G false false := by
    have H:=li_gap_pair (s:=t+u) (t:=t-u) hb
      (by rcases le_total t u with H|H
          · rw [abs_of_nonpos (sub_nonpos.mpr H)]; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr H)]; linarith)
    rw [show t+u+(t-u)=2*t by ring, show t+u-(t-u)=2*u by ring] at H
    dsimp [G,liBlockX,liBlockY,liSign]
    apply li_gap_separate
    convert (show liGap (B+(t-u))+liGap (B-(t-u))≤2*h+2*k by linarith) using 1 <;> ring
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  have hP : G true true ∨ G true false ∨ G false true := by
    by_cases H:B≤u-t
    · have e:=li_gap_pair (s:=u) (t:=u) (z:=B+t)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
        (by rw [abs_of_nonneg hu];linarith)
      rw [show u+u=2*u by ring,sub_self] at e
      have g0:liGap 0=0:=by simp [liGap]
      rw [g0,add_zero] at e
      have P:G true false ∨ G true true:=by
        dsimp [G,liBlockX,liBlockY,liSign]
        apply Or.symm
        apply li_gap_separate
        convert (show liGap ((B+t)-u)+liGap ((B+t)+u)≤2*k by linarith) using 1 <;> ring
      tauto
    · have e:=li_gap_pair (s:=t) (t:=t) (z:=B-u)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
        (by rw [abs_of_nonneg ht];linarith)
      rw [show t+t=2*t by ring,sub_self] at e
      have g0:liGap 0=0:=by simp [liGap]
      rw [g0,add_zero] at e
      have P:G true true ∨ G false true:=by
        dsimp [G,liBlockX,liBlockY,liSign]
        apply li_gap_separate
        convert (show liGap ((B-u)+t)+liGap ((B-u)-t)≤2*h by linarith) using 1 <;> ring
      tauto
  have hM : G false false ∨ G true false ∨ G false true := by
    by_cases H:B≤t-u
    · have e:=li_gap_pair (s:=t) (t:=t) (z:=B+u)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
        (by rw [abs_of_nonneg ht];linarith)
      rw [show t+t=2*t by ring,sub_self] at e
      have g0:liGap 0=0:=by simp [liGap]
      rw [g0,add_zero] at e
      have P:G true false ∨ G false false:=by
        dsimp [G,liBlockX,liBlockY,liSign]
        apply li_gap_separate
        convert (show liGap ((B+u)+t)+liGap ((B+u)-t)≤2*h by linarith) using 1 <;> ring
      tauto
    · have e:=li_gap_pair (s:=u) (t:=u) (z:=B-t)
        (abs_le.mpr ⟨by linarith,by linarith⟩)
        (by rw [abs_of_nonneg hu];linarith)
      rw [show u+u=2*u by ring,sub_self] at e
      have g0:liGap 0=0:=by simp [liGap]
      rw [g0,add_zero] at e
      have P:G false true ∨ G false false:=by
        dsimp [G,liBlockX,liBlockY,liSign]
        apply li_gap_separate
        convert (show liGap ((B-t)-u)+liGap ((B-t)+u)≤2*k by linarith) using 1 <;> ring
      tauto
  change 2≤∑ x:Bool, ∑ y:Bool,(if G x y then 1 else 0)
  simp only [Fintype.sum_bool]
  by_cases a:G false false <;> by_cases b:G false true <;>
    by_cases c:G true false <;> by_cases d:G true true <;> simp_all
#print axioms li_block_two
end
end RLONearCritical
