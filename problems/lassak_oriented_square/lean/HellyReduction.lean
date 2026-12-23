module
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic
set_option warningAsError true
@[expose] public section

open Set
open scoped BigOperators
namespace LassakWidth.Helly

abbrev Plane := ℝ×ℝ

def dot (n x:Plane) : ℝ := n.1*x.1+n.2*x.2
noncomputable def support (K:Set Plane) (n:Plane) : ℝ := sSup (dot n '' K)
def halfplane (n:Plane) (b:ℝ) : Set Plane := {x | dot n x≤b}
noncomputable def shift (K:Set Plane) (r:ℝ) (n:Plane) := support K n-r*(|n.1|+|n.2|)
def Fits (K:Set Plane) (r:ℝ) := ∃ c:Plane, ∀ v:Plane, |v.1|≤r → |v.2|≤r → c+v∈K

theorem dot_continuous (n:Plane) : Continuous (dot n) := by
  unfold dot
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem dot_add (n x y:Plane) : dot n (x+y)=dot n x+dot n y := by unfold dot; simp [Prod.fst_add,Prod.snd_add]; ring

theorem dot_neg_left (n x:Plane) : dot (-n) x= -dot n x := by unfold dot; simp; ring

theorem dot_smul_left (a:ℝ) (n x:Plane) : dot (a • n) x=a*dot n x := by unfold dot; simp [smul_eq_mul]; ring

theorem dot_zero (x:Plane) : dot 0 x=0 := by simp [dot]

theorem halfplane_closed (n:Plane) (b:ℝ) : IsClosed (halfplane n b) :=
  isClosed_le (dot_continuous n) continuous_const

theorem halfplane_convex (n:Plane) (b:ℝ) : Convex ℝ (halfplane n b) := by
  intro x hx y hy a c ha hc hac
  change dot n x≤b at hx
  change dot n y≤b at hy
  change dot n (a • x+c • y)≤b
  have he : dot n (a • x+c • y)=a*dot n x+c*dot n y := by unfold dot; simp [smul_eq_mul]; ring
  rw [he]
  calc
    _ ≤ a*b+c*b := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    _ = b := by rw [←add_mul,hac,one_mul]

theorem support_upper {K:Set Plane} (hc:IsCompact K) (n:Plane) {x:Plane} (hx:x∈K) : dot n x≤support K n := by
  apply le_csSup ((hc.image (dot_continuous n)).bddAbove)
  exact ⟨x,hx,rfl⟩

theorem support_attained {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty) (n:Plane) :
    ∃ x∈K,dot n x=support K n := by
  have himg := hc.image (dot_continuous n)
  have he : (dot n '' K).Nonempty := hne.image _
  exact himg.sSup_mem he

theorem support_zero {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty) : support K 0=0 := by
  obtain ⟨x,hx,h⟩ := support_attained hc hne (0:Plane)
  rw [dot_zero] at h
  exact h.symm

theorem support_smul {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty) (n:Plane) {a:ℝ} (ha:0≤a) :
    support K (a • n)=a*support K n := by
  obtain ⟨x,hx,hxe⟩ := support_attained hc hne n
  obtain ⟨y,hy,hye⟩ := support_attained hc hne (a • n)
  rw [dot_smul_left] at hye
  have h1 := support_upper hc (a • n) hx
  rw [dot_smul_left,hxe] at h1
  have h2 := mul_le_mul_of_nonneg_left (support_upper hc n hy) ha
  linarith

/-- A compact convex set is the intersection of its supporting halfplanes. -/
theorem mem_of_support_le {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K) (hne:K.Nonempty)
    {x:Plane} (hx:∀ n:Plane,dot n x≤support K n) : x∈K := by
  by_contra hnot
  obtain ⟨f,b,hF,hxF⟩ := geometric_hahn_banach_closed_point hv hc.isClosed hnot
  let n : Plane := (f (1,0), f (0,1))
  have he (y:Plane) : f y=dot n y := by
    have hy : y = y.1 • ((1,0):Plane) + y.2 • ((0,1):Plane) := by ext <;> simp [smul_eq_mul]
    calc
      f y = f (y.1 • ((1,0):Plane) + y.2 • ((0,1):Plane)) := congrArg f hy
      _ = dot n y := by simp only [map_add,map_smul,smul_eq_mul,dot,n]; ring
  obtain ⟨y,hy,hye⟩ := support_attained hc hne n
  have h1 := hF y hy
  rw [he y,hye] at h1
  rw [he x] at hxF
  linarith [hx n]

/-- The center constraints of an axis-parallel square are shifted supporting halfplanes. -/
theorem fits_iff {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K) (hne:K.Nonempty) {r:ℝ} (hr:0≤r) :
    Fits K r ↔ (⋂ n:Plane, halfplane n (shift K r n)).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,mem_iInter.mpr ?_⟩
    intro n
    let v : Plane := (if 0≤n.1 then r else -r,if 0≤n.2 then r else -r)
    have hv1 : |v.1|≤r := by dsimp [v]; split_ifs <;> simp [abs_of_nonneg hr,abs_neg]
    have hv2 : |v.2|≤r := by dsimp [v]; split_ifs <;> simp [abs_of_nonneg hr,abs_neg]
    have he : dot n v=r*(|n.1|+|n.2|) := by
      have hn (a:ℝ) : a*(if 0≤a then r else -r)=r*|a| := by
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      unfold dot; dsimp [v]
      rw [hn,hn]; ring
    have h := support_upper hc n (hx v hv1 hv2)
    rw [dot_add,he] at h
    change dot n x≤support K n-r*(|n.1|+|n.2|)
    linarith
  · rintro ⟨x,hx⟩
    refine ⟨x,fun v hv1 hv2 => mem_of_support_le hc hv hne ?_⟩
    intro n
    have h1 : n.1*v.1≤r*|n.1| := calc
      _ ≤ |n.1*v.1| := le_abs_self _
      _ = |n.1| * |v.1| := abs_mul _ _
      _ ≤ r*|n.1| := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
    have h2 : n.2*v.2≤r*|n.2| := calc
      _ ≤ |n.2*v.2| := le_abs_self _
      _ = |n.2| * |v.2| := abs_mul _ _
      _ ≤ r*|n.2| := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hv2 (abs_nonneg _)
    have HH : dot n x≤support K n-r*(|n.1|+|n.2|) := mem_iInter.mp hx n
    rw [dot_add]
    unfold dot at *
    nlinarith only [h1,h2,HH]

/-- Helly for closed convex sets with one compact finite subintersection. -/
theorem helly_of_compact_subfamily {ι:Type*} (F:ι→Set Plane) (hc:∀ i,IsClosed (F i))
    (hv:∀ i,Convex ℝ (F i)) (J:Finset ι) (hJ:IsCompact (⋂ i∈J,F i))
    (hsmall:∀ I:Finset ι,I.card≤3 → (⋂ i∈I,F i).Nonempty) : (⋂ i,F i).Nonempty := by
  classical
  have hfin (I:Finset ι) : (⋂ i∈I,F i).Nonempty := by
    apply Convex.helly_theorem' (𝕜:=ℝ) (fun i _ => hv i)
    intro M hM hcard
    apply hsmall M
    simpa [Module.finrank_prod] using hcard
  have h := hJ.inter_iInter_nonempty F hc (fun I => by
    obtain ⟨x,hx⟩ := hfin (J∪I)
    refine ⟨x,?_,?_⟩ <;> apply mem_biInter
    · intro i hi; exact mem_iInter.mp (mem_iInter.mp hx i) (Finset.mem_union.mpr (Or.inl hi))
    · intro i hi; exact mem_iInter.mp (mem_iInter.mp hx i) (Finset.mem_union.mpr (Or.inr hi)))
  exact h.mono inter_subset_right

/-- Four coordinate directions give a compact intersection of shifted halfplanes. -/
theorem compact_cardinal_halfplanes (K:Set Plane) (r:ℝ) :
    IsCompact (⋂ n∈({(1,0),(0,1),(-1,0),(0,-1)}:Finset Plane), halfplane n (shift K r n)) := by
  let a := shift K r (1,0)
  let b := shift K r (0,1)
  let c := shift K r (-1,0)
  let d := shift K r (0,-1)
  have he : (⋂ n∈({(1,0),(0,1),(-1,0),(0,-1)}:Finset Plane), halfplane n (shift K r n)) =
      Icc (-c) a ×ˢ Icc (-d) b := by
    ext x
    simp [halfplane,dot]
    change (x.1≤a ∧ x.2≤b ∧ -x.1≤c ∧ -x.2≤d) ↔ ((-c≤x.1 ∧ -d≤x.2) ∧ (x.1≤a ∧ x.2≤b))
    constructor
    · rintro ⟨h1,h2,h3,h4⟩; exact ⟨⟨by linarith,by linarith⟩,⟨h1,h2⟩⟩
    · rintro ⟨⟨h3,h4⟩,⟨h1,h2⟩⟩; exact ⟨h1,h2,by linarith,by linarith⟩
  rw [he]
  exact isCompact_Icc.prod isCompact_Icc

/-- If a square fails to fit, at most three shifted supporting halfplanes already obstruct it. -/
theorem finite_obstruction {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K) (hne:K.Nonempty) {r:ℝ} (hr:0≤r)
    (hfail:¬Fits K r) : ∃ I:Finset Plane,I.card≤3 ∧ ¬(⋂ n∈I,halfplane n (shift K r n)).Nonempty := by
  classical
  by_contra! hsmall
  exact hfail ((fits_iff hc hv hne hr).mpr
    (helly_of_compact_subfamily _ (fun n => halfplane_closed n _) (fun n => halfplane_convex n _)
      {(1,0),(0,1),(-1,0),(0,-1)} (compact_cardinal_halfplanes K r) hsmall))

/-- Pad an obstruction of at most three directions with zero normals. -/
theorem finite_obstruction_three {K:Set Plane} (hc:IsCompact K) (hv:Convex ℝ K) (hne:K.Nonempty) {r:ℝ} (hr:0≤r)
    (hfail:¬Fits K r) : ∃ n:Fin 3→Plane, ¬∃ x:Plane, ∀ i:Fin 3, dot (n i) x≤shift K r (n i) := by
  classical
  obtain ⟨I,hi,hbad⟩ := finite_obstruction hc hv hne hr hfail
  let e : I ≃ Fin I.card := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let n (i:Fin 3) : Plane := if h:i.val<I.card then (e.symm ⟨i.val,h⟩).val else 0
  refine ⟨n,?_⟩
  rintro ⟨x,hx⟩
  apply hbad
  refine ⟨x,?_⟩
  apply mem_biInter
  intro j hj
  let k := e ⟨j,hj⟩
  let i : Fin 3 := Fin.castLE hi k
  have hn : n i=j := by
    dsimp [n,i,k]
    simp [(e ⟨j,hj⟩).isLt]
  have h := hx i
  rwa [hn] at h

def WidthAtLeast (K:Set Plane) (w:ℝ) : Prop := ∀ n:Plane,
  w*Real.sqrt (n.1^2+n.2^2) ≤ support K n+support K (-n)

/-- The support-based definition of width agrees with the pair-of-points one. -/
theorem width_iff {K:Set Plane} (hc:IsCompact K) (hne:K.Nonempty) (w:ℝ) :
    WidthAtLeast K w ↔ ∀ n:Plane,∃ x∈K,∃ y∈K,w*Real.sqrt (n.1^2+n.2^2)≤dot n (x-y) := by
  have he (n x y:Plane) : dot n (x-y)=dot n x+dot (-n) y := by unfold dot; simp [Prod.fst_sub,Prod.snd_sub]; ring
  constructor
  · intro h n
    obtain ⟨x,hx,hxe⟩ := support_attained hc hne n
    obtain ⟨y,hy,hye⟩ := support_attained hc hne (-n)
    exact ⟨x,hx,y,hy,by rw [he,hxe,hye]; exact h n⟩
  · intro h n
    obtain ⟨x,hx,y,hy,hxy⟩ := h n
    rw [he] at hxy
    exact hxy.trans (add_le_add (support_upper hc n hx) (support_upper hc (-n) hy))

end LassakWidth.Helly
