module
public import problems.melzak_right_cylinder.lean.LowerFacts
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

namespace MelzakCylinder
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise BigOperators
noncomputable section

abbrev axis {n:ℕ} (i:Fin n) : E n := EuclideanSpace.basisFun (Fin n) ℝ i

@[simp] theorem axis_norm {n:ℕ} (i:Fin n) : ‖axis i‖=1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i

/-- Coordinate boxes are actual finite Minkowski sums of coordinate segments. -/
def coordCube {n:ℕ} (F:Finset (Fin n)) (t:ℝ) : Set (E n) :=
  ∑ i∈F,segment (axis i) (-t) t

def expandCube {n:ℕ} (K:Set (E n)) (F:Finset (Fin n)) (t:ℝ) : Set (E n) :=
  K+coordCube F t

theorem zero_mem_coordCube {n:ℕ} (F:Finset (Fin n)) {t:ℝ} (ht:0≤t) :
    (0:E n)∈coordCube F t := by
  unfold coordCube
  apply (Set.mem_finsetSum F _ _).mpr
  refine ⟨fun _=>0,?_,by simp⟩
  intro i hi
  exact ⟨0,⟨by linarith,ht⟩,by simp⟩

theorem subset_expandCube {n:ℕ} (K:Set (E n)) (F:Finset (Fin n)) {t:ℝ} (ht:0≤t) :
    K⊆expandCube K F t := by
  intro x hx
  simpa [expandCube] using Set.add_mem_add hx (zero_mem_coordCube F ht)

@[simp] theorem expandCube_empty {n:ℕ} (K:Set (E n)) (t:ℝ) : expandCube K ∅ t=K := by
  simp [expandCube,coordCube]

theorem expandCube_insert {n:ℕ} (K:Set (E n)) (F:Finset (Fin n)) {i:Fin n} (hi:i∉F) (t:ℝ) :
    expandCube K (insert i F) t=expandCube K F t+segment (axis i) (-t) t := by
  simp only [expandCube,coordCube,Finset.sum_insert hi]
  ac_rfl

/-- A point in the full coordinate cube has Euclidean norm at most t√n. -/
theorem coordCube_norm {n:ℕ} {t:ℝ} (ht:0≤t) {x:E n}
    (hx:x∈coordCube Finset.univ t) : ‖x‖≤t*Real.sqrt n := by
  unfold coordCube at hx
  obtain ⟨g,hg,hgx⟩:=(Set.mem_fintype_sum _ _).mp hx
  have hc : ∀i:Fin n, ∃a:ℝ,a∈Icc (-t) t ∧ a • axis i=g i := fun i=>hg i
  choose a ha he using hc
  let y : E n := WithLp.toLp 2 a
  have hy : ∑ i, a i • axis i=y := by
    exact (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr_symm y
  have hxy : x=y := by
    rw [←hgx,←hy]
    apply Finset.sum_congr rfl
    intro i hi
    exact (he i).symm
  rw [hxy]
  apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg ht (Real.sqrt_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs : ∑ i:Fin n, (y i)^2 ≤ ∑ _i:Fin n,t^2 := by
    apply Finset.sum_le_sum
    intro i hi
    change (a i)^2≤t^2
    have hh:=mul_nonneg (show 0≤a i+t by linarith [(ha i).1]) (show 0≤t-a i by linarith [(ha i).2])
    nlinarith
  calc
    _ ≤ _ := hs
    _ = (n:ℝ)*t^2 := by simp [nsmul_eq_mul]
    _ = (t*Real.sqrt n)^2 := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Convexity turns the inball and cube inclusion into a homothetic inclusion. -/
theorem full_expand_subset {n:ℕ} {K:Set (E n)} (hconv:Convex ℝ K)
    (hball:Metric.closedBall 0 1⊆K) {t:ℝ} (ht:0<t) (hn:0<n) :
    expandCube K Finset.univ t⊆homothety K 0 (1+t*Real.sqrt n) := by
  let c:ℝ:=t*Real.sqrt n
  have hc : 0<c := mul_pos ht (Real.sqrt_pos.2 (by exact_mod_cast hn))
  intro x hx
  obtain ⟨z,hz,w,hw,rfl⟩:=Set.mem_add.mp hx
  have hwc : ‖w‖≤c := coordCube_norm ht.le hw
  have hnorm : ‖c⁻¹ • w‖≤1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      _ ≤ c⁻¹*c := mul_le_mul_of_nonneg_left hwc (inv_nonneg.mpr hc.le)
      _=1 := inv_mul_cancel₀ hc.ne'
  have hwK : c⁻¹ • w∈K := hball (by simpa [Metric.mem_closedBall,dist_zero_right] using hnorm)
  have hc1 : 0<1+c := by linarith
  let a:ℝ:=1/(1+c)
  let b:ℝ:=c/(1+c)
  have ha:0≤a:=by dsimp[a]; positivity
  have hb:0≤b:=by dsimp[b]; positivity
  have hab:a+b=1:=by dsimp[a,b]; field_simp [hc1.ne']
  have hy:=hconv hz hwK ha hb hab
  refine ⟨a • z+b • (c⁻¹ • w),hy,?_⟩
  change 0+(1+c) • (a • z+b • (c⁻¹ • w))=z+w
  simp only [zero_add,smul_add,smul_smul]
  have h1:(1+c)*a=1:=by dsimp[a]; field_simp [hc1.ne']
  have h2:(1+c)*(b*c⁻¹)=1:=by dsimp[b]; field_simp [hc.ne',hc1.ne']
  rw [h1,h2,one_smul,one_smul]

/-- Every added segment contributes at least the original projection area. -/
theorem expandCube_volume {n:ℕ} (Fct:LowerFacts n) {K:Set (E n)} (hK:Body K)
    {t:ℝ} (ht:0≤t) (F:Finset (Fin n)) :
    Body (expandCube K F t) ∧ vol K+2*t*(∑ i∈F,projectionArea K (axis i))≤ vol (expandCube K F t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [hK]
  | @insert i F hi ih =>
    rw [expandCube_insert K F hi t,Finset.sum_insert hi]
    refine ⟨Fct.seg_body _ _ _ ih.1 (axis_norm i) ht,?_⟩
    rw [Fct.seg_vol _ _ _ ih.1 (axis_norm i) ht]
    have hm:=Fct.proj_mono (expandCube K F t) K (axis i) ih.1 hK (subset_expandCube K F ht)
    have hmul:=mul_le_mul_of_nonneg_left hm (show 0≤2*t by positivity)
    linarith [ih.2]

/-- A unit inball yields a coordinate projection no larger than √n times volume.
A finite choice t=1/(n√n) avoids any differentiation of volumes. -/
theorem coordinate_small_projection {n:ℕ} (Fct:LowerFacts n) (hn:2≤n)
    {K:Set (E n)} (hK:Body K) (hIso:CenteredSecondMoment K 1) :
    ∃ i:Fin n,projectionArea K (axis i)≤Real.sqrt n*vol K := by
  let N:ℝ:=n
  have hN:0<N:=by dsimp[N]; exact_mod_cast (show 0<n by omega)
  have hS:0<Real.sqrt N:=Real.sqrt_pos.2 hN
  let t:ℝ:=1/(N*Real.sqrt N)
  have ht:0<t:=by dsimp[t]; positivity
  have hts:t*Real.sqrt N=1/N:=by dsimp[t]; field_simp [hN.ne',hS.ne']
  have hP : (1+1/N)^n≤3 := by
    have h0:0≤1+1/N:=by positivity
    have h1:1+1/N≤Real.exp (1/N):=by simpa [add_comm] using Real.add_one_le_exp (1/N)
    have hp:=pow_le_pow_left₀ h0 h1 n
    rw [←Real.exp_nat_mul,show (n:ℝ)*(1/N)=1 by change N*(1/N)=1; field_simp [hN.ne']] at hp
    exact hp.trans Real.exp_one_lt_three.le
  let Q:=expandCube K Finset.univ t
  let S:ℝ:=∑ i:Fin n,projectionArea K (axis i)
  have hQ:=expandCube_volume Fct hK ht.le (Finset.univ:Finset (Fin n))
  have hsub := full_expand_subset hK.2.1 (Fct.inball K hK hIso) ht (show 0<n by omega)
  have hcomp := Fct.homothety_compact K 0 (1+t*Real.sqrt N) hK.1
  have huv:=Fct.vol_mono_compact Q (homothety K 0 (1+t*Real.sqrt N)) hQ.1.1 hcomp hsub
  rw [Fct.homothety_vol K _ hK.1 (by positivity),hts] at huv
  have hV:=Fct.vol_pos K hK
  have hu:vol Q≤3*vol K := huv.trans (mul_le_mul_of_nonneg_right hP hV.le)
  have hl:vol K+2*t*S≤vol Q:=hQ.2
  have hl' : t*S≤vol K := by linarith
  have hh : S/(N*Real.sqrt N)≤vol K := by
    simpa [t,div_eq_mul_inv,mul_comm] using hl'
  have hs : S≤N*(Real.sqrt N*vol K) := by
    have h:= (div_le_iff₀ (mul_pos hN hS)).mp hh
    simpa [mul_assoc,mul_comm,mul_left_comm] using h
  by_contra hn'
  have ha : ∀i:Fin n,Real.sqrt N*vol K<projectionArea K (axis i) :=
    fun i=>lt_of_not_ge (fun hi=>hn' ⟨i,hi⟩)
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hbad : (∑ _i:Fin n,Real.sqrt N*vol K)<S :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>ha i)
  have he : (∑ _i:Fin n,Real.sqrt N*vol K)=N*(Real.sqrt N*vol K):=by simp[N,nsmul_eq_mul]
  rw[he] at hbad
  exact (not_lt_of_ge hs) hbad

end
end MelzakCylinder
