module
public import problems.melzak_right_cylinder.lean.Frame
public import problems.melzak_right_cylinder.lean.Simplex
public import problems.melzak_right_cylinder.lean.MeasureBasic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
@[expose] public section

namespace MelzakCylinder

open MeasureTheory Set Finset
open scoped RealInnerProductSpace Pointwise Interval

noncomputable section

variable {n : ℕ}

def bary (f : FlatFrame n) (i : Fin (n+1)) (x : E n) : ℝ :=
  (1-inner ℝ (f.ν i) x)/((n+1:ℕ):ℝ)

def vertex (f : FlatFrame n) (i : Fin (n+1)) : E n := (-(n:ℝ)) • f.ν i

theorem bary_sum (f : FlatFrame n) (x : E n) : ∑ i, bary f i x = 1 := by
  have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [bary, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,mul_one,
    simplex_sum_inner f.ν f.sum_zero,sub_zero,div_self hN]

theorem bary_mem_simplex (f : FlatFrame n) (x : E n) :
    x∈simplex f.ν ↔ ∀ i, 0≤bary f i x := by
  have hN : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  constructor
  · intro hx i
    exact div_nonneg (sub_nonneg.mpr (hx i)) hN.le
  · intro hx i
    have h := (le_div_iff₀ hN).mp (hx i)
    exact sub_nonneg.mp (by simpa using h)

theorem bary_le_one (f : FlatFrame n) {x : E n} (hx : x∈simplex f.ν)
    (i : Fin (n+1)) : bary f i x ≤ 1 := by
  rw [← bary_sum f x]
  exact Finset.single_le_sum (fun j (_ : j∈Finset.univ) =>
    (bary_mem_simplex f x).mp hx j) (Finset.mem_univ i)

theorem bary_vertex (f : FlatFrame n) (hn : 0<n) (i j : Fin (n+1)) :
    bary f j (vertex f i) = if j=i then 1 else 0 := by
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [bary,vertex,real_inner_smul_right,f.inner_eq]
  split_ifs with h
  · push_cast
    field_simp
    ring
  · field_simp
    ring

theorem bary_affine (f : FlatFrame n) (i : Fin (n+1)) (x y : E n) (t : ℝ) :
    bary f i (t • x+(1-t) • y)=t*bary f i x+(1-t)*bary f i y := by
  unfold bary
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem bary_injective (f : FlatFrame n) (hn : 0<n) {x y : E n}
    (h : ∀ i,bary f i x=bary f i y) : x=y := by
  have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  apply sub_eq_zero.mp
  apply simplex_normals_separate hn f.ν f.reconstruct
  intro i
  have hi := h i
  unfold bary at hi
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  field_simp [hN] at hi
  linarith

theorem simplex_cap {n : ℕ} (f : FlatFrame n) (hn : 0<n) (i : Fin (n+1))
    {t : ℝ} (ht₀ : 0≤t) (ht₁ : t≤1) :
    simplex f.ν ∩ {x | t≤bary f i x} =
      homothety (simplex f.ν) (t • vertex f i) (1-t) := by
  classical
  ext x
  constructor
  · rintro ⟨hx,hxt⟩
    change t≤bary f i x at hxt
    rcases eq_or_lt_of_le ht₁ with heq|hpos
    · have hxi : bary f i x=1 := le_antisymm (bary_le_one f hx i) (heq ▸ hxt)
      have hothers (j : Fin (n+1)) (hj : j≠i) : bary f j x=0 := by
        have hsumErase : ∑ j ∈ Finset.univ.erase i,bary f j x=0 := by
          have hh:=Finset.sum_erase_add Finset.univ (fun j => bary f j x) (Finset.mem_univ i)
          rw [bary_sum,hxi] at hh
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => (bary_mem_simplex f x).mp hx k)).mp hsumErase j
            (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
      have hxv : x=vertex f i := by
        apply bary_injective f hn
        intro j
        rw [bary_vertex f hn]
        by_cases hj : j=i
        · simp [hj,hxi]
        · simp [hj,hothers j hj]
      exact ⟨0,simplex_zero_mem f.ν,by simp [heq,hxv]⟩
    · let y : E n := (1-t)⁻¹ • (x-t • vertex f i)
      have hs : 0<1-t := sub_pos.mpr hpos
      have hxy : t • vertex f i+(1-t) • y=x := by
        dsimp only [y]
        rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
        abel
      refine ⟨y,?_,hxy⟩
      apply (bary_mem_simplex f y).mpr
      intro j
      have h := bary_affine f j (vertex f i) y t
      rw [hxy,bary_vertex f hn] at h
      by_cases hj : j=i
      · simp only [hj,ite_true,mul_one] at h
        have hnprod : 0≤(1-t)*bary f i y := by linarith
        exact hj.symm ▸ nonneg_of_mul_nonneg_right hnprod hs
      · simp [hj] at h
        have hnon := (bary_mem_simplex f x).mp hx j
        have hnprod : 0≤(1-t)*bary f j y := by linarith
        exact nonneg_of_mul_nonneg_right hnprod hs
  · rintro ⟨y,hy,rfl⟩
    constructor
    · apply (bary_mem_simplex f _).mpr
      intro j
      rw [bary_affine,bary_vertex f hn]
      have hnon := (bary_mem_simplex f y).mp hy j
      exact add_nonneg (mul_nonneg ht₀ (by split_ifs <;> norm_num))
        (mul_nonneg (sub_nonneg.mpr ht₁) hnon)
    · change t≤bary f i (t • vertex f i+(1-t) • y)
      rw [bary_affine,bary_vertex f hn]
      simp only [eq_self,ite_true,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht₁)
        ((bary_mem_simplex f y).mp hy i))

theorem simplex_body_frame (f : FlatFrame n) (hn : 0<n) : Body (simplex f.ν) :=
  simplex_body hn f.ν f.norm_one f.sum_zero (by simpa only [neg_div] using f.inner_eq) f.reconstruct

theorem bary_cont (f : FlatFrame n) (i : Fin (n+1)) : Continuous (bary f i) := by
  unfold bary
  fun_prop

theorem cap_volume (f : FlatFrame n) (hn : 0<n) (i : Fin (n+1)) {t : ℝ}
    (ht₀ : 0≤t) (ht₁ : t≤1) :
    (volume.restrict (simplex f.ν)).real {x | t≤bary f i x} =
      (1-t)^n * vol (simplex f.ν) := by
  rw [measureReal_restrict_apply (measurableSet_le continuous_const.measurable (bary_cont f i).measurable),
    Set.inter_comm, ← vol, simplex_cap f hn i ht₀ ht₁,
    homothety_vol _ _ _ (sub_nonneg.mpr ht₁)]

theorem pow_tail_one (n : ℕ) :
    (∫ t in (0:ℝ)..1,(1-t)^n)=1/((n:ℝ)+1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x^n),
    sub_self,sub_zero,integral_pow]
  simp

theorem pow_tail_two (n : ℕ) :
    (∫ t in (0:ℝ)..1,(1-Real.sqrt t)^n)=2/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0:ℝ)) (b := 1) (f := fun t : ℝ => t^2) (f' := fun t => 2*t)
    (g := fun t => (1-Real.sqrt t)^n)
    (fun t _ => by convert hasDerivAt_pow 2 t using 1; simp)
    (by fun_prop) (by fun_prop)
  simp only [zero_pow (by decide : 2≠0),one_pow] at hsub
  rw [← hsub]
  have hcongr : (∫ t in (0:ℝ)..1,((1-Real.sqrt (t^2))^n)*(2*t)) =
      ∫ t in (0:ℝ)..1, (1-t)^n*(2*t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    change (1-Real.sqrt (t^2))^n*(2*t)=(1-t)^n*(2*t)
    rw [Real.sqrt_sq ht.1]
  change (∫ t in (0:ℝ)..1, (1-Real.sqrt (t^2))^n*(2*t)) = _
  rw [hcongr]
  have hfun : (fun t : ℝ => (1-t)^n*(2*t)) =
      fun t => 2*((1-t)^n-(1-t)^(n+1)) := by
    funext t
    rw [pow_succ]
    ring
  rw [hfun,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    pow_tail_one,pow_tail_one]
  push_cast
  field_simp
  ring

theorem bary_first (f : FlatFrame n) (hn : 0<n) (i : Fin (n+1)) :
    (∫ x in simplex f.ν,bary f i x ∂volume) = vol (simplex f.ν)/((n:ℝ)+1) := by
  let S := simplex f.ν
  have hS := simplex_body_frame f hn
  have hm : IntegrableOn (bary f i) S volume :=
    (bary_cont f i).continuousOn.integrableOn_compact hS.1
  have hnn : 0≤ᵐ[volume.restrict S] bary f i := by
    filter_upwards [self_mem_ae_restrict hS.1.isClosed.measurableSet] with x hx
    exact (bary_mem_simplex f x).mp hx i
  have hle : bary f i ≤ᵐ[volume.restrict S] fun _=>1 := by
    filter_upwards [self_mem_ae_restrict hS.1.isClosed.measurableSet] with x hx
    exact bary_le_one f hx i
  rw [Integrable.integral_eq_integral_Ioc_meas_le hm hnn hle]
  have he : (∫ t in Ioc (0:ℝ) 1,(volume.restrict S).real {x | t≤bary f i x}) =
      ∫ t in Ioc (0:ℝ) 1,(1-t)^n * vol S := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact cap_volume f hn i ht.1.le ht.2
  rw [he, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const,pow_tail_one]
  ring

theorem bary_second (f : FlatFrame n) (hn : 0<n) (i : Fin (n+1)) :
    (∫ x in simplex f.ν,(bary f i x)^2 ∂volume) =
      2*vol (simplex f.ν)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  let S := simplex f.ν
  let z := fun x => (bary f i x)^2
  have hS := simplex_body_frame f hn
  have hm : IntegrableOn z S volume :=
    ((bary_cont f i).pow 2).continuousOn.integrableOn_compact hS.1
  have hnn : 0≤ᵐ[volume.restrict S] z := Filter.Eventually.of_forall fun _=>sq_nonneg _
  have hle : z ≤ᵐ[volume.restrict S] fun _=>1 := by
    filter_upwards [self_mem_ae_restrict hS.1.isClosed.measurableSet] with x hx
    have h₀ := (bary_mem_simplex f x).mp hx i
    have h₁ := bary_le_one f hx i
    change (bary f i x)^2≤1
    nlinarith
  change (∫ x in S,z x ∂volume)=_
  rw [Integrable.integral_eq_integral_Ioc_meas_le hm hnn hle]
  have he : (∫ t in Ioc (0:ℝ) 1,(volume.restrict S).real {x | t≤z x}) =
      ∫ t in Ioc (0:ℝ) 1,(1-Real.sqrt t)^n*vol S := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hsqrt₀ := Real.sqrt_nonneg t
    have hsqrt₁ : Real.sqrt t≤1 := (Real.sqrt_le_one).2 ht.2
    have hset : S∩{x | t≤z x}=S∩{x | Real.sqrt t≤bary f i x} := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,z]
      constructor
      · rintro ⟨hx,hxt⟩
        have hb := (bary_mem_simplex f x).mp hx i
        exact ⟨hx,(Real.sqrt_le_iff).2 ⟨hb,hxt⟩⟩
      · rintro ⟨hx,hxt⟩
        exact ⟨hx,(Real.sqrt_le_iff.mp hxt).2⟩
    change (volume.restrict S).real {x | t≤z x}=(1-Real.sqrt t)^n*vol S
    have hz : Measurable z := ((bary_cont f i).pow 2).measurable
    rw [measureReal_restrict_apply (measurableSet_le continuous_const.measurable hz),
      Set.inter_comm,hset,Set.inter_comm,← measureReal_restrict_apply
        (measurableSet_le continuous_const.measurable (bary_cont f i).measurable)]
    exact cap_volume f hn i hsqrt₀ hsqrt₁
  rw [he,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_mul_const,pow_tail_two]
  ring

/-- Facet permutations are realized by actual orthogonal reflections. -/
def swapReflect (f : FlatFrame n) (j k : Fin (n+1)) : E n ≃ₗᵢ[ℝ] E n :=
  (ℝ ∙ (f.ν j-f.ν k))ᗮ.reflection

theorem swapReflect_normals (f : FlatFrame n) (j k i : Fin (n+1)) :
    swapReflect f j k (f.ν i) = f.ν (Equiv.swap j k i) := by
  classical
  by_cases hij : i=j
  · subst i
    rw [Equiv.swap_apply_left]
    exact Submodule.reflection_sub (by rw [f.norm_one,f.norm_one])
  by_cases hik : i=k
  · subst i
    rw [Equiv.swap_apply_right]
    have h : swapReflect f j k (f.ν j) = f.ν k :=
      Submodule.reflection_sub (by rw [f.norm_one,f.norm_one])
    rw [← h,swapReflect,Submodule.reflection_reflection]
  rw [Equiv.swap_apply_of_ne_of_ne hij hik]
  unfold swapReflect
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,f.inner_eq,f.inner_eq]
  have hji : j≠i := Ne.symm hij
  have hki : k≠i := Ne.symm hik
  simp [hji,hki]

theorem swapReflect_bary (f : FlatFrame n) (j k i : Fin (n+1)) (x : E n) :
    bary f i (swapReflect f j k x) = bary f (Equiv.swap j k i) x := by
  classical
  have h : inner ℝ (f.ν i) (swapReflect f j k x) =
      inner ℝ (swapReflect f j k (f.ν i)) x := by
    calc
      _ = inner ℝ (swapReflect f j k (swapReflect f j k (f.ν i)))
        (swapReflect f j k x) := by simp [swapReflect]
      _ = _ := (swapReflect f j k).inner_map_map _ _
  unfold bary
  rw [h,swapReflect_normals]

theorem swapReflect_preimage (f : FlatFrame n) (j k : Fin (n+1)) :
    (swapReflect f j k) ⁻¹' simplex f.ν = simplex f.ν := by
  classical
  ext x
  change swapReflect f j k x∈simplex f.ν ↔ x∈simplex f.ν
  rw [bary_mem_simplex,bary_mem_simplex]
  simp only [swapReflect_bary]
  constructor
  · intro hx i
    simpa [Equiv.swap_apply_self] using hx (Equiv.swap j k i)
  · intro hx i
    exact hx _

theorem bary_cross_integral_equal (f : FlatFrame n) {i j k : Fin (n+1)}
    (hij : i≠j) (hik : i≠k) :
    (∫ x in simplex f.ν,bary f i x*bary f j x ∂volume) =
      ∫ x in simplex f.ν,bary f i x*bary f k x ∂volume := by
  classical
  let R := swapReflect f j k
  have h := R.measurePreserving.setIntegral_preimage_emb R.toMeasurableEquiv.measurableEmbedding
    (fun x => bary f i x*bary f j x) (simplex f.ν)
  change (∫ x in R ⁻¹' simplex f.ν,bary f i (R x)*bary f j (R x) ∂volume)=_ at h
  rw [show R ⁻¹' simplex f.ν=simplex f.ν by exact swapReflect_preimage f j k] at h
  simp only [R,swapReflect_bary,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hij hik] at h
  exact h.symm

theorem bary_cross (f : FlatFrame n) (hn : 0<n) {i j : Fin (n+1)} (hij : i≠j) :
    (∫ x in simplex f.ν,bary f i x*bary f j x ∂volume) =
      vol (simplex f.ν)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  classical
  let S := simplex f.ν
  let c (k : Fin (n+1)) := ∫ x in S,bary f i x*bary f k x ∂volume
  have hS := simplex_body_frame f hn
  have hc : ∀ k,IntegrableOn (fun x => bary f i x*bary f k x) S volume :=
    fun k => ((bary_cont f i).mul (bary_cont f k)).continuousOn.integrableOn_compact hS.1
  have hsum : ∑ k,c k = ∫ x in S,bary f i x ∂volume := by
    unfold c
    rw [← integral_finsetSum Finset.univ (fun k _ => hc k)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← Finset.mul_sum,bary_sum,mul_one]
  have hdiag : c i = 2*vol S/(((n:ℝ)+1)*((n:ℝ)+2)) := by
    simp only [c,← pow_two]
    exact bary_second f hn i
  have hoff : ∑ k ∈ Finset.univ.erase i,c k = (n:ℝ)*c j := by
    calc
      _ = ∑ k ∈ Finset.univ.erase i,c j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact bary_cross_integral_equal f (Ne.symm (Finset.mem_erase.mp hk).1) hij
      _ = _ := by simp
  rw [← Finset.sum_erase_add Finset.univ c (Finset.mem_univ i),hoff,hdiag,bary_first f hn i] at hsum
  have hnR : (n:ℝ) ≠ 0 := by positivity
  change c j=_
  field_simp at hsum ⊢
  change (n:ℝ)*c j*((n:ℝ)+1)*((n:ℝ)+2)+2*vol S=((n:ℝ)+2)*vol S at hsum
  change c j*((n:ℝ)+1)*((n:ℝ)+2)=vol S
  apply mul_left_cancel₀ hnR
  nlinarith

theorem bary_pair (f : FlatFrame n) (hn : 0<n) (i j : Fin (n+1)) :
    (∫ x in simplex f.ν,bary f i x*bary f j x ∂volume) =
      (if i=j then 2 else 1)*vol (simplex f.ν)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  classical
  by_cases hij : i=j
  · subst j
    simp only [eq_self,ite_true,← pow_two]
    exact bary_second f hn i
  · simpa [hij] using bary_cross f hn hij

theorem bary_reconstruct (f : FlatFrame n) (hn : 0<n) (x : E n) :
    ∑ i,bary f i x • vertex f i = x := by
  have hnR : (n:ℝ) ≠ 0 := by positivity
  have hN : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ i, ((-(n:ℝ))/((n+1:ℕ):ℝ)) •
          (f.ν i - inner ℝ (f.ν i) x • f.ν i) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp only [bary,vertex,smul_sub,smul_smul,← sub_smul]
            congr 1
            ring
    _ = ((-(n:ℝ))/((n+1:ℕ):ℝ)) • (∑ i,f.ν i - ∑ i,inner ℝ (f.ν i) x • f.ν i) := by
          rw [← Finset.sum_sub_distrib,Finset.smul_sum]
    _ = x := by
          rw [f.sum_zero,f.reconstruct,zero_sub,smul_neg,smul_smul]
          have he : (-(n:ℝ))/((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)/(n:ℝ))=-1 := by
            field_simp
          rw [he,neg_one_smul,neg_neg]

/-- First and second central directional moments of the actual regular simplex.
No simplex moment formula is assumed. -/
theorem simplex_centered_second_moment (f : FlatFrame n) (hn : 0<n) :
    CenteredSecondMoment (simplex f.ν) ((n:ℝ)/((n:ℝ)+2)) := by
  classical
  intro u hu
  let S := simplex f.ν
  let d (i : Fin (n+1)) := inner ℝ u (vertex f i)
  let c := vol S/(((n:ℝ)+1)*((n:ℝ)+2))
  have hS := simplex_body_frame f hn
  have hnR : (n:ℝ)≠0 := by positivity
  have hd : ∑ i,d i=0 := by
    simp only [d,vertex,real_inner_smul_right,← Finset.mul_sum,← inner_sum,f.sum_zero,inner_zero_right,mul_zero]
  have hdsq : ∑ i,d i^2=(n:ℝ)*((n:ℝ)+1) := by
    have hh := congrArg (inner ℝ u) (f.reconstruct u)
    simp only [inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hh
    have he : ∑ i,(inner ℝ u (f.ν i))^2 = (((n+1:ℕ):ℝ)/(n:ℝ)) := by
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm (f.ν i) u,pow_two]
    calc
      _ = (n:ℝ)^2*∑ i,(inner ℝ u (f.ν i))^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [d,vertex,real_inner_smul_right]
        ring
      _ = _ := by rw [he]; push_cast; field_simp
  have hrep (x : E n) : inner ℝ u x = ∑ i,d i*bary f i x := by
    calc
      _ = inner ℝ u (∑ i,bary f i x • vertex f i) := by rw [bary_reconstruct f hn]
      _ = _ := by
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [real_inner_smul_right,mul_comm]
  have hint (i : Fin (n+1)) : IntegrableOn (fun x => d i*bary f i x) S volume :=
    (continuous_const.mul (bary_cont f i)).continuousOn.integrableOn_compact hS.1
  have hint₂ (i j : Fin (n+1)) :
      IntegrableOn (fun x => (d i*d j)*(bary f i x*bary f j x)) S volume :=
    (continuous_const.mul ((bary_cont f i).mul (bary_cont f j))).continuousOn.integrableOn_compact hS.1
  constructor
  · simp_rw [hrep]
    rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
    calc
      _ = ∑ i,d i*(vol S/((n:ℝ)+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul,bary_first f hn]
      _ = 0 := by rw [← Finset.sum_mul,hd,zero_mul]
  · have hrep₂ (x : E n) : (inner ℝ u x)^2 =
        ∑ i,∑ j,(d i*d j)*(bary f i x*bary f j x) := by
      rw [hrep,pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hrep₂]
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hint₂ i j))]
    have hsum : (∑ i, ∫ x in S,∑ j,(d i*d j)*(bary f i x*bary f j x) ∂volume) =
        ∑ i,∑ j,d i*d j*((if i=j then 2 else 1)*vol S/(((n:ℝ)+1)*((n:ℝ)+2))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum Finset.univ (fun j _ => hint₂ i j)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul,bary_pair f hn]
    rw [hsum]
    have hterm (i j : Fin (n+1)) :
        d i*d j*((if i=j then 2 else 1)*vol S/(((n:ℝ)+1)*((n:ℝ)+2))) =
          c*(d i*d j + if i=j then d i*d j else 0) := by
      by_cases hij : i=j <;> simp [hij,c] <;> ring
    simp_rw [hterm]
    calc
      _ = c*(∑ i,d i*d i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.mul_sum,Finset.sum_add_distrib, ← Finset.mul_sum,hd,mul_zero]
        simp
      _ = _ := by
        simp_rw [← pow_two]
        rw [hdsq]
        dsimp [c]
        field_simp
        ring

end
end MelzakCylinder
