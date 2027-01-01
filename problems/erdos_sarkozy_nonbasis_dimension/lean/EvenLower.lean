module
public import problems.erdos_sarkozy_nonbasis_dimension.lean.Definitions
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Countable

@[expose] public section
namespace NonbasisDimension

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal

def fourDigits (d : ℕ → Fin 2) (j : ℕ) : Fin 4 :=
  ⟨2*(d j).val, by omega⟩

def fourEncode (d : ℕ → Fin 2) : ℝ := Real.ofDigits (fourDigits d)

def evenCantor : Set ℝ := Set.range fourEncode

theorem four_term_diff {d e : ℕ → Fin 2} {j : ℕ} (h : d j ≠ e j) :
    |Real.ofDigitsTerm (fourDigits d) j - Real.ofDigitsTerm (fourDigits e) j| =
      2 * ((4:ℝ)^(j+1))⁻¹ := by
  have hn : (d j).val ≠ (e j).val := fun hh => h (Fin.ext hh)
  have hc : ((d j).val=0 ∧ (e j).val=1) ∨ ((d j).val=1 ∧ (e j).val=0) := by
    have := (d j).isLt
    have := (e j).isLt
    omega
  unfold Real.ofDigitsTerm fourDigits
  rcases hc with ⟨hd,he⟩ | ⟨hd,he⟩
  · simp [hd,he,abs_mul,abs_of_nonneg (show 0≤((4:ℝ)^(j+1))⁻¹ by positivity)]
  · simp [hd,he,abs_mul,abs_of_nonneg (show 0≤((4:ℝ)^(j+1))⁻¹ by positivity)]

/-- The gap at the first differing base-four digit dominates the remaining tail. -/
theorem four_gap {d e : ℕ → Fin 2} {j : ℕ} (hp : ∀ i<j, d i=e i) (h : d j≠e j) :
    ((4:ℝ)^(j+1))⁻¹ ≤ |fourEncode d-fourEncode e| := by
  let a := Real.ofDigitsTerm (fourDigits d) j - Real.ofDigitsTerm (fourDigits e) j
  let b := ((4:ℝ)^(j+1))⁻¹ *
    (Real.ofDigits (fun i=>fourDigits d (i+(j+1))) -
     Real.ofDigits (fun i=>fourDigits e (i+(j+1))))
  have hsum : ∑ i ∈ Finset.range j, Real.ofDigitsTerm (fourDigits d) i =
      ∑ i ∈ Finset.range j, Real.ofDigitsTerm (fourDigits e) i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [fourDigits,Real.ofDigitsTerm,hp i (Finset.mem_range.mp hi)]
  have he : fourEncode d-fourEncode e = a+b := by
    unfold fourEncode
    rw [Real.ofDigits_eq_sum_add_ofDigits (fourDigits d) (j+1),
      Real.ofDigits_eq_sum_add_ofDigits (fourDigits e) (j+1),
      Finset.sum_range_succ,Finset.sum_range_succ,hsum]
    dsimp [a,b]
    ring
  have ha : |a|=2*((4:ℝ)^(j+1))⁻¹ := four_term_diff h
  have hb : |b|≤((4:ℝ)^(j+1))⁻¹ := by
    dsimp [b]
    rw [abs_mul,abs_of_nonneg (by positivity)]
    apply mul_le_of_le_one_right (by positivity)
    simpa using abs_sub_le_of_le_of_le (Real.ofDigits_nonneg (fun i=>fourDigits d (i+(j+1))))
      (Real.ofDigits_le_one _) (Real.ofDigits_nonneg (fun i=>fourDigits e (i+(j+1))))
      (Real.ofDigits_le_one _)
  have htri : |a| ≤ |a+b|+|b| := by
    calc
      |a|=|(a+b)-b| := by ring_nf
      _≤_ := abs_sub _ _
  rw [he]
  linarith

theorem fourEncode_injective : Function.Injective fourEncode := by
  intro d e h
  by_contra hn
  have hex : ∃ j, d j≠e j := by
    by_contra hno
    push Not at hno
    exact hn (funext hno)
  let j := Nat.find hex
  have hp : ∀ i<j,d i=e i := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi hne
  have hg := four_gap hp (Nat.find_spec hex)
  rw [h,sub_self,abs_zero] at hg
  exact (not_le_of_gt (by positivity : 0<((4:ℝ)^(j+1))⁻¹)) hg

def binaryDecode (x : ℝ) : ℝ := Real.ofDigits (Function.invFun fourEncode x)

theorem binaryDecode_four (d : ℕ→Fin 2) :
    binaryDecode (fourEncode d) = Real.ofDigits d := by
  unfold binaryDecode
  rw [Function.leftInverse_invFun fourEncode_injective d]

theorem binaryDecode_holder : HolderOnWith 2 (1/2) binaryDecode evenCantor := by
  rintro a ⟨d,rfl⟩ b ⟨e,rfl⟩
  by_cases he : d=e
  · subst e
    simp
  have hex : ∃ j,d j≠e j := by
    by_contra hno
    push Not at hno
    exact he (funext hno)
  let j := Nat.find hex
  have hp : ∀ i<j,d i=e i := by
    intro i hi
    by_contra hne
    exact Nat.find_min hex hi hne
  have hg := four_gap hp (Nat.find_spec hex)
  have hb := Real.abs_ofDigits_sub_ofDigits_le (b:=2) hp
  have hsq : Real.sqrt (((4:ℝ)^(j+1))⁻¹) = ((2:ℝ)^(j+1))⁻¹ := by
    have hh : ((4:ℝ)^(j+1))⁻¹ = (((2:ℝ)^(j+1))⁻¹)^2 := by
      rw [show (4:ℝ) = (2:ℝ)^2 by norm_num, ← pow_mul, Nat.mul_comm 2 (j+1), pow_mul, inv_pow]
    rw [hh, Real.sqrt_sq (by positivity)]
  have hh : |binaryDecode (fourEncode d)-binaryDecode (fourEncode e)| ≤
      2*Real.sqrt |fourEncode d-fourEncode e| := by
    rw [binaryDecode_four,binaryDecode_four]
    calc
      _ ≤ ((2:ℝ)^j)⁻¹ := hb
      _ = 2*Real.sqrt (((4:ℝ)^(j+1))⁻¹) := by
        rw [hsq,pow_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) (by norm_num)
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq]
  change ENNReal.ofReal |binaryDecode (fourEncode d)-binaryDecode (fourEncode e)| ≤
    (2:ℝ≥0∞) * (ENNReal.ofReal |fourEncode d-fourEncode e|) ^ (1/2:ℝ)
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : 0≤(1/2:ℝ)), ← Real.sqrt_eq_rpow]
  simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] using ENNReal.ofReal_le_ofReal hh

theorem interval_image_subset : Icc (0:ℝ) 1 ⊆ binaryDecode '' evenCantor := by
  intro x hx
  obtain ⟨d,hd,he⟩ := Real.ofDigits_SurjOn (b:=2) (by decide) hx
  exact ⟨fourEncode d, ⟨d,rfl⟩, (binaryDecode_four d).trans he⟩

theorem evenCantor_dim_lower : (1/2:ℝ≥0∞) ≤ dimH evenCantor := by
  have hdim : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]
      exact ⟨1/2, by norm_num⟩
  have hi := dimH_mono interval_image_subset
  rw [hdim] at hi
  have hh := hi.trans (binaryDecode_holder.dimH_image_le (by norm_num))
  rw [ENNReal.le_div_iff_mul_le] at hh
  · simpa using hh
  · left; norm_num
  · left; norm_num

def evenSupport (d : ℕ→Fin 2) : Set ℕ := {n | ∃ j,n=2*j ∧ d j=1}

theorem evenSupport_even {d : ℕ→Fin 2} {n : ℕ} (hn : n∈evenSupport d) : Even n := by
  obtain ⟨j,rfl,hj⟩ := hn
  exact ⟨j,by omega⟩

theorem encode_evenSupport (d : ℕ→Fin 2) : encode (evenSupport d) = fourEncode d := by
  unfold encode fourEncode Real.ofDigits
  let f := Real.ofDigitsTerm (fun n => if n∈evenSupport d then (1:Fin 2) else 0)
  have hf : Summable f := Real.summable_ofDigitsTerm
  have he : Summable (fun n => f (2*n)) := hf.comp_injective (fun a b h=>by omega)
  have ho : Summable (fun n => f (2*n+1)) := hf.comp_injective (fun a b h=>by omega)
  change ∑' n,f n = _
  rw [← tsum_even_add_odd he ho]
  have hzero : (fun n => f (2*n+1)) = fun _=>0 := by
    funext n
    have hno : 2*n+1∉evenSupport d := by
      rintro ⟨j,hj,_⟩
      omega
    simp [f,Real.ofDigitsTerm,hno]
  rw [hzero,tsum_zero,add_zero]
  congr 1
  funext n
  have hmem : 2*n∈evenSupport d ↔ d n=1 := by
    constructor
    · rintro ⟨j,hj,h⟩
      have : n=j := by omega
      simpa [this] using h
    · exact fun h => ⟨n,rfl,h⟩
  have hpow : ((2:ℝ)^(2*n+1))⁻¹=2*((4:ℝ)^(n+1))⁻¹ := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,← pow_mul]
    rw [show 2*(n+1)=2*n+1+1 by omega,pow_succ (2:ℝ) (2*n+1)]
    field_simp
  have hd : d n=0 ∨ d n=1 := by
    rcases (d n).isLt with h
    exact (by omega : (d n).val=0∨(d n).val=1).imp Fin.ext Fin.ext
  rcases hd with hd|hd
  · simp [f,Real.ofDigitsTerm,fourDigits,hmem,hd]
  · simp [f,Real.ofDigitsTerm,fourDigits,hmem,hd,hpow]

theorem evenSupport_nonbasis (d : ℕ→Fin 2) (k : ℕ) :
    ¬ IsAsymptoticBasis (evenSupport d) k := by
  rintro ⟨N,hN⟩
  obtain ⟨l,hl,hm,hs⟩ := hN (2*N+1) (by omega)
  have hsum : ∀ l : List ℕ, (∀ x∈l,x∈evenSupport d) → Even l.sum := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro hu
      rw [List.sum_cons]
      exact (evenSupport_even (hu a (by simp))).add (ih (fun x hx=>hu x (by simp [hx])))
  obtain ⟨x,hx⟩ := hsum l hm
  omega

theorem encodedGamma_dim_lower (k : ℕ) : (1/2:ℝ≥0∞) ≤ dimH (encodedGamma k) := by
  let F : Set ℝ := encode '' {A : Set ℕ | A.Finite}
  have hF : F.Countable := (Set.Countable.ofPred_finite : {A : Set ℕ | A.Finite}.Countable).image _
  have hsub : evenCantor ⊆ encodedGamma k ∪ F := by
    rintro x ⟨d,rfl⟩
    rw [←encode_evenSupport]
    by_cases h : (evenSupport d).Finite
    · exact Or.inr ⟨evenSupport d,h,rfl⟩
    · exact Or.inl ⟨evenSupport d,⟨h,evenSupport_nonbasis d k⟩,rfl⟩
  have hh := evenCantor_dim_lower.trans (dimH_mono hsub)
  rw [dimH_union,hF.dimH_zero,max_eq_left (show 0≤dimH (encodedGamma k) from zero_le)] at hh
  exact hh

end
end NonbasisDimension
