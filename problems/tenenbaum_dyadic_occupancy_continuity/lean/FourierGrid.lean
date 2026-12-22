module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FourierFactors
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators
open Filter Finset
namespace Occupancy
noncomputable section
open ErdosHall

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype ι] [DecidableEq ι]

def meanAbove (q ell : ι→ℝ) (z : ℝ) : ℝ :=
  ∑ i∈univ.filter (fun i=>z<ell i),q i

/-- Standard independent-Bernoulli lower-tail Chernoff inequality, stated
exactly for the finite selected-prime count, with mean the reciprocal sum. -/
def ChernoffLower (B : Ω→ι→Bool) (q ell : ι→ℝ) : Prop :=
  ∀ z δ : ℝ, 0<δ → δ<1 →
    eventProb (univ.filter (fun ω=> (topCount B ell ω z:ℝ)≤(1-δ)*meanAbove q ell z))
      ≤ Real.exp (-(δ^2)*meanAbove q ell z/2)

def gridCut (t : ℝ) (j : ℕ) : ℝ := t*Real.exp (-(j:ℝ))

def gridIndices (t H : ℝ) (J : ℕ) : Finset ℕ :=
  (range (⌊Real.log (t/H)⌋₊+1)).filter (fun j=>J≤j)

def gridGood (B : Ω→ι→Bool) (ell : ι→ℝ) (t H α' : ℝ) (J : ℕ) : Finset Ω :=
  univ.filter (fun ω=>∀j∈gridIndices t H J,α'*(j:ℝ)≤topCount B ell ω (gridCut t j))

theorem prob_biUnion_le {κ : Type*} [DecidableEq κ] (I : Finset κ)
    (E : κ→Finset Ω) :
    eventProb (I.biUnion E) ≤ ∑ j∈I,eventProb (E j) := by
  unfold eventProb
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le (s:=I) (t:=E)) (by positivity)

omit [DecidableEq ι] in
theorem grid_bad_le (B : Ω→ι→Bool) (q ell : ι→ℝ) (t H α' M δ : ℝ)
    (J : ℕ) (hChernoff:ChernoffLower B q ell)
    (hδ:0<δ) (hδ1:δ<1) (_hM:0≤M)
    (hJ1:2*M≤(J:ℝ))
    (hJ2:(1-δ)*M≤(1-δ-α')*(J:ℝ))
    (hα:0≤1-δ-α')
    (hmean:∀j∈gridIndices t H J, |meanAbove q ell (gridCut t j)-(j:ℝ)|≤M) :
    eventProb (univ \ gridGood B ell t H α' J)
      ≤ ∑ j∈gridIndices t H J,Real.exp (-(δ^2/4)*(j:ℝ)) := by
  classical
  let I := gridIndices t H J
  let bad (j:ℕ) : Finset Ω := univ.filter (fun ω=>(topCount B ell ω (gridCut t j):ℝ)<α'*(j:ℝ))
  have hs : univ \ gridGood B ell t H α' J ⊆ I.biUnion bad := by
    intro ω hω
    have H := (mem_sdiff.mp hω).2
    simp only [gridGood,mem_filter,mem_univ,true_and,not_forall,not_le] at H
    obtain ⟨j,hj,hbad⟩:=H
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  refine (eventProb_mono hs).trans ((prob_biUnion_le I bad).trans ?_)
  apply sum_le_sum
  intro j hj
  have hjJ : (J:ℝ)≤(j:ℝ) := by exact_mod_cast (mem_filter.mp hj).2
  have hμ : (j:ℝ)-M≤meanAbove q ell (gridCut t j) := by
    have H := (abs_le.mp (hmean j hj)).1
    linarith
  have hμ2 : (j:ℝ)/2≤meanAbove q ell (gridCut t j) := by linarith
  have hthreshold : α'*(j:ℝ)≤(1-δ)*meanAbove q ell (gridCut t j) := by
    have H := mul_le_mul_of_nonneg_left hμ (by linarith : 0≤1-δ)
    have H' := hJ2.trans (mul_le_mul_of_nonneg_left hjJ hα)
    nlinarith
  have hsub : bad j⊆univ.filter (fun ω=>
      (topCount B ell ω (gridCut t j):ℝ)≤(1-δ)*meanAbove q ell (gridCut t j)) := by
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hω).2.le.trans hthreshold)⟩
  refine (eventProb_mono hsub).trans ((hChernoff _ _ hδ hδ1).trans ?_)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hμ2 (sq_nonneg δ)]

theorem finite_geometric_tail (I : Finset ℕ) (J : ℕ) (ρ : ℝ)
    (hρ:0≤ρ) (hρ1:ρ<1) (hJ:∀j∈I,J≤j) :
    ∑ j∈I,ρ^j ≤ ρ^J/(1-ρ) := by
  let K := I.image (fun j=>j-J)
  have hinj : Set.InjOn (fun j:ℕ=>j-J) (↑I:Set ℕ) := by
    intro a ha b hb he
    have h1 := hJ a ha
    have h2 := hJ b hb
    change a-J=b-J at he
    omega
  calc
    _ = ∑ j∈I,ρ^J*ρ^(j-J) := by
      apply sum_congr rfl
      intro j hj
      rw [←pow_add,Nat.add_sub_of_le (hJ j hj)]
    _ = ρ^J*(∑ j∈K,ρ^j) := by
      rw [←mul_sum]
      congr 1
      symm
      exact Finset.sum_image hinj
    _ ≤ ρ^J*(∑' j:ℕ,ρ^j) := by
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hρ hρ1).sum_le_tsum K (fun j _=>pow_nonneg hρ _))
        (pow_nonneg hρ _)
    _ = _ := by rw [tsum_geometric_of_lt_one hρ hρ1,div_eq_mul_inv]

omit [DecidableEq ι] in
theorem grid_bad_geometric (B : Ω→ι→Bool) (q ell : ι→ℝ) (t H α' M δ : ℝ)
    (J : ℕ) (hChernoff:ChernoffLower B q ell)
    (hδ:0<δ) (hδ1:δ<1) (hM:0≤M)
    (hJ1:2*M≤(J:ℝ))
    (hJ2:(1-δ)*M≤(1-δ-α')*(J:ℝ))
    (hα:0≤1-δ-α')
    (hmean:∀j∈gridIndices t H J, |meanAbove q ell (gridCut t j)-(j:ℝ)|≤M) :
    eventProb (univ \ gridGood B ell t H α' J)
      ≤ (Real.exp (-(δ^2/4)))^J/(1-Real.exp (-(δ^2/4))) := by
  refine (grid_bad_le B q ell t H α' M δ J hChernoff hδ hδ1 hM hJ1 hJ2 hα hmean).trans ?_
  have hρ0 := Real.exp_nonneg (-(δ^2/4))
  have hρ1 : Real.exp (-(δ^2/4))<1 := by rw [←Real.exp_zero,Real.exp_lt_exp]; nlinarith [sq_pos_of_pos hδ]
  simp_rw [mul_comm (-(δ^2/4)),Real.exp_nat_mul]
  exact finite_geometric_tail (gridIndices t H J) J _ hρ0 hρ1
    (fun j hj=>(mem_filter.mp hj).2)

omit [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] in
/-- A single grid-good event controls every cut z=max(H,1/θ).
The additive C₀ accounts for the fixed lower cutoff H. -/
theorem grid_good_all_cuts (B : Ω→ι→Bool) (ell : ι→ℝ)
    (t H T α α' C₀ : ℝ) (J : ℕ) (ω : Ω)
    (ht:0<t) (hH:0<H) (_hT:0<T)
    (hα:0≤α) (hα':α<α')
    (hJ:α≤(α'-α)*(J:ℝ))
    (hcut:H*Real.exp ((J:ℝ)+1)≤t)
    (hC:0≤C₀) (hC':Real.log (T*H)≤C₀)
    (hgood:ω∈gridGood B ell t H α' J)
    (θ:ℝ) (hθ:Real.exp ((J:ℝ)+1)/t≤θ) (hθT:θ≤T) :
    α*(Real.log (θ*t)-C₀)≤(topCount B ell ω (max H θ⁻¹):ℝ) := by
  have hθ0 : 0<θ := (div_pos (Real.exp_pos _) ht).trans_le hθ
  let z := max H θ⁻¹
  have hz : 0<z := hH.trans_le (le_max_left _ _)
  let u := Real.log (t/z)
  have hzH : H≤z := le_max_left _ _
  have hzθ : θ⁻¹≤z := le_max_right _ _
  have hE : Real.exp ((J:ℝ)+1)≤θ*t := (div_le_iff₀ ht).mp hθ
  have hzE : z*Real.exp ((J:ℝ)+1)≤t := by
    dsimp [z]
    rcases max_cases H θ⁻¹ with ⟨h,_⟩|⟨h,_⟩
    · rwa [h]
    · rw [h,←div_eq_inv_mul]
      exact (div_le_iff₀ hθ0).mpr (by simpa [mul_comm] using hE)
  have hu : (J:ℝ)+1≤u := by
    dsimp [u]
    rw [←Real.log_exp ((J:ℝ)+1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hz).mpr (by simpa [mul_comm] using hzE))
  have hu0 : 0≤u := by linarith
  let j := ⌊u⌋₊
  have hj1 : (j:ℝ)≤u := Nat.floor_le hu0
  have hj2 : u<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have hjJ : J≤j := by exact_mod_cast (by linarith : (J:ℝ)≤j)
  have hulog : u≤Real.log (t/H) := Real.log_le_log (div_pos ht hz)
    (div_le_div_of_nonneg_left ht.le hH hzH)
  have hjlog : j≤⌊Real.log (t/H)⌋₊ := Nat.le_floor (hj1.trans hulog)
  have hji : j∈gridIndices t H J := mem_filter.mpr ⟨mem_range.mpr (by omega),hjJ⟩
  have hg := (mem_filter.mp hgood).2 j hji
  have hzg : z≤gridCut t j := by
    have h := Real.exp_le_exp.mpr (show (j:ℝ)≤u from hj1)
    dsimp [u] at h
    rw [Real.exp_log (div_pos ht hz)] at h
    rw [gridCut,Real.exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    simpa [mul_comm] using (le_div_iff₀ hz).mp h
  have hcount := topCount_mono_cut B ell ω hzg
  have hcount' : (topCount B ell ω (gridCut t j):ℝ)≤topCount B ell ω z := by exact_mod_cast hcount
  have hαu : α*u≤α'*(j:ℝ) := by
    have H1 := mul_le_mul_of_nonneg_left hj2.le hα
    have H2 := hJ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hjJ : (J:ℝ)≤j) (by linarith : 0≤α'-α))
    nlinarith
  have hlog : Real.log (θ*t)-C₀≤u := by
    dsimp [u,z]
    rcases max_cases H θ⁻¹ with ⟨h,_⟩|⟨h,_⟩
    · rw [h,Real.log_div ht.ne' hH.ne',Real.log_mul hθ0.ne' ht.ne']
      have h := Real.log_le_log (mul_pos hθ0 hH) (mul_le_mul_of_nonneg_right hθT hH.le)
      rw [Real.log_mul hθ0.ne' hH.ne'] at h
      linarith
    · rw [h,div_inv_eq_mul,mul_comm]
      linarith
  exact (mul_le_mul_of_nonneg_left hlog hα).trans (hαu.trans (hg.trans hcount'))

#print axioms grid_bad_geometric
#print axioms grid_good_all_cuts
end
end Occupancy

