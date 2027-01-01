module
public import problems.kucheriaviy_log_density.lean.GaussianPeaks
public import problems.kucheriaviy_log_density.lean.PoissonResidualProduct
@[expose] public section
namespace Kucheriaviy.WeightedSperner
noncomputable section
open Finset Filter Set Real
open scoped Topology

theorem poisson_succ_mul (a : ℝ) (j : ℕ) :
    ((j:ℝ)+1)*poissonPMF a (j+1) = a*poissonPMF a j := by
  unfold poissonPMF expCoeff
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp [show ((j:ℝ)+1) ≠ 0 by positivity,
    show (j.factorial:ℝ) ≠ 0 by positivity]

theorem poisson_first_moment_hasSum (a : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)*poissonPMF a j) a := by
  rw [← hasSum_nat_add_iff' 1]
  convert (poissonPMF_hasSum a).mul_left a using 1
  · funext j
    rw [Nat.cast_add,Nat.cast_one,poisson_succ_mul]
  · simp

theorem poisson_second_moment_hasSum (a : ℝ) :
    HasSum (fun j : ℕ => (j:ℝ)^2*poissonPMF a j) (a^2+a) := by
  rw [← hasSum_nat_add_iff' 1]
  convert ((poisson_first_moment_hasSum a).add (poissonPMF_hasSum a)).mul_left a using 1
  · funext j
    rw [Nat.cast_add,Nat.cast_one,pow_two,mul_assoc,poisson_succ_mul]
    ring
  · simp
    ring

theorem poisson_variance_hasSum (a : ℝ) :
    HasSum (fun j : ℕ => ((j:ℝ)-a)^2*poissonPMF a j) a := by
  convert ((poisson_second_moment_hasSum a).sub
    ((poisson_first_moment_hasSum a).mul_left (2*a))).add
      ((poissonPMF_hasSum a).mul_left (a^2)) using 1
  · funext j
    ring
  · ring

/-- Finite-set form of the Markov bound. Choosing a large prefix avoids any
special summability theorem for indicators. -/
theorem finite_good_mass (f w : ℕ → ℝ) (hf : IsPMF f)
    (hw : ∀ j, 0 ≤ w j) {B a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hws : Summable (fun j => w j*f j))
    (hB : (∑' j, w j*f j) ≤ B) :
    ∃ S : Finset ℕ, (∀ j∈S, w j ≤ a) ∧
      1-ε-B/a ≤ ∑ j ∈ S, f j := by
  have ht := hf.2.tendsto_sum_nat
  have he : ∀ᶠ n in atTop, 1-ε < ∑ j ∈ Finset.range n, f j :=
    (tendsto_order.1 ht).1 _ (by linarith)
  obtain ⟨N,hN⟩ := he.exists
  let S := (Finset.range N).filter (fun j => w j ≤ a)
  let Bad := (Finset.range N).filter (fun j => ¬ w j ≤ a)
  refine ⟨S,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  have hpart : (∑ j ∈ S, f j)+(∑ j ∈ Bad, f j) = ∑ j ∈ Finset.range N, f j := by
    simpa only [S,Bad] using (Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := fun j => w j ≤ a) (f := f))
  have hb : (∑ j ∈ Bad, f j) ≤ B/a := by
    apply (le_div_iff₀ ha).2
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Bad, w j*f j := by
        apply Finset.sum_le_sum
        intro j hj
        have hh := lt_of_not_ge (Finset.mem_filter.mp hj).2
        nlinarith [mul_le_mul_of_nonneg_right hh.le (hf.1 j)]
      _ ≤ ∑' j, w j*f j := hws.sum_le_tsum _ (fun j _ => mul_nonneg (hw j) (hf.1 j))
      _ ≤ B := hB
  linarith

theorem conv_sum_ge_product (f g : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ j, 0 ≤ g j) (A B S : Finset ℕ)
    (hS : ∀ i∈A, ∀ j∈B, i+j ∈ S) :
    (∑ i∈A, f i)*(∑ j∈B,g j) ≤ ∑ k∈S, conv f g k := by
  classical
  let F : (ℕ×ℕ) → ℕ×ℕ := fun ij => (ij.1+ij.2,ij.2)
  let P := A ×ˢ B
  let Q := P.image F
  let R := (S.product (Finset.range ((S.sup id)+1))).filter
    (fun kj => kj.2 ≤ kj.1)
  have hinj : Set.InjOn F ↑P := by
    intro x hx y hy he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    dsimp [F] at h₁ h₂
    exact Prod.ext (by omega) h₂
  have hQR : Q ⊆ R := by
    intro kj hkj
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hkj
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hmem : i+j ∈ S := hS i hi j hj
    have hsup : i+j ≤ S.sup id := Finset.le_sup (f:=id) hmem
    simp [F,R,hmem,show j < S.sup id+1 by omega]
  have hsumQ : (∑ kj∈Q, f (kj.1-kj.2)*g kj.2) =
      (∑ i∈A,f i)*(∑ j∈B,g j) := by
    rw [Finset.sum_image hinj]
    simp only [F,Nat.add_sub_cancel]
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hsumR : (∑ kj∈R, f (kj.1-kj.2)*g kj.2) = ∑ k∈S, conv f g k := by
    simp only [R,Finset.sum_filter]
    change (∑ a ∈ S ×ˢ Finset.range (S.sup id+1), if a.2 ≤ a.1 then f (a.1-a.2)*g a.2 else 0) = _
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    unfold conv
    rw [← Finset.sum_filter]
    congr 1
    ext j
    have hsup : k ≤ S.sup id := Finset.le_sup (f:=id) hk
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [← hsumQ,← hsumR]
  exact Finset.sum_le_sum_of_subset_of_nonneg hQR (fun kj _ _ =>
    mul_nonneg (hf _) (hg _))

/-- Uniform concentration for the Poisson-plus-bounded-mean-residual
representation. It needs only the variance identity and Markov. -/
theorem poisson_residual_concentrated (f R : ℕ → ℕ → ℝ) (μ σ : ℕ → ℝ)
    {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 < C)
    (hμ : ∀ᶠ n in atTop, 0 < μ n ∧ μ n ≤ C*(σ n)^2)
    (hσ : Tendsto σ atTop atTop)
    (hR : ∀ n, IsPMF (R n) ∧ MomentFinite (R n) ∧ moment (R n) ≤ B)
    (hf : ∀ n, f n = conv (poissonPMF (μ n)) (R n)) :
    RankConcentrated f μ σ := by
  intro ε hε
  let e := min (ε/4) (1/4)
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1/4 := min_le_right _ _
  have heε : e ≤ ε/4 := min_le_left _ _
  let W := C/e + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hWC : C/(W^2) ≤ e := by
    have h₁ : 0 < C/e := div_pos hC he0
    have hh : C = (C/e)*e := by field_simp
    apply (div_le_iff₀ (sq_pos_of_pos hW)).2
    dsimp [W]
    nlinarith [sq_nonneg (C/e)]
  refine ⟨W+1,by positivity,?_⟩
  have hσB : ∀ᶠ n in atTop, B/e ≤ σ n := hσ.eventually_ge_atTop _
  filter_upwards [hμ,hσ.eventually_ge_atTop 1,hσB] with n hnμ hnσ hnB
  have hσ0 : 0 < σ n := by linarith
  have hP := poissonPMF_isPMF hnμ.1.le
  let w : ℕ → ℝ := fun j => ((j:ℝ)-μ n)^2
  obtain ⟨A,hA,hAm⟩ := finite_good_mass (poissonPMF (μ n)) w hP
    (fun _=>sq_nonneg _) (a:= (W*σ n)^2) (B:= μ n) (ε:=e)
    (sq_pos_of_pos (mul_pos hW hσ0)) he0
    (poisson_variance_hasSum (μ n)).summable (by rw [(poisson_variance_hasSum (μ n)).tsum_eq])
  have hAm' : 1-2*e ≤ ∑ j∈A,poissonPMF (μ n) j := by
    have hh : μ n/(W*σ n)^2 ≤ C/W^2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos (mul_pos hW hσ0))
        (sq_pos_of_pos hW)).2
      nlinarith [mul_le_mul_of_nonneg_right hnμ.2 (sq_nonneg W)]
    linarith
  have hA' : ∀ j∈A, |(j:ℝ)-μ n| ≤ W*σ n := by
    intro j hj
    have hh := hA j hj
    dsimp [w] at hh
    exact abs_le_of_sq_le_sq hh (by positivity)
  obtain ⟨Bset,hBset,hBm⟩ := finite_good_mass (R n) (fun j => (j:ℝ))
    (hR n).1 (fun _ => Nat.cast_nonneg _) (a:=σ n) (B:=B) (ε:=e)
    hσ0 he0 (hR n).2.1 (hR n).2.2
  have hBm' : 1-2*e ≤ ∑ j∈Bset,R n j := by
    have hh : B/σ n ≤ e := by
      apply (div_le_iff₀ hσ0).2
      exact (div_le_iff₀ he0).mp hnB |>.trans_eq (mul_comm _ _)
    linarith
  let S := (A ×ˢ Bset).image (fun ij => ij.1+ij.2)
  refine ⟨S,?_ ,?_⟩
  · intro j hj
    obtain ⟨⟨i,l⟩,hil,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hl⟩ := Finset.mem_product.mp hil
    push_cast
    have h₁ := hA' i hi
    have h₂ := hBset l hl
    have h₃ : |(l:ℝ)| ≤ σ n := by simpa using h₂
    calc
      _ = |((i:ℝ)-μ n)+l| := by ring_nf
      _ ≤ |(i:ℝ)-μ n|+|(l:ℝ)| := abs_add_le _ _
      _ ≤ (W+1)*σ n := by nlinarith
  · have hh := conv_sum_ge_product (poissonPMF (μ n)) (R n) hP.1 (hR n).1.1 A Bset S
      (fun i hi j hj => Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩)
    rw [← hf n] at hh
    have he2 : 0 ≤ 1-2*e := by linarith
    have hp : (1-2*e)*(1-2*e) ≤
      (∑ i∈A,poissonPMF (μ n) i)*(∑ j∈Bset,R n j) :=
      mul_le_mul hAm' hBm' he2 (Finset.sum_nonneg fun j _ => hP.1 j)
    have hsq : 1-ε ≤ (1-2*e)*(1-2*e) := by nlinarith
    exact hsq.trans (hp.trans hh)


theorem normalizedRank_concentrated (d : ℕ → ℕ) (q : (n : ℕ) → Fin (d n) → ℝ)
    (σ : ℕ → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hq0 : ∀ n i, 0 ≤ q n i) (hq2 : ∀ n i, q n i ≤ 2/3)
    (hqB : ∀ n, (∑ i, (q n i)^2) ≤ B)
    (hμ : ∀ᶠ n in atTop, 0 < (∑ i,q n i) ∧ (∑ i,q n i) ≤ C*(σ n)^2)
    (hσ : Tendsto σ atTop atTop) :
    RankConcentrated (fun n => normalizedRank (q n))
      (fun n => ∑ i,q n i) σ := by
  choose R hRpmf hRfinite hRbound hReq using
    fun n => normalizedRank_poisson_residual (q n) (hq0 n) (hq2 n)
  apply poisson_residual_concentrated _ R _ σ
    (B := residualBound*B) (C := C) (mul_nonneg residualBound_nonneg hB) hC hμ hσ
  · intro n
    exact ⟨hRpmf n,hRfinite n,(hRbound n).trans
      (mul_le_mul_of_nonneg_left (hqB n) residualBound_nonneg)⟩
  · exact hReq

end
end Kucheriaviy.WeightedSperner
