module
public import problems.lew_compound_laplacian.lean.FermionSource
@[expose] public section
open scoped BigOperators
namespace Lew.Fermion
open Bits
noncomputable section

theorem betweenNat_untouched (x : ℕ → Bool) (a i j : ℕ) (H : a ≤ i ∨ j ≤ a) :
    betweenNat (Bits.flip a x) i j = betweenNat x i j := by
  apply par_congr; intro t ht
  by_cases h : i<t
  · have hh : t≠a := by omega
    simp [h,hh]
  · simp [h]

theorem betweenBit_endpoint {n} (i j a : Fin n) (x : Config n) (H : a=i ∨ a=j) :
    betweenBit i j (flip a x) = betweenBit i j x := by
  unfold betweenBit; rw [ext_flip]
  rcases H with rfl | rfl <;> split <;> apply betweenNat_untouched <;> omega

theorem betweenBit_symm {n} (i j : Fin n) (x : Config n) : betweenBit i j x = betweenBit j i x := by
  by_cases he : i=j
  · subst j; rfl
  · have H : i < j ∨ j < i := lt_or_gt_of_ne he
    rcases H with H|H
    · simp [betweenBit,H,not_lt.mpr H.le]
    · simp [betweenBit,H,not_lt.mpr H.le]

theorem hopCoeff_trans {n} {i j : Fin n} (h : i≠j) (x : Config n) :
    hopCoeff j i (flip j (flip i x)) = hopCoeff i j x := by
  unfold hopCoeff
  rw [betweenBit_endpoint j i j _ (Or.inl rfl),betweenBit_endpoint j i i _ (Or.inr rfl),
    betweenBit_symm j i]
  simp only [flip_at,flip_off _ h,flip_off _ (Ne.symm h)]
  cases x i <;> cases x j <;> rfl

theorem hop_kernel_trans {n} {i j : Fin n} (h : i≠j) (x y : Config n) :
    hopCoeff i j x * kronecker (flip j (flip i x)) y =
      hopCoeff j i y * kronecker (flip i (flip j y)) x := by
  by_cases he : flip j (flip i x)=y
  · subst y; simp [hopCoeff_trans h,kronecker]
  · have hn : flip i (flip j y) ≠ x := by
      intro e; apply he; simp [← e]
    simp [kronecker,he,hn]

theorem particleK_symm {n k} {i j : Fin n} (h : i≠j) (x y : SectorCfg n k) :
    particleK i j x y = particleK i j y x := by
  by_cases he : x=y
  · subst y; rfl
  · have hn : x.val ≠ y.val := fun e => he (Subtype.ext e)
    have h1 := hop_kernel_trans h x.val y.val
    have h2 := hop_kernel_trans (Ne.symm h) x.val y.val
    unfold particleK
    rw [h1,h2]
    simp [kronecker,hn,Ne.symm hn]
    ring

theorem lewMatrix_symm {n k α} (T : Finset α) (u v : α → Fin n)
    (H : ∀ a∈T, u a≠v a) (x y : SectorCfg n k) : lewMatrix T u v x y = lewMatrix T u v y x :=
  Finset.sum_congr rfl fun a ha => particleK_symm (H a ha) x y

theorem wave_mass_ne_zero {Ω} [Fintype Ω] (f : Ω → ℝ) (H : f ≠ 0) : (Pinning.Wave.wgt f).mass ≠ 0 := by
  intro hz; apply H; funext x
  have H := Finset.single_le_sum (f:=fun a => (f a)^2) (fun a _ => sq_nonneg (f a)) (Finset.mem_univ x)
  change f x ^ 2 ≤ (Pinning.Wave.wgt f).mass at H
  rw [hz] at H
  change f x=0
  nlinarith [sq_nonneg (f x)]

theorem eigenvalue_eq_energy {Ω} [Fintype Ω] (A : Ω → Ω → ℝ) (lam : ℝ) (f : Ω → ℝ)
    (hnz : f ≠ 0) (heig : ∀ x, (∑ y, A x y * f y) = lam * f x) :
    lam = Pinning.Wave.energy A f := by
  unfold Pinning.Wave.energy Pinning.Wave.num
  have hm := wave_mass_ne_zero f hnz
  apply (eq_div_iff hm).mpr
  unfold Pinning.Weight.mass Pinning.Wave.wgt
  simp only [mul_assoc,← Finset.mul_sum,heig]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end Lew.Fermion
