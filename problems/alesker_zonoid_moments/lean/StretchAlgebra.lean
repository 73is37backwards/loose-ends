module
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp
namespace AleskerMoment
noncomputable section

/-- Radial moment polynomial after stretching the first coordinate by M.
P j is the moment with weight x₁^(2j) times transverse norm^(2(q-j)).
The Jacobian contributes exactly M. -/
def stretchExtension {ι:Type*}(q:ℕ)(P:ℕ→MvPolynomial ι ℝ)(M:ℝ):
    MvPolynomial ι ℝ :=
  C M * ∑j∈range (q+1),C ((q.choose j:ℝ)*M^(2*j))*P j

theorem stretch_coeff {ι:Type*}(q:ℕ)(P:ℕ→MvPolynomial ι ℝ)(M:ℝ)(ν:ι→₀ℕ):
    (stretchExtension q P M).coeff ν =
      M*∑j∈range (q+1),((q.choose j:ℝ)*M^(2*j))*(P j).coeff ν:=by
  classical
  rw [stretchExtension,coeff_C_mul,coeff_sum]
  simp only [coeff_C_mul]

theorem eval_stretch_extension {ι:Type*}(q:ℕ)(P:ℕ→MvPolynomial ι ℝ)(M:ℝ)(x:ι→ℝ):
    MvPolynomial.eval x (stretchExtension q P M)=
      M*∑j∈range (q+1),((q.choose j:ℝ)*M^(2*j))*MvPolynomial.eval x (P j):=by
  simp [stretchExtension]

/-- Dominant negative directional coefficient remains negative after a
sufficiently large positive stretch. No coefficient from mixed moments is
assumed to have any sign. -/
theorem stretch_exists_negative {ι:Type*}(q:ℕ)(hq:0<q)
    (P:ℕ→MvPolynomial ι ℝ)(ν:ι→₀ℕ)(hneg:(P q).coeff ν<0):
    ∃ M:ℝ,0<M∧(stretchExtension q P M).coeff ν<0:=by
  classical
  let c:ℕ→ℝ:=fun j=>(q.choose j:ℝ)*(P j).coeff ν
  let A:=∑j∈range q,|c j|
  have hA:0≤A:=sum_nonneg (fun _ _=>abs_nonneg _)
  have hc:c q=(P q).coeff ν:=by simp [c]
  have hc0:c q<0:=by rwa [hc]
  let M:=2+A/(-c q)
  have hM:1<M:=by dsimp [M];have:=div_nonneg hA (neg_pos.mpr hc0).le;linarith
  have hM0:0<M:=by linarith
  have hM2: A/(-c q)<M^2:=by
    have h1:A/(-c q)<M:=by dsimp [M];linarith
    have h2:M≤M^2:=by nlinarith [mul_nonneg hM0.le (sub_nonneg.mpr hM.le)]
    exact h1.trans_le h2
  have hneg2:A+M^2*c q<0:=by
    have H: A<M^2*(-c q):=(div_lt_iff₀ (neg_pos.mpr hc0)).mp hM2
    linarith
  have hsum:∑j∈range q,M^(2*j)*c j≤M^(2*q-2)*A:=by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj':2*j≤2*q-2:=by have:=mem_range.mp hj;omega
    calc
      _≤M^(2*j)*|c j|:=mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _≤_:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM.le hj') (abs_nonneg _)
  have hpow:M^(2*q)=M^(2*q-2)*M^2:=by
    rw [←pow_add]
    congr 1
    omega
  refine ⟨M,hM0,?_⟩
  rw [stretch_coeff,sum_range_succ]
  have hsum' : ∑j∈range q,((q.choose j:ℝ)*M^(2*j))*(P j).coeff ν
      =∑j∈range q,M^(2*j)*c j:=by
    apply sum_congr rfl
    intro j hj
    dsimp [c]
    ring
  rw [hsum']
  have hlast:((q.choose q:ℝ)*M^(2*q))*(P q).coeff ν = M^(2*q)*c q:=by
    dsimp [c];ring
  rw [hlast,hpow]
  have htot: (∑j∈range q,M^(2*j)*c j)+(M^(2*q-2)*M^2)*c q<0:=by
    calc
      _≤M^(2*q-2)*A+(M^(2*q-2)*M^2)*c q:=add_le_add hsum le_rfl
      _=M^(2*q-2)*(A+M^2*c q):=by ring
      _<0:=mul_neg_of_pos_of_neg (by positivity) hneg2
  exact mul_neg_of_pos_of_neg hM0 htot

/-- Actual change-of-variables and binomial expansion at all nonnegative
scale tuples suffice for the stretch transfer. -/
theorem negative_stretch_of_eval {ι:Type*}(q:ℕ)(hq:0<q)
    (P:ℕ→MvPolynomial ι ℝ)(R:ℝ→MvPolynomial ι ℝ)(ν:ι→₀ℕ)
    (hneg:(P q).coeff ν<0)
    (heval:∀ M:ℝ,0<M→∀ x:ι→ℝ,(∀i,0≤x i)→
      MvPolynomial.eval x (R M)=
      M*∑j∈range (q+1),((q.choose j:ℝ)*M^(2*j))*MvPolynomial.eval x (P j)):
    ∃ M:ℝ,0<M∧(R M).coeff ν<0:=by
  obtain ⟨M,hM,hnegM⟩:=stretch_exists_negative q hq P ν hneg
  have he:R M=stretchExtension q P M:=polynomial_ext_nonnegative (by
    intro x hx
    rw [heval M hM x hx,eval_stretch_extension])
  exact ⟨M,hM,by simpa [he] using hnegM⟩

end
end AleskerMoment
