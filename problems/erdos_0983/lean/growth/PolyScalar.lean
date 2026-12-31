module
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section
namespace Erdos983Intermediate.Growth
open Filter Real
open scoped Topology

noncomputable def polyRate (a:ℝ) (d:ℕ) : ℝ :=
  (1-a-1/(d:ℝ))/((d:ℝ)-2)
def polyRates (a:ℝ) : Set ℝ := {x | ∃ d:ℕ, 3≤d ∧ x=polyRate a d}
noncomputable def polyExponent (a:ℝ) : ℝ := sSup (polyRates a)

theorem polyRates_nonempty (a:ℝ) : (polyRates a).Nonempty :=
  ⟨polyRate a 3,3,by decide,rfl⟩

/-- The arithmetic loss of the remaining d rough prime factors is maximized
at a dyadic scale whose normalized sum is 2/(d+2). -/
theorem poly_min_loss {X B1 B2 : ℝ} (d:ℕ) (h12:B2≤B1) :
    2*min (X-B1-B2) ((d:ℝ)*B2)+B1+B2≤
      2*X-2*X/((d:ℝ)+2) := by
  have hpos : 0<(d:ℝ)+2 := by positivity
  have hd : 0≤(d:ℝ) := by positivity
  have h₁ := min_le_left (X-B1-B2) ((d:ℝ)*B2)
  have h₂ := min_le_right (X-B1-B2) ((d:ℝ)*B2)
  have H₁ := mul_le_mul_of_nonneg_left h₁ (show 0≤(d:ℝ)+1 by positivity)
  have H₂ := mul_le_mul_of_nonneg_left h12 hd
  apply (mul_le_mul_iff_right₀ hpos).mp
  field_simp [hpos.ne']
  nlinarith

/-- The extra factor 2 in a dyadic prime band costs at most d log 2. -/
theorem poly_min_loss_dyadic {X B1 B2 : ℝ} (d:ℕ) (h12:B2≤B1) :
    2*min (X-B1-B2) ((d:ℝ)*(B2+log 2))+B1+B2≤
      2*X-2*X/((d:ℝ)+2)+2*(d:ℝ)*log 2 := by
  have H := poly_min_loss (X:=X) d h12
  have hnon : 0≤(d:ℝ)*log 2 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have J : min (X-B1-B2) ((d:ℝ)*(B2+log 2))≤
      min (X-B1-B2) ((d:ℝ)*B2)+(d:ℝ)*log 2 := by
    rw [mul_add]
    by_cases H : X-B1-B2≤(d:ℝ)*B2
    · rw [min_eq_left H]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hnon)
    · rw [min_eq_right (le_of_not_ge H)]
      exact min_le_right _ _
  linarith

noncomputable def polyWeight (n P Q d:ℕ) (K:ℝ) : ℝ :=
  K^d * exp (-min (log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)) ((d:ℝ)*log (2*(Q:ℝ))))

theorem poly_weight_log {n P Q d:ℕ} {K:ℝ} (hK:0<K) :
    log (polyWeight n P Q d K) =
      (d:ℝ)*log K-min (log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)) ((d:ℝ)*log (2*(Q:ℝ))) := by
  unfold polyWeight
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  ring

/-- Sufficient density gate for the finite capped surplus estimate. -/
theorem poly_surplus_scalar {m P Q D T:ℕ} {v:ℝ}
    (hm:4*P≤m) (hP:0<P) (hQ:0<Q) (hD:0<D) (hv:0<v)
    (hT:T≤16*D*Q)
    (h₁:4096*(D:ℝ)*(Q:ℝ)*(P:ℝ)<((m:ℝ)*v)^2)
    (h₂:4096*(D:ℝ)*(Q:ℝ)<(m:ℝ)*v) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*v)^2/(8*(2*(P:ℝ)+(m:ℝ)*v)) := by
  have hmpos : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hmpos
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hhalf : (m:ℝ)/2≤((m-2*P:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 2*P≤m by omega)]
    push_cast
    have H : (4:ℝ)*P≤m := by exact_mod_cast hm
    linarith
  have H := mul_le_mul_of_nonneg_right hhalf hv.le
  have hT' : (T:ℝ)≤16*(D:ℝ)*(Q:ℝ) := by exact_mod_cast hT
  let E := (m:ℝ)*v
  have hE : 0<E := by dsimp [E]; positivity
  change _<E^2 at h₁
  change _<E at h₂
  have h₃ := mul_lt_mul_of_pos_right h₂ hE
  have hLo : E/2≤((m-2*P:ℕ):ℝ)*v := by dsimp [E]; linarith only [H]
  have hsq : (E/2)^2≤(((m-2*P:ℕ):ℝ)*v)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hLo) (show 0≤((m-2*P:ℕ):ℝ)*v+E/2 by positivity)]
  change (T:ℝ)<_/(8*(2*(P:ℝ)+E))
  apply (lt_div_iff₀ (by positivity)).mpr
  calc
    (T:ℝ)*(8*(2*(P:ℝ)+E))≤16*(D:ℝ)*(Q:ℝ)*(8*(2*(P:ℝ)+E)) :=
      mul_le_mul_of_nonneg_right hT' (by positivity)
    _<(E/2)^2 := by nlinarith only [h₁,h₃]
    _≤_ := hsq

theorem poly_low_scalar_gate {n P Q d m D T:ℕ} {K:ℝ}
    (_hn:0<n) (hP:0<P) (hQ:0<Q) (hQP:Q≤P) (hm:4*P≤m) (hD:0<D)
    (hK:0<K) (hT:T≤16*D*Q)
    (hmargin:2*(log (m:ℝ)+(d:ℝ)*log K-log (n:ℝ)+log (n:ℝ)/((d:ℝ)+2)-(d:ℝ)*log 2)>
        2*(log 4096+log (D:ℝ))) :
    (T:ℝ)<(((m-2*P:ℕ):ℝ)*polyWeight n P Q d K)^2/
      (8*(2*(P:ℝ)+(m:ℝ)*polyWeight n P Q d K)) := by
  let v := polyWeight n P Q d K
  have hv : 0<v := by dsimp [v,polyWeight]; positivity
  have hmpos : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hmpos
  have hPR : 0<(P:ℝ) := by exact_mod_cast hP
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hDR : 0<(D:ℝ) := by exact_mod_cast hD
  have hQP' : log (Q:ℝ)≤log (P:ℝ) := Real.log_le_log hQR (by exact_mod_cast hQP)
  have H := poly_min_loss_dyadic (X:=log (n:ℝ)) d hQP'
  rw [mul_div_assoc] at H
  have hvlog := poly_weight_log (n:=n) (P:=P) (Q:=Q) (d:=d) hK
  change log v=_ at hvlog
  rw [Real.log_mul (by norm_num) hQR.ne',add_comm (log (2:ℝ))] at hvlog
  have hE : log ((m:ℝ)*v)=log (m:ℝ)+log v := Real.log_mul hmR.ne' hv.ne'
  have htwo : 2*(log 4096+log (D:ℝ))<
      2*log ((m:ℝ)*v)-log (P:ℝ)-log (Q:ℝ) := by
    rw [hE,hvlog]
    calc
      _ < 2*(log (m:ℝ)+(d:ℝ)*log K-log (n:ℝ)+log (n:ℝ)/((d:ℝ)+2)-(d:ℝ)*log 2) := hmargin
      _ ≤ _ := by linarith only [H]
  have hone : log 4096+log (D:ℝ)<log ((m:ℝ)*v)-log (Q:ℝ) := by linarith
  have hlogD : 0≤log (D:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤D by omega))
  have hlogC : 0≤log (4096:ℝ) := Real.log_nonneg (by norm_num)
  apply poly_surplus_scalar hm hP hQ hD hv hT
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hPR.ne',Real.log_mul (by positivity) hQR.ne',
      Real.log_mul (by norm_num) hDR.ne',Real.log_pow]
    norm_num
    linarith
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hQR.ne',Real.log_mul (by norm_num) hDR.ne']
    linarith

#print axioms poly_min_loss
#print axioms poly_min_loss_dyadic
#print axioms poly_surplus_scalar
#print axioms poly_low_scalar_gate
end Erdos983Intermediate.Growth
