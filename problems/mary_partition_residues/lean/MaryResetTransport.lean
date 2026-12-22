module


public import problems.mary_partition_residues.lean.MaryResetSpecialize

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section

theorem near_poly_mul {K : ℕ} {d : ℤ} {P : Poly} (Q : Poly) (h : Near K d P) :
    Near K d (Q*P) := by
  obtain ⟨A,B,rfl⟩ := h
  exact ⟨Q*A,Q*B,by ring⟩

theorem int_dvd_sub_mul {m d a b : ℤ} (h : d∣a-b) :
    m*d ∣ m*a-m*b := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,by rw [← mul_sub,hq]; ring⟩

theorem near_const_poly {K : ℕ} {d a : ℤ} (Q : Poly) (h : d∣a) :
    Near K d (C a*Q) := by
  obtain ⟨q,rfl⟩ := h
  rw [C_mul,mul_assoc]
  exact near_mul _ _ _

theorem T_sub_scaled (m a : ℤ) (H G P Q : Poly) :
    T m H G (P-C a*Q)=T m H G P-C a*T m H G Q := by
  have heq : P-C a*Q=P+C (-a)*Q := by simp [sub_eq_add_neg]
  rw [heq,T_add,T_scale]
  simp [sub_eq_add_neg]

/-- Comparison of states with an arbitrary integer scaling. -/
def Scaled (K d m : ℕ) (B : ℕ → ℕ) (t u : ℕ) (c : ℤ) : Prop :=
  (m*d:ℤ) ∣ (B t:ℤ)-c*(B u:ℤ) ∧
  Near K (d:ℤ) (EvenAry.PolyPrefix B t-C c*EvenAry.PolyPrefix B u)

theorem scaled_digit {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t u : ℕ} {c : ℤ}
    (h : Scaled (K+1) d m B t u c) (r : ℕ) (hr : r<m) :
    Scaled (K+1) d m B (m*t+r) (m*u+r) c := by
  have hp := near_coeff h.2 (by omega : 0<K+1)
  have hprefix : (d:ℤ) ∣ (EvenAry.Prefix B t:ℤ)-c*(EvenAry.Prefix B u:ℤ) := by
    simpa [coeff_sub,coeff_C_mul,EvenAry.polyPrefix_coeff_zero] using hp
  constructor
  · rw [EvenAry.digit hm hstep t r hr, EvenAry.digit hm hstep u r hr]
    push_cast
    have h1 := int_dvd_sub_mul (m:=(m:ℤ)) hprefix
    have h2 := dvd_mul_of_dvd_right h.1 ((r:ℤ)+1)
    convert dvd_add h1 h2 using 1
    ring
  · rw [EvenAry.polyPrefix_digit hm hstep t r (by omega),EvenAry.polyPrefix_digit hm hstep u r (by omega)]
    rw [EvenAry.polyPrefix_zero hm hstep t,EvenAry.polyPrefix_zero hm hstep u,polyZero_eq_T,polyZero_eq_T]
    push_cast
    let P := EvenAry.PolyPrefix B t
    let Q := EvenAry.PolyPrefix B u
    let A := EvenAry.digitA m
    let H := EvenAry.digitD m
    have hT : Near (K+1) (d:ℤ) (T m H A P-C c*T m H A Q) := by
      rw [← T_sub_scaled]
      exact T_preserve m d H A _ K (EvenAry.digitD_coeff_zero m) (by exact_mod_cast hd) h.2
    have hb : (d:ℤ) ∣ (B t:ℤ)-c*(B u:ℤ) :=
      dvd_trans (dvd_mul_left _ _) h.1
    have hp' : (d:ℤ) ∣ (m:ℤ)*((EvenAry.Prefix B t:ℤ)-c*(EvenAry.Prefix B u:ℤ)) :=
      dvd_mul_of_dvd_right hprefix _
    have h1 := near_poly_mul ((1+X)^r) hT
    have h2 := near_const_poly (K:=K+1) (EvenAry.digitA r) hb
    have h3 := near_const_poly (K:=K+1) (EvenAry.digitD r) hp'
    convert near_add (near_add h1 h2) h3 using 1
    dsimp [P,Q,A,H]
    simp only [map_mul,map_sub]
    ring


theorem scaled_zeros {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t u : ℕ} {c : ℤ}
    (h : Scaled (K+1) d m B t u c) (L : ℕ) :
    Scaled (K+1) d m B (m^L*t) (m^L*u) c := by
  induction L with
  | zero => simpa
  | succ L ih =>
    rw [pow_succ', mul_assoc, mul_assoc]
    simpa using scaled_digit hm hstep hd ih 0 (by omega)

theorem scaled_initial {m d K : ℕ} {B : ℕ → ℕ} (h0 : B 0=1) {t : ℕ}
    (h : Near K (d:ℤ) (EvenAry.PolyPrefix B t)) :
    Scaled K d m B t 0 (B t:ℤ) := by
  constructor
  · simp [h0]
  · simpa [EvenAry.PolyPrefix] using h

/-- Adding zeros to a reset state preserves its value modulo md. -/
theorem zeros_preserve {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (h0 : B 0=1) (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t : ℕ}
    (h : Near (K+1) (d:ℤ) (EvenAry.PolyPrefix B t)) (L : ℕ) :
    B (m^L*t) ≡ B t [MOD m*d] := by
  have hh := scaled_zeros hm hstep hd (scaled_initial (m:=m) h0 h) L
  have hdiv : ((m*d:ℕ):ℤ) ∣ (B (m^L*t):ℤ)-(B t:ℤ) := by
    simpa [h0] using hh.1
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdiv))

theorem effective_digit {m d K : ℕ} {B : ℕ → ℕ} (hm : 2≤m)
    (h0 : B 0=1) (hstep : ∀ t, B (t+1)=B t+B ((t+1)/m))
    (hd : d∣m^(K+2)) {t : ℕ}
    (h : Near (K+1) (d:ℤ) (EvenAry.PolyPrefix B t)) (r : ℕ) (hr : r<m) (L : ℕ) :
    B (m^L*(m*t+r)) ≡ B t*B (m^L*r) [MOD m*d] := by
  have hh := scaled_digit hm hstep hd (scaled_initial (m:=m) h0 h) r hr
  have hh' := scaled_zeros hm hstep hd hh L
  have hdiv : ((m*d:ℕ):ℤ) ∣ (B (m^L*(m*t+r)):ℤ)-((B t*B (m^L*r):ℕ):ℤ) := by
    simpa using hh'.1
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdiv))

end
end MaryReset
