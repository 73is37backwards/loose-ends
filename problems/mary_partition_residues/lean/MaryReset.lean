module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open Polynomial
namespace MaryReset
noncomputable section
abbrev Poly := Polynomial ℤ

def T (m : ℤ) (H G P : Poly) : Poly :=
  C m * (P.comp (X*H)).divX + G*(P.comp (X*H))

def Near (K : ℕ) (d : ℤ) (P : Poly) : Prop :=
  ∃ Q R : Poly, P=X^K*Q+C d*R

theorem near_add {K d} {P Q : Poly} (hP : Near K d P) (hQ : Near K d Q) :
    Near K d (P+Q) := by
  obtain ⟨A,B,rfl⟩ := hP
  obtain ⟨C',D,rfl⟩ := hQ
  exact ⟨A+C',B+D,by ring⟩

theorem near_scale {K d} (a : ℤ) {P : Poly} (h : Near K d P) :
    Near K d (Polynomial.C a * P) := by
  obtain ⟨Q,R,rfl⟩ := h
  exact ⟨C a*Q,C a*R,by ring⟩

theorem near_high (K : ℕ) (d : ℤ) (Q : Poly) : Near K d (X^K*Q) :=
  ⟨Q,0,by simp⟩

theorem near_mul (K : ℕ) (d : ℤ) (Q : Poly) : Near K d (C d*Q) :=
  ⟨0,Q,by simp⟩

theorem T_add (m : ℤ) (H G P Q : Poly) :
    T m H G (P+Q)=T m H G P+T m H G Q := by
  simp [T,add_comp,divX_add,mul_add]
  ring

theorem T_scale (m a : ℤ) (H G P : Poly) :
    T m H G (C a*P)=C a*T m H G P := by
  rw [T,T,mul_comp,C_comp,divX_C_mul]
  ring

theorem T_high (m : ℤ) (H G Q : Poly) (k : ℕ) :
    T m H G (X^(k+1)*Q) =
      X^k * (C m * H^(k+1)*Q.comp (X*H)) +
      X^(k+1) * (G*H^(k+1)*Q.comp (X*H)) := by
  have hc : ((X^(k+1)*Q).comp (X*H)) = X*(X^k*H^(k+1)*Q.comp (X*H)) := by
    rw [mul_comp,pow_comp,X_comp,mul_pow,pow_succ X]
    ring
  have hd (P : Poly) : (X*P).divX=P := by ext n; simp [coeff_divX,coeff_X_mul]
  rw [T,hc,hd]
  rw [pow_succ X]
  ring

theorem T_preserve_high (m d : ℤ) (H G Q : Poly) (K : ℕ)
    (hH : H.coeff 0=m) (hd : d ∣ m^(K+2)) :
    Near (K+1) d (T m H G (X^(K+1)*Q)) := by
  rw [T_high]
  let L : Poly := C m*H^(K+1)*Q.comp (X*H)
  have hc : L.coeff 0=m^(K+2)*(Q.comp (X*H)).coeff 0 := by
    have hE : H.eval 0=m := by rwa [← coeff_zero_eq_eval_zero]
    simp only [L,coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_pow,hE]
    rw [pow_succ]
    ring
  have hC : d ∣ L.coeff 0 := hc ▸ dvd_mul_of_dvd_left hd _
  obtain ⟨z,hz⟩ := hC
  have hsplit : L=X*L.divX+C d*C z := by
    rw [← C_mul,← hz,X_mul_divX_add]
  change Near (K+1) d (X^K*L+X^(K+1)*(G*H^(K+1)*Q.comp (X*H)))
  rw [hsplit]
  refine ⟨L.divX+(G*H^(K+1)*Q.comp (X*H)),X^K*C z,?_⟩
  rw [pow_succ X]
  ring


theorem T_preserve (m d : ℤ) (H G P : Poly) (K : ℕ)
    (hH : H.coeff 0=m) (hd : d ∣ m^(K+2))
    (h : Near (K+1) d P) : Near (K+1) d (T m H G P) := by
  obtain ⟨Q,R,rfl⟩ := h
  rw [T_add,T_scale]
  exact near_add (T_preserve_high m d H G Q K hH hd) (near_mul _ _ _)

/-- Increasing filtration modulo a common divisor of m and the constant term of G. -/
theorem T_raise_high (m p : ℤ) (H G Q : Poly) (k : ℕ)
    (hm : p ∣ m) (hg : p ∣ G.coeff 0) :
    Near (k+1) p (T m H G (X^k*Q)) := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hg
  have hc : ((X^k*Q).comp (X*H)) = X^k*H^k*Q.comp (X*H) := by
    rw [mul_comp,pow_comp,X_comp,mul_pow]
  let L : Poly := H^k*Q.comp (X*H)
  have hc' : ((X^k*Q).comp (X*H)) = X^k*L := by rw [hc]; simp [L,mul_assoc]
  have hG : G=X*G.divX+C p*C b := by rw [← C_mul,← hb,X_mul_divX_add]
  rw [T,hc',ha,C_mul]
  refine ⟨G.divX*L, C a*(X^k*L).divX+C b*(X^k*L),?_⟩
  nth_rw 1 [hG]
  rw [pow_succ X]
  ring

theorem T_raise (m p : ℤ) (H G P : Poly) (k : ℕ)
    (hm : p ∣ m) (hg : p ∣ G.coeff 0) (h : Near k p P) :
    Near (k+1) p (T m H G P) := by
  obtain ⟨Q,R,rfl⟩ := h
  rw [T_add,T_scale]
  exact near_add (T_raise_high m p H G Q k hm hg) (near_mul _ _ _)

def iter (m : ℤ) (H G : Poly) (n : ℕ) (P : Poly) : Poly :=
  match n with
  | 0 => P
  | n+1 => T m H G (iter m H G n P)

theorem iter_add (m : ℤ) (H G P Q : Poly) (n : ℕ) :
    iter m H G n (P+Q)=iter m H G n P+iter m H G n Q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter,ih,T_add]

theorem iter_scale (m a : ℤ) (H G P : Poly) (n : ℕ) :
    iter m H G n (C a*P)=C a*iter m H G n P := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter,ih,T_scale]

theorem iter_join (m : ℤ) (H G P : Poly) (a b : ℕ) :
    iter m H G (a+b) P=iter m H G b (iter m H G a P) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change T m H G (iter m H G (a+b) P) = T m H G (iter m H G b (iter m H G a P))
    rw [ih]

theorem iter_preserve (m d : ℤ) (H G P : Poly) (K n : ℕ)
    (hH : H.coeff 0=m) (hd : d ∣ m^(K+2)) (h : Near (K+1) d P) :
    Near (K+1) d (iter m H G n P) := by
  induction n with
  | zero => exact h
  | succ n ih => exact T_preserve m d H G _ K hH hd ih

theorem iter_raise (m p : ℤ) (H G P : Poly) (n : ℕ)
    (hm : p ∣ m) (hg : p ∣ G.coeff 0) :
    Near n p (iter m H G n P) := by
  induction n with
  | zero => exact ⟨P,0,by simp [iter]⟩
  | succ n ih => exact T_raise m p H G _ n hm hg ih


theorem iter_partial (m d p : ℤ) (H G P : Poly) (K E : ℕ)
    (hH : H.coeff 0=m) (hd : d ∣ m^(K+2))
    (hm : p ∣ m) (hg : p ∣ G.coeff 0) :
    ∃ Q R S : Poly, iter m H G ((K+1)*E) P =
      X^(K+1)*Q+C d*R+C (p^E)*S := by
  induction E with
  | zero => exact ⟨0,0,P,by simp [iter]⟩
  | succ E ih =>
    obtain ⟨Q,R,S,h⟩ := ih
    rw [Nat.mul_succ,iter_join,h,iter_add,iter_add,iter_scale,iter_scale]
    obtain ⟨Q',R',hQ⟩ :=
      iter_preserve m d H G (X^(K+1)*Q) K (K+1) hH hd (near_high _ _ _)
    have hS' := iter_raise m p H G S (K+1) hm hg
    obtain ⟨S',U,hS⟩ := hS'
    rw [hQ,hS]
    refine ⟨Q'+C (p^E)*S',R'+iter m H G (K+1) R,U,?_⟩
    rw [pow_succ p,C_mul]
    ring

theorem iter_reset (m d p : ℤ) (H G P : Poly) (K E : ℕ)
    (hH : H.coeff 0=m) (hd : d ∣ m^(K+2))
    (hm : p ∣ m) (hg : p ∣ G.coeff 0) (hpow : d ∣ p^E) :
    Near (K+1) d (iter m H G ((K+1)*E) P) := by
  obtain ⟨Q,R,S,h⟩ := iter_partial m d p H G P K E hH hd hm hg
  obtain ⟨a,ha⟩ := hpow
  rw [h,ha,C_mul]
  exact ⟨Q,R+C a*S,by ring⟩

theorem near_coeff {K : ℕ} {d : ℤ} {P : Poly}
    (h : Near K d P) {n : ℕ} (hn : n<K) : d ∣ P.coeff n := by
  obtain ⟨Q,R,rfl⟩ := h
  have hh : (X^K*Q).coeff n=0 := (X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hn
  rw [coeff_add,hh,zero_add,coeff_C_mul]
  exact dvd_mul_right _ _


theorem gcd_pow_dvd (m d E : ℕ) (hm : m≠0) (hd : d≠0) (hE : 1≤E)
    (h : d ∣ m^E) : d ∣ (d.gcd m)^E := by
  have hg : d.gcd m ≠ 0 := by
    intro hz
    have hh := Nat.gcd_dvd_left d m
    rw [hz] at hh
    exact hd (Nat.zero_dvd.mp hh)
  have he := (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hm)).2 h
  apply (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hg)).1
  intro q
  specialize he q
  rw [Nat.factorization_pow] at he ⊢
  rw [Nat.factorization_gcd hd hm]
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.inf_apply] at he ⊢
  rcases le_total (d.factorization q) (m.factorization q) with hq|hq
  · rw [min_eq_left hq]
    exact Nat.le_mul_of_pos_left (d.factorization q) (by omega : 0<E)
  · rwa [min_eq_right hq]

end
end MaryReset
