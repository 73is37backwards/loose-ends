module

public import problems.dfpp_nearly_ramsey_triangles.lean.analytic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Find

/-! A reduced planar basis, covering radius, short integral normal, and rounding on a fixed lattice line. -/

@[expose] public section


namespace NearlyRamseyLattice

abbrev Vec := ℝ×ℝ

def norm2 (u : Vec) : ℝ := u.1^2+u.2^2
def det2 (u v : Vec) : ℝ := u.1*v.2-u.2*v.1
def dot2 (u v : Vec) : ℝ := u.1*v.1+u.2*v.2
def diff (u v : Vec) : Vec := (u.1-v.1,u.2-v.2)
def lin (u v : Vec) (i j : ℤ) : Vec :=
  ((i:ℝ)*u.1+(j:ℝ)*v.1,(i:ℝ)*u.2+(j:ℝ)*v.2)

private theorem lagrange (u v : Vec) :
    norm2 u * norm2 v = dot2 u v ^ 2 + det2 u v ^ 2 := by
  unfold norm2 dot2 det2
  ring

private theorem round_dot (u v : Vec) (U : 0 < norm2 u) :
    let k := round (dot2 u v/norm2 u)
    dot2 u (lin u v (-k) 1)^2 ≤ norm2 u ^ 2 / 4 := by
  let k := round (dot2 u v/norm2 u)
  have eq : dot2 u (lin u v (-k) 1) = norm2 u*(dot2 u v/norm2 u-(k:ℝ)) := by
    rw [mul_sub,mul_comm (norm2 u),div_mul_cancel₀ _ (ne_of_gt U)]
    unfold dot2 lin norm2
    push_cast
    ring
  change dot2 u (lin u v (-k) 1)^2 ≤ _
  rw [eq,mul_pow]
  have b : (dot2 u v/norm2 u-(k:ℝ))^2 ≤ (1/2:ℝ)^2 := (sq_le_sq.mpr (by
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2)]
    exact abs_sub_round _))
  calc
    _ ≤ norm2 u ^ 2 * (1/2:ℝ)^2 := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = _ := by ring

theorem short_bound (u v : Vec) (U : 0 < norm2 u)
    (short : ∀ i j : ℤ, i≠0 ∨ j≠0 → norm2 u ≤ norm2 (lin u v i j)) :
    3*norm2 u^2 ≤ 4*det2 u v^2 := by
  let k := round (dot2 u v/norm2 u)
  have S := short (-k) 1 (Or.inr (by norm_num))
  have M := mul_le_mul_of_nonneg_left S U.le
  have E := lagrange u (lin u v (-k) 1)
  have D : det2 u (lin u v (-k) 1)=det2 u v := by
    unfold det2 lin
    push_cast
    ring
  rw [D] at E
  have R := round_dot u v U
  change dot2 u (lin u v (-k) 1)^2 ≤ _ at R
  nlinarith only [M,E,R]

theorem covering_bound (u v p : Vec) (U : 0 < norm2 u) (D : 0 < det2 u v)
    (short : ∀ i j : ℤ, i≠0 ∨ j≠0 → norm2 u ≤ norm2 (lin u v i j)) :
    ∃ i j : ℤ, 12*norm2 u*norm2 (diff p (lin u v i j)) ≤ 7*det2 u v^2 := by
  let j := round (det2 u p/det2 u v)
  let r := diff p (lin u v 0 j)
  let i := round (dot2 u r/norm2 u)
  let s := diff p (lin u v i j)
  have S := short_bound u v U short
  have ed : det2 u s = det2 u v*(det2 u p/det2 u v-(j:ℝ)) := by
    rw [mul_sub,mul_comm (det2 u v),div_mul_cancel₀ _ (ne_of_gt D)]
    unfold s diff lin det2
    ring
  have ep : dot2 u s = norm2 u*(dot2 u r/norm2 u-(i:ℝ)) := by
    rw [mul_sub,mul_comm (norm2 u),div_mul_cancel₀ _ (ne_of_gt U)]
    unfold s r diff lin dot2 norm2
    simp only [Int.cast_zero]
    ring
  have bd : det2 u s ^2 ≤ det2 u v ^2 / 4 := by
    rw [ed,mul_pow]
    have b : (det2 u p/det2 u v-(j:ℝ))^2 ≤ (1/2:ℝ)^2 := (sq_le_sq.mpr (by
      rw [abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2)]
      exact abs_sub_round _))
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans (by ring_nf; rfl)
  have bp : dot2 u s ^2 ≤ norm2 u ^2 / 4 := by
    rw [ep,mul_pow]
    have b : (dot2 u r/norm2 u-(i:ℝ))^2 ≤ (1/2:ℝ)^2 := (sq_le_sq.mpr (by
      rw [abs_of_nonneg (by norm_num : 0 ≤ (1:ℝ)/2)]
      exact abs_sub_round _))
    exact (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans (by ring_nf; rfl)
  have W := lagrange u s
  exact ⟨i,j,by change 12*norm2 u*norm2 s ≤ _; nlinarith only [W,bd,bp,S]⟩

end NearlyRamseyLattice


namespace NearlyRamseyLattice

abbrev IVec := ℤ×ℤ
def inorm2 (u : IVec) : ℤ := u.1^2+u.2^2
def idet2 (u v : IVec) : ℤ := u.1*v.2-u.2*v.1
def ilin (u v : IVec) (i j : ℤ) : IVec :=
  (i*u.1+j*v.1,i*u.2+j*v.2)

private theorem inorm_nonneg (u : IVec) : 0 ≤ inorm2 u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem inorm_pos_of_lin (U V : IVec) (D : idet2 U V ≠ 0) (i j : ℤ) (nz : i≠0 ∨ j≠0) :
    0 < inorm2 (ilin U V i j) := by
  let X := ilin U V i j
  change 0 < inorm2 X
  by_contra! h
  have E : inorm2 X=0 := le_antisymm h (inorm_nonneg X)
  have f : X.1^2=0 := by unfold inorm2 at E; nlinarith only [E,sq_nonneg X.1,sq_nonneg X.2]
  have g : X.2^2=0 := by unfold inorm2 at E; nlinarith only [E,sq_nonneg X.1,sq_nonneg X.2]
  change (i*U.1+j*V.1)^2=0 at f
  change (i*U.2+j*V.2)^2=0 at g
  have fx : i*U.1+j*V.1=0 := (mul_eq_zero.mp (by simpa only [pow_two] using f)).elim id id
  have gy : i*U.2+j*V.2=0 := (mul_eq_zero.mp (by simpa only [pow_two] using g)).elim id id
  have I : i * (idet2 U V)=0 := by
    unfold idet2
    linear_combination V.2*fx-V.1*gy
  have J : j * (idet2 U V)=0 := by
    unfold idet2
    linear_combination U.1*gy-U.2*fx
  rcases nz with h|h
  · exact (mul_ne_zero h D) I
  · exact (mul_ne_zero h D) J

theorem shortest_basis (U V : IVec) (D : idet2 U V≠0) :
    ∃ (u v : IVec), idet2 u v = idet2 U V ∧ 0 < inorm2 u ∧
      (∀ X : IVec, (∃ i j : ℤ, X=ilin U V i j) ↔ ∃ i j : ℤ, X=ilin u v i j) ∧
      ∀ i j : ℤ, i≠0 ∨ j≠0 → inorm2 u ≤ inorm2 (ilin u v i j) := by
  classical
  let P (n : ℕ) := ∃ i j : ℤ, (i≠0 ∨ j≠0) ∧ (inorm2 (ilin U V i j)).toNat=n
  have hP : ∃ n, P n :=
    ⟨(inorm2 (ilin U V 1 0)).toNat,1,0,Or.inl (by norm_num),rfl⟩
  obtain ⟨i,j,nz,hn⟩ := Nat.find_spec hP
  let u := ilin U V i j
  have up : 0 < inorm2 u := inorm_pos_of_lin U V D i j nz
  have minU (a b : ℤ) (ab : a≠0 ∨ b≠0) : inorm2 u ≤ inorm2 (ilin U V a b) := by
    have H := Nat.find_min' hP (show P (inorm2 (ilin U V a b)).toNat from ⟨a,b,ab,rfl⟩)
    rw [← hn] at H
    have H' := Int.ofNat_le.mpr H
    simpa only [Int.toNat_of_nonneg (inorm_nonneg _)] using H'
  have g1 : Int.gcd i j=1 := by
    by_contra N
    have g0 : 0 < Int.gcd i j := by
      rcases nz with h|h
      · exact Int.gcd_pos_of_ne_zero_left _ h
      · exact Int.gcd_pos_of_ne_zero_right _ h
    obtain ⟨i',j',J,Ie,Je⟩ := Int.exists_gcd_one g0
    have z' : i'≠0 ∨ j'≠0 := by
      by_contra! z
      rw [z.1,zero_mul] at Ie
      rw [z.2,zero_mul] at Je
      exact nz.elim (fun h => h Ie) (fun h => h Je)
    have H := minU i' j' z'
    have r := inorm_pos_of_lin U V D i' j' z'
    have G : 2 ≤ (Int.gcd i j : ℤ) := by exact_mod_cast (show 2 ≤ Int.gcd i j by omega)
    have normE : inorm2 u = (Int.gcd i j : ℤ)^2 * inorm2 (ilin U V i' j') := by
      calc
        inorm2 u = inorm2 (ilin U V (i'*(Int.gcd i j : ℤ)) (j'*(Int.gcd i j : ℤ))) :=
          congrArg inorm2 (congrArg₂ (ilin U V) Ie Je)
        _ = _ := by unfold inorm2 ilin; ring
    have g2 : 4 ≤ (Int.gcd i j : ℤ)^2 := by
      calc
        4 = (2:ℤ)*2 := by norm_num
        _ ≤ (Int.gcd i j : ℤ)*(Int.gcd i j : ℤ) := mul_le_mul G G (by norm_num) (Int.natCast_nonneg _)
        _ = _ := by ring
    rw [normE] at H
    have Q := mul_le_mul_of_nonneg_right g2 r.le
    linarith only [Q,H,r]
  let a := Int.gcdA i j
  let b := Int.gcdB i j
  have bez : i*a+j*b=1 := by
    have B := Int.gcd_eq_gcd_ab i j
    rw [g1] at B
    exact B.symm
  let v := ilin U V (-b) a
  have detE : idet2 u v=idet2 U V := by
    unfold u v ilin idet2
    linear_combination (U.1*V.2-U.2*V.1)*bez
  have same (X : IVec) : (∃ i j : ℤ, X=ilin U V i j) ↔ ∃ i j : ℤ, X=ilin u v i j := by
    constructor
    · rintro ⟨k,l,rfl⟩
      refine ⟨a*k+b*l,-j*k+i*l,?_⟩
      apply Prod.ext <;> unfold u v ilin <;> dsimp
      · linear_combination -(k*U.1+l*V.1)*bez
      · linear_combination -(k*U.2+l*V.2)*bez
    · rintro ⟨k,l,rfl⟩
      refine ⟨k*i-l*b,k*j+l*a,?_⟩
      apply Prod.ext <;> unfold u v ilin <;> dsimp <;> ring
  refine ⟨u,v,detE,up,same,?_⟩
  intro k l kl
  obtain ⟨x,y,E⟩ := (same (ilin u v k l)).2 ⟨k,l,rfl⟩
  rw [E]
  apply minU
  by_contra! h
  rw [h.1,h.2,show ilin U V 0 0=(0,0) by simp [ilin]] at E
  have Duv : idet2 u v ≠ 0 := by rwa [detE]
  have K := inorm_pos_of_lin u v Duv k l kl
  rw [E] at K
  norm_num [inorm2] at K

end NearlyRamseyLattice


namespace NearlyRamseyLattice

private theorem abs_lt_of_sq_lt {x r : ℝ} (r0 : 0 ≤ r) (H : x^2 < r^2) : |x|<r := by
  by_contra! h
  exact (not_le_of_gt H) (sq_le_sq.mpr (by rwa [abs_of_nonneg r0]))

theorem disk_safe (x y : ℝ) (H : (7/20-x)^2+(7/20-y)^2 < 1/51) : Safe x y := by
  have P : |7/20-x| < (1499:ℝ)/10000 := abs_lt_of_sq_lt (by norm_num)
    (by nlinarith only [H,sq_nonneg (7/20-y : ℝ)])
  have Q : |7/20-y| < (1499:ℝ)/10000 := abs_lt_of_sq_lt (by norm_num)
    (by nlinarith only [H,sq_nonneg (7/20-x : ℝ)])
  have R : |(7/20-x)+(7/20-y)| < (1998:ℝ)/10000 := abs_lt_of_sq_lt (by norm_num)
    (by nlinarith only [H,sq_nonneg ((7/20-x)-(7/20-y) : ℝ)])
  exact ⟨by linarith only [(abs_lt.mp P).1], by linarith only [(abs_lt.mp Q).1],
    by linarith only [(abs_lt.mp R).2]⟩

noncomputable def rescale (q : ℤ) (u : IVec) : Vec := ((u.1:ℝ)/q,(u.2:ℝ)/q)

theorem rescale_lin (q : ℤ) (u v : IVec) (i j : ℤ) :
    rescale q (ilin u v i j) = lin (rescale q u) (rescale q v) i j := by
  apply Prod.ext <;> unfold rescale ilin lin <;> push_cast <;> ring

theorem norm_rescale (q : ℤ) (u : IVec) :
    norm2 (rescale q u) = (inorm2 u : ℝ)/(q:ℝ)^2 := by
  unfold norm2 rescale inorm2
  push_cast
  ring

theorem det_rescale {q : ℤ} (q0 : q≠0) (u v : IVec) (D : idet2 u v=q) :
    det2 (rescale q u) (rescale q v) = 1/(q:ℝ) := by
  have D' : (u.1:ℝ)*v.2-(u.2:ℝ)*v.1=q := by exact_mod_cast D
  have q0' : (q:ℝ)≠0 := by exact_mod_cast q0
  unfold det2 rescale
  dsimp only
  field_simp
  nlinarith only [D']

theorem small_normal {q : ℤ} (q0 : 0 < q) (u v : IVec) (D : idet2 u v=q)
    (U : 0 < inorm2 u) (minU : ∀ i j : ℤ, i≠0 ∨ j≠0 → inorm2 u ≤ inorm2 (ilin u v i j))
    (avoid : ∀ i j : ℤ, ¬Safe (rescale q (ilin u v i j)).1 (rescale q (ilin u v i j)).2) :
    u.1^2+u.2^2 ≤ 29 := by
  have qr : 0 < (q:ℝ) := by exact_mod_cast q0
  have ur : 0 < (inorm2 u : ℝ) := by exact_mod_cast U
  have D' := det_rescale (ne_of_gt q0) u v D
  have U' : 0 < norm2 (rescale q u) := by rw [norm_rescale]; positivity
  have minU' (i j : ℤ) (nz : i≠0 ∨ j≠0) :
       norm2 (rescale q u) ≤ norm2 (lin (rescale q u) (rescale q v) i j) := by
    rw [←rescale_lin,norm_rescale,norm_rescale]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast minU i j nz
  obtain ⟨i,j,H⟩ := covering_bound (rescale q u) (rescale q v) (7/20,7/20) U'
    (by rw [D']; positivity) minU'
  rw [←rescale_lin,D',norm_rescale] at H
  let X := rescale q (ilin u v i j)
  have lower : (1:ℝ)/51 ≤ norm2 (diff (7/20,7/20) X) := by
    by_contra! K
    have H' := disk_safe X.1 X.2 K
    exact avoid i j H'
  change 12*((inorm2 u:ℝ)/(q:ℝ)^2)*norm2 (diff (7/20,7/20) X) ≤ 7*(1/(q:ℝ))^2 at H
  have M := mul_le_mul_of_nonneg_left lower (show 0 ≤ 12*((inorm2 u:ℝ)/(q:ℝ)^2) by positivity)
  have K := M.trans H
  have K' := mul_le_mul_of_nonneg_right K (sq_nonneg (q:ℝ))
  have L : (12*((inorm2 u:ℝ)/(q:ℝ)^2)*(1/51))*(q:ℝ)^2=12*(inorm2 u:ℝ)/51 := by
    field_simp
  have R : 7*(1/(q:ℝ))^2*(q:ℝ)^2=7 := by field_simp
  rw [L,R] at K'
  have I : (inorm2 u:ℝ) < 30 := by linarith only [K']
  have ZI : inorm2 u < (30:ℤ) := by exact_mod_cast I
  unfold inorm2 at ZI
  omega

end NearlyRamseyLattice


namespace NearlyRamseyLattice

private theorem tangential (m n X Y : ℝ) (nz : m≠0 ∨ n≠0) (h : m*X+n*Y=0) :
    ∃ s : ℝ, X=s*n ∧ Y= -s*m := by
  by_cases hn : n=0
  · have hm := nz.resolve_right (fun h => h hn)
    simp only [hn,zero_mul,add_zero] at h
    have H := (mul_eq_zero.mp h).resolve_left hm
    refine ⟨-Y/m,by simp [hn,H],?_⟩
    field_simp
  · refine ⟨X/n,(div_mul_cancel₀ _ hn).symm,?_⟩
    rw [show -(X/n)*m=(-X*m)/n by ring]
    apply (eq_div_iff hn).2
    nlinarith only [h]

private theorem round_scaled {q : ℤ} (q99 : 99 ≤ q) (s : ℝ) :
    let i := round (s*(q:ℝ))
    |(i:ℝ)/(q:ℝ)-s|≤(1:ℝ)/198 := by
  let i := round (s*(q:ℝ))
  have Q : 99 ≤ (q:ℝ) := by exact_mod_cast q99
  have P : 0 < (q:ℝ) := by linarith only [Q]
  have C : |(i:ℝ)-s*(q:ℝ)| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round _
  change |(i:ℝ)/(q:ℝ)-s|≤_
  rw [show (i:ℝ)/(q:ℝ)-s=((i:ℝ)-s*(q:ℝ))/(q:ℝ) by field_simp,abs_div,abs_of_pos P]
  exact (div_le_div_of_nonneg_right C P.le).trans (by
    apply (div_le_iff₀ P).mpr
    linarith only [Q])

theorem slice_safe {q : ℤ} (q99 : 99 ≤ q) (u v : IVec) (D : idet2 u v=q)
    (j : ℤ) (x y : ℝ)
    (E : (-(u.2:ℝ))*x+(u.1:ℝ)*y=j)
    (X : x+|(u.1:ℝ)|/198 < 9/20)
    (Y : y+|-(u.2:ℝ)|/198 < 9/20)
    (XY : 11/20 < x+y-|(u.1:ℝ)-(-(u.2:ℝ))|/198) :
    ∃ i : ℤ, Safe (rescale q (ilin u v i j)).1 (rescale q (ilin u v i j)).2 := by
  let m := -(u.2:ℝ)
  let n := (u.1:ℝ)
  let V := rescale q v
  have q0 : q≠0 := by omega
  have q0' : (q:ℝ)≠0 := by exact_mod_cast q0
  have P : m*V.1+n*V.2=1 := by
    have Dr : (u.1:ℝ)*(v.2:ℝ)-(u.2:ℝ)*(v.1:ℝ)=q := by exact_mod_cast D
    unfold m n V rescale
    dsimp only
    field_simp
    linarith only [Dr]
  have nz : m≠0 ∨ n≠0 := by
    by_contra! h
    rw [h.1,h.2,zero_mul,zero_mul,add_zero] at P
    norm_num at P
  have J : m*(x-(j:ℝ)*V.1)+n*(y-(j:ℝ)*V.2)=0 := by
    change m*x+n*y=j at E
    linear_combination E-(j:ℝ)*P
  obtain ⟨s,Sx,Sy⟩ := tangential m n _ _ nz J
  let i := round (s*(q:ℝ))
  let t := (i:ℝ)/(q:ℝ)-s
  have T : |t|≤(1:ℝ)/198 := round_scaled q99 s
  have ex : (rescale q (ilin u v i j)).1 = x+t*n := by
    rw [rescale_lin]
    unfold t n lin rescale
    have Sx' : x-(j:ℝ)*((v.1:ℝ)/q)=s*(u.1:ℝ) := Sx
    dsimp only
    linear_combination -Sx'
  have ey : (rescale q (ilin u v i j)).2 = y-t*m := by
    rw [rescale_lin]
    unfold t m lin rescale
    have Sy' : y-(j:ℝ)*((v.2:ℝ)/q)= -s*(-(u.2:ℝ)) := Sy
    dsimp only
    linear_combination -Sy'
  refine ⟨i,?_⟩
  rw [ex,ey]
  have B (z : ℝ) : |t*z|≤|z|/198 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right T (abs_nonneg _)).trans (by ring_nf; rfl)
  have ex1 := (le_abs_self (t*n)).trans (B n)
  have ey1 := (le_abs_self (t*(-m))).trans (B (-m))
  rw [abs_neg] at ey1
  have es1 := (abs_le.mp (B (n-m))).1
  change x+|n|/198 < 9/20 at X
  change y+|m|/198 < 9/20 at Y
  change 11/20 < x+y-|n-m|/198 at XY
  exact ⟨by linarith only [X,ex1],by nlinarith only [Y,ey1],by nlinarith only [XY,es1]⟩

end NearlyRamseyLattice
