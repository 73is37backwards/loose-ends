module

public import problems.dfpp_nearly_ramsey_triangles.lean.finite
public import problems.dfpp_nearly_ramsey_triangles.lean.geometry

/-! Integer basis, primitive reduction, and the rational safety theorem for every denominator. -/

@[expose] public section


namespace NearlyRamseyLattice

/-- On scaling by the common denominator, a primitive cyclic extension of
`ℤ²` has a basis of determinant exactly that denominator. -/
theorem int_basis (q A B : ℤ) (hq : 0 < q)
    (prim : Int.gcd A (Int.gcd B q : ℤ) = 1) :
    ∃ (U V : ℤ × ℤ), U.1 * V.2 - U.2 * V.1 = q ∧
      (∀ X : ℤ × ℤ, (∃ i j t : ℤ, X = (q*i + A*t, q*j + B*t)) ↔
        ∃ k l : ℤ, X = (k*U.1 + l*V.1, k*U.2 + l*V.2)) := by
  let g : ℤ := Int.gcd B q
  let q' : ℤ := q / g
  let b' : ℤ := B / g
  let r : ℤ := Int.gcdA B q
  let s : ℤ := Int.gcdB B q
  let a : ℤ := Int.gcdA A g
  let c : ℤ := Int.gcdB A g
  have gpos : 0 < g := by
    change 0 < (Int.gcd B q : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_right B (ne_of_gt hq)
  have hq' : q' * g = q := Int.ediv_mul_cancel (Int.gcd_dvd_right B q)
  have hb' : b' * g = B := Int.ediv_mul_cancel (Int.gcd_dvd_left B q)
  have hbez : B * r + q * s = g := (Int.gcd_eq_gcd_ab B q).symm
  have habez : A * a + g * c = 1 := by
    have H := (Int.gcd_eq_gcd_ab A g).symm
    rw [show Int.gcd A g = 1 from prim] at H
    exact H
  have hbq : b' * r + q' * s = 1 := by
    apply mul_left_cancel₀ (ne_of_gt gpos)
    linear_combination r*hb' + s*hq' + hbez
  refine ⟨(q', 0), (A * r, g), ?_, ?_⟩
  · simpa using hq'
  · intro X
    constructor
    · rintro ⟨i,j,t,rfl⟩
      let l := q' * j + b' * t
      let z := t - r*l
      let w := j - s*l
      have hy : l*g = q*j+B*t := by
        dsimp [l]
        linear_combination j*hq' + t*hb'
      have hzero : q'*w+b'*z = 0 := by
        dsimp [w,z]
        linear_combination -l*hbq
      have ht : z = q' * (s*z-r*w) := by
        linear_combination -z*hbq + r*hzero
      refine ⟨g*i+A*(s*z-r*w),l,Prod.ext ?_ ?_⟩
      · change q*i+A*t = (g*i+A*(s*z-r*w))*q'+l*(A*r)
        linear_combination -i*hq' + A*ht
      · simp only [mul_zero, zero_add]
        exact hy.symm
    · rintro ⟨k,l,rfl⟩
      refine ⟨k*c, l*s - k*b'*a, l*r + k*q'*a, Prod.ext ?_ ?_⟩
      · change k*q'+l*(A*r) = q*(k*c)+A*(l*r+k*q'*a)
        linear_combination -k*q'*habez + k*c*hq'
      · simp only [mul_zero, zero_add]
        linear_combination -l*hbez - (k*b'*a)*hq' + (k*q'*a)*hb'

/-- Simultaneously cancel the common gcd of the integer numerator pair and
the positive denominator.  No sign or nonzero assumption on either numerator. -/
theorem int_primitive_reduce (q A B : ℤ) (hq : 0 < q) :
    ∃ g Q AA BB : ℤ, 0 < g ∧ 0 < Q ∧ q = g*Q ∧ A = g*AA ∧ B = g*BB ∧
      Int.gcd AA (Int.gcd BB Q : ℤ) = 1 := by
  let d : ℕ := Int.gcd B q
  let e : ℕ := Int.gcd A (d : ℤ)
  let g : ℤ := e
  have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_right B (ne_of_gt hq)
  have hde : (d : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
  have hepos : 0 < e := Int.gcd_pos_of_ne_zero_right A hde
  have hgpos : 0 < g := by
    change 0 < (e : ℤ)
    exact_mod_cast hepos
  have hgA : g ∣ A := Int.gcd_dvd_left A d
  have hgd : g ∣ (d : ℤ) := Int.gcd_dvd_right A d
  have hgB : g ∣ B := hgd.trans (Int.gcd_dvd_left B q)
  have hgq : g ∣ q := hgd.trans (Int.gcd_dvd_right B q)
  let Q := q/g
  let AA := A/g
  let BB := B/g
  have eqQ : q = g*Q := by rw [mul_comm]; exact (Int.ediv_mul_cancel hgq).symm
  have eqA : A = g*AA := by rw [mul_comm]; exact (Int.ediv_mul_cancel hgA).symm
  have eqB : B = g*BB := by rw [mul_comm]; exact (Int.ediv_mul_cancel hgB).symm
  have hQ : 0 < Q := by
    have hprod : 0 < g*Q := eqQ ▸ hq
    exact pos_of_mul_pos_right hprod hgpos.le
  have ha : g.natAbs = e := by simp [g]
  have hD : d = e * Int.gcd BB Q := by
    change Int.gcd B q = _
    rw [eqB, eqQ, Int.gcd_mul_left, ha]
  have hD' : (d : ℤ) = g * (Int.gcd BB Q : ℤ) := by
    change (d : ℤ) = (e : ℤ) * (Int.gcd BB Q : ℤ)
    exact_mod_cast hD
  have hE : e = e * Int.gcd AA (Int.gcd BB Q : ℤ) := by
    change Int.gcd A (d : ℤ) = _
    rw [eqA, hD', Int.gcd_mul_left, ha]
  refine ⟨g,Q,AA,BB,hgpos,hQ,eqQ,eqA,eqB,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hepos
  simpa using hE.symm


end NearlyRamseyLattice


namespace NearlyRamseyLattice

private theorem half_of_integral (z : ℤ) (r : ℝ) (r0 : 0 < r) (r1 : r < 1)
    (coef : z=1 ∨ z=2 ∨ z= -1 ∨ z= -2) (H : ∃ k : ℤ, (z:ℝ)*r=k) :
    r=1/2 := by
  obtain ⟨k,E⟩ := H
  have B : -(2:ℝ) < (k:ℝ) ∧ (k:ℝ) < 2 := by
    rcases coef with rfl|rfl|rfl|rfl <;> norm_num at E <;> constructor <;> linarith only [r0,r1,E]
  have low : -2 < k := by exact_mod_cast B.1
  have high : k < 2 := by exact_mod_cast B.2
  interval_cases k <;> rcases coef with rfl|rfl|rfl|rfl <;> norm_num at E <;> linarith only [r0,r1,E]

private theorem exceptional_exclusion (m n : ℤ) (a b : ℝ)
    (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ 1-a-b) (off : ¬ListedPair a b)
    (int : ∃ k : ℤ, (m:ℝ)*a+(n:ℝ)*b=k) :
    ¬ExceptionalNormal m n := by
  intro e
  have A : a < 1/2 := by linarith only [pa,hab,hbc]
  have B : b < 1/2 := by linarith only [pa,hbc]
  rcases e with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  · have K : ∃ k : ℤ, (n:ℝ)*b=k := by simpa using int
    have H := half_of_integral n b (pa.trans_le hab) (by linarith only [B]) z K
    linarith only [H,B]
  · have K : ∃ k : ℤ, (m:ℝ)*a=k := by simpa using int
    have H := half_of_integral m a pa (by linarith only [A]) z K
    linarith only [H,A]
  · have K : ∃ k : ℤ, (m:ℝ)*(a+b)=k := by simpa only [mul_add] using int
    have H := half_of_integral m (a+b) (by linarith only [pa,hab])
      (by linarith only [pa,hab,hbc]) z K
    exact off (Or.inl H)

theorem safety_large (q A B : ℤ) (q99 : 99 ≤ q)
    (prim : Int.gcd A (Int.gcd B q : ℤ)=1)
    (pa : 0 < (A:ℝ)/q) (hab : (A:ℝ)/q ≤ (B:ℝ)/q)
    (hbc : (B:ℝ)/q ≤ 1-(A:ℝ)/q-(B:ℝ)/q)
    (off : ¬ListedPair ((A:ℝ)/q) ((B:ℝ)/q)) :
    ∃ (t i j : ℤ), 0 ≤ t ∧ t < q ∧ Safe ((i:ℝ)+(t:ℝ)*((A:ℝ)/q)) ((j:ℝ)+(t:ℝ)*((B:ℝ)/q)) := by
  have qpos : 0 < q := by omega
  have qr0 : (q:ℝ)≠0 := by exact_mod_cast (ne_of_gt qpos)
  obtain ⟨U,V,D,basis⟩ := int_basis q A B qpos prim
  have D0 : idet2 U V≠0 := by change U.1*V.2-U.2*V.1≠0; rw [D]; omega
  obtain ⟨u,v,Duv,up,changeBasis,minU⟩ := shortest_basis U V D0
  have dq : idet2 u v=q := Duv.trans D
  have repr (X : IVec) : (∃ i j t : ℤ, X=(q*i+A*t,q*j+B*t)) ↔ ∃ k l : ℤ, X=ilin u v k l :=
    (basis X).trans (changeBasis X)
  have raw : ∃ t i j : ℤ, Safe ((i:ℝ)+(t:ℝ)*((A:ℝ)/q)) ((j:ℝ)+(t:ℝ)*((B:ℝ)/q)) := by
    by_contra HH
    have avoid (k l : ℤ) :
        ¬Safe (rescale q (ilin u v k l)).1 (rescale q (ilin u v k l)).2 := by
      intro S
      obtain ⟨i,j,t,E⟩ := (repr _).2 ⟨k,l,rfl⟩
      rw [E] at S
      have ex : (rescale q (q*i+A*t,q*j+B*t)).1=(i:ℝ)+(t:ℝ)*((A:ℝ)/q) := by
        unfold rescale
        dsimp only
        push_cast
        field_simp
      have ey : (rescale q (q*i+A*t,q*j+B*t)).2=(j:ℝ)+(t:ℝ)*((B:ℝ)/q) := by
        unfold rescale
        dsimp only
        push_cast
        field_simp
      rw [ex,ey] at S
      exact HH ⟨t,i,j,S⟩
    have short := small_normal qpos u v dq up minU avoid
    have msq : (-u.2)^2+u.1^2 ≤ 29 := by nlinarith only [short]
    have nz : -u.2≠0 ∨ u.1≠0 := by
      by_contra! H
      unfold inorm2 at up
      have H' : u.2=0 := by omega
      rw [H.2,H'] at up
      norm_num at up
    have int : ∃ k : ℤ, ((-u.2:ℤ):ℝ)*((A:ℝ)/q)+(u.1:ℝ)*((B:ℝ)/q)=k := by
      have Rhs : ∃ i j t : ℤ, (A,B)=(q*i+A*t,q*j+B*t) := ⟨0,0,1,by simp⟩
      obtain ⟨k,l,E⟩ := (repr (A,B)).1 Rhs
      have ex : A=k*u.1+l*v.1 := congrArg Prod.fst E
      have ey : B=k*u.2+l*v.2 := congrArg Prod.snd E
      have L : -u.2*A+u.1*B=q*l := by
        unfold idet2 at dq
        linear_combination -u.2*ex+u.1*ey+l*dq
      have LR : -(u.2:ℝ)*(A:ℝ)+(u.1:ℝ)*(B:ℝ)=(q:ℝ)*l := by exact_mod_cast L
      refine ⟨l,?_⟩
      push_cast
      field_simp
      linarith only [LR]
    obtain E|⟨j,x,y,⟨L,X,Y,XY⟩⟩ := normal_cert (-u.2) u.1 msq nz
    · exact exceptional_exclusion _ _ _ _ pa hab hbc off int E
    · push_cast at L Y XY
      obtain ⟨i,safe⟩ := slice_safe q99 u v dq j x y L X Y XY
      exact avoid i j safe
  obtain ⟨t,i,j,S⟩ := raw
  let r := t%q
  let d := t/q
  have H : t=r+q*d := (Int.emod_add_mul_ediv t q).symm
  have HR : (t:ℝ)=(r:ℝ)+(q:ℝ)*d := by exact_mod_cast H
  refine ⟨r,i+A*d,j+B*d,Int.emod_nonneg t (ne_of_gt qpos),Int.emod_lt_of_pos t qpos,?_⟩
  have eA : ((i+A*d:ℤ):ℝ)+(r:ℝ)*((A:ℝ)/q)=(i:ℝ)+(t:ℝ)*((A:ℝ)/q) := by
    push_cast
    rw [HR]
    field_simp
    ring
  have eB : ((j+B*d:ℤ):ℝ)+(r:ℝ)*((B:ℝ)/q)=(j:ℝ)+(t:ℝ)*((B:ℝ)/q) := by
    push_cast
    rw [HR]
    field_simp
    ring
  rwa [eA,eB]

end NearlyRamseyLattice


namespace NearlyRamseyLattice
open NearlyRamseyFinite

theorem safety_of_shortstep (q a b c : ℕ) (Q : 0 < q) (small : q ≤ 98)
    (sum : a+b+c=q) (H : ShortStep q a b c) :
    ∃ t i j : ℤ, 0 ≤ t ∧ t < q ∧
      Safe ((i:ℝ)+(t:ℝ)*((a:ℝ)/q)) ((j:ℝ)+(t:ℝ)*((b:ℝ)/q)) := by
  obtain ⟨t,⟨ra,rA⟩,⟨rb,rB⟩,⟨rc,rC⟩⟩ := H
  let r := t.val*a%q
  let s := t.val*b%q
  let w := t.val*c%q
  let d1 := t.val*a/q
  let d2 := t.val*b/q
  let d3 := t.val*c/q
  change 0 < r at ra
  change 0 < s at rb
  change 0 < w at rc
  change 2*r < q at rA
  change 2*s < q at rB
  change 2*w < q at rC
  have E1 : r+q*d1=t.val*a := Nat.mod_add_div _ _
  have E2 : s+q*d2=t.val*b := Nat.mod_add_div _ _
  have E3 : w+q*d3=t.val*c := Nat.mod_add_div _ _
  have total : r+s+w+q*(d1+d2+d3)=q*t.val := calc
    _ = (r+q*d1)+(s+q*d2)+(w+q*d3) := by ring
    _ = t.val*(a+b+c) := by rw [E1,E2,E3]; ring
    _ = _ := by rw [sum,mul_comm]
  have dvd : q ∣ r+s+w := (Nat.dvd_add_iff_left (Nat.dvd_mul_right q (d1+d2+d3))).2 (by
    rw [total]; exact Nat.dvd_mul_right q t.val)
  obtain ⟨k,K⟩ := dvd
  have kp : 0 < k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e,mul_zero] at K
    omega
  have kl : k ≤ 1 := by
    by_contra! h
    have L := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
    omega
  have rsw : r+s+w=q := by rwa [show k=1 by omega,mul_one] at K
  have qr : 0 < (q:ℝ) := by exact_mod_cast Q
  have sm : (q:ℝ) ≤ 98 := by exact_mod_cast small
  have Rr : (2:ℝ)*(r:ℝ)+1 ≤ q := by exact_mod_cast (show 2*r+1 ≤ q by omega)
  have Sr : (2:ℝ)*(s:ℝ)+1 ≤ q := by exact_mod_cast (show 2*s+1 ≤ q by omega)
  have Wr : (2:ℝ)*(w:ℝ)+1 ≤ q := by exact_mod_cast (show 2*w+1 ≤ q by omega)
  have SUM : (r:ℝ)+(s:ℝ)+(w:ℝ)=q := by exact_mod_cast rsw
  have safe : Safe ((r:ℝ)/q) ((s:ℝ)/q) := by
    constructor
    · exact (div_lt_iff₀ qr).2 (by linarith only [Rr,sm])
    constructor
    · exact (div_lt_iff₀ qr).2 (by linarith only [Sr,sm])
    · rw [←add_div]
      exact (lt_div_iff₀ qr).2 (by linarith only [Wr,SUM,sm])
  have E1R : (r:ℝ)+(q:ℝ)*d1=(t.val:ℝ)*a := by exact_mod_cast E1
  have E2R : (s:ℝ)+(q:ℝ)*d2=(t.val:ℝ)*b := by exact_mod_cast E2
  have F1 : (r:ℝ)/q= -(d1:ℝ)+(t.val:ℝ)*((a:ℝ)/q) := by
    field_simp
    linarith only [E1R]
  have F2 : (s:ℝ)/q= -(d2:ℝ)+(t.val:ℝ)*((b:ℝ)/q) := by
    field_simp
    linarith only [E2R]
  refine ⟨t.val,-(d1:ℤ),-(d2:ℤ),Int.natCast_nonneg _,by exact_mod_cast t.isLt,?_⟩
  push_cast
  rwa [←F1,←F2]

end NearlyRamseyLattice


namespace NearlyRamseyLattice

open NearlyRamseyFinite

/-- Transfer the bounded kernel classification to the rational interface.
The remaining short-step case is the modular-residue lemma. -/
theorem safety_small
    (q : ℕ) (A B : ℤ) (hq : 0 < q) (small : q ≤ 98)
    (prim : Int.gcd A (Int.gcd B (q:ℤ) : ℤ) = 1)
    (ha : 0 < (A:ℝ)/q) (hab : (A:ℝ)/q ≤ (B:ℝ)/q)
    (hbc : (B:ℝ)/q ≤ 1 - (A:ℝ)/q - (B:ℝ)/q)
    (N : ¬ListedPair ((A:ℝ)/q) ((B:ℝ)/q)) :
    ∃ (t i j : ℤ), 0 ≤ t ∧ t < q ∧
      Safe ((i:ℝ)+(t:ℝ)*((A:ℝ)/q)) ((j:ℝ)+(t:ℝ)*((B:ℝ)/q)) := by
  have qr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have Apos : 0 < A := by
    have H := (lt_div_iff₀ qr).mp ha
    exact_mod_cast (show 0 < (A:ℝ) by simpa using H)
  have AB : A ≤ B := by exact_mod_cast (div_le_div_iff_of_pos_right qr).mp hab
  have Bpos : 0 < B := Apos.trans_le AB
  have BC : B ≤ (q:ℤ)-A-B := by
    have h := (div_le_iff₀ qr).mp hbc
    rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt qr),
        div_mul_cancel₀ _ (ne_of_gt qr)] at h
    exact_mod_cast h
  let a := A.toNat
  let b := B.toNat
  have ea : (a:ℤ) = A := Int.toNat_of_nonneg Apos.le
  have eb : (b:ℤ) = B := Int.toNat_of_nonneg Bpos.le
  have era : (a:ℝ) = (A:ℝ) := by exact_mod_cast ea
  have erb : (b:ℝ) = (B:ℝ) := by exact_mod_cast eb
  have pa : 0 < a := by omega
  have ab : a ≤ b := by omega
  have bc : b ≤ q-a-b := by omega
  have aq : a < q := by omega
  have bq : b < q := by omega
  let c := q-a-b
  have hsum : a+b+c=q := by omega
  have hprim : Nat.gcd (Nat.gcd a b) q = 1 := by
    rw [← ea, ← eb] at prim
    simpa [Int.gcd, Nat.gcd_assoc] using prim
  let ia : Fin q := ⟨a,aq⟩
  let ib : Fin q := ⟨b,bq⟩
  have trial : Listed q a b c ∨ ShortStep q a b c :=
    bounded q small ia ib pa ab bc hprim
  rcases trial with H|H
  · exfalso
    apply N
    rw [← era, ← erb]
    rcases H with h|⟨E0,E1,E2,_⟩|⟨E0,E1,E2,_⟩|⟨E0,E1,E2,_⟩|⟨E0,E1,E2,_⟩
    · left
      have hR : 2*(c:ℝ)=(q:ℝ) := by exact_mod_cast h
      have sumR : (a:ℝ)+(b:ℝ)+(c:ℝ)=(q:ℝ) := by exact_mod_cast hsum
      rw [← add_div]
      apply (div_eq_iff (ne_of_gt qr)).mpr
      linarith only [hR,sumR]
    · exact Or.inr (Or.inl ⟨by rw [E0,E1]; norm_num, by rw [E0,E2]; norm_num⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [E0,E1]; norm_num, by rw [E0,E2]; norm_num⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [E0,E1]; norm_num, by rw [E0,E2]; norm_num⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [E0,E1]; norm_num, by rw [E0,E2]; norm_num⟩)))
  · simpa only [era,erb] using safety_of_shortstep q a b c hq small hsum H


end NearlyRamseyLattice


namespace NearlyRamseyLattice
open NearlyRamseyUniform

theorem rational_safety : RationalSafety := by
  intro q A B hq a ab bc N
  have qpos : 0 < (q:ℤ) := by exact_mod_cast hq
  obtain ⟨g,Q,AA,BB,g0,Q0,eqQ,eqA,eqB,prim⟩ := int_primitive_reduce (q:ℤ) A B qpos
  have eQ : (q:ℝ)=(g:ℝ)*(Q:ℝ) := by exact_mod_cast eqQ
  have eA : (A:ℝ)=(g:ℝ)*(AA:ℝ) := by exact_mod_cast eqA
  have eB : (B:ℝ)=(g:ℝ)*(BB:ℝ) := by exact_mod_cast eqB
  have gne : (g:ℝ)≠0 := by exact_mod_cast (ne_of_gt g0)
  have Qne : (Q:ℝ)≠0 := by exact_mod_cast (ne_of_gt Q0)
  have Adiv : (A:ℝ)/q=(AA:ℝ)/Q := by rw [eA,eQ]; field_simp
  have Bdiv : (B:ℝ)/q=(BB:ℝ)/Q := by rw [eB,eQ]; field_simp
  rw [Adiv] at a
  rw [Adiv,Bdiv] at ab bc N ⊢
  have g1 : 1 ≤ g := by omega
  have Qq : Q ≤ (q:ℤ) := by
    rw [eqQ]
    exact (one_mul Q).symm.trans_le (mul_le_mul_of_nonneg_right g1 Q0.le)
  by_cases L : (99:ℤ) ≤ Q
  · obtain ⟨t,i,j,ht,Tq,Safe⟩ := safety_large Q AA BB L prim a ab bc N
    exact ⟨t,i,j,ht,Tq.trans_le Qq,Safe⟩
  · let Qn := Q.toNat
    have Qint : (Qn:ℤ)=Q := Int.toNat_of_nonneg Q0.le
    have Qreal : (Qn:ℝ)=(Q:ℝ) := by exact_mod_cast Qint
    have Qp : 0 < Qn := by omega
    have Qsmall : Qn ≤ 98 := by omega
    have P' : Int.gcd AA (Int.gcd BB (Qn:ℤ) : ℤ)=1 := by rwa [Qint]
    obtain ⟨t,i,j,ht,Tq,S⟩ := safety_small Qn AA BB Qp Qsmall P'
      (by rwa [Qreal]) (by rwa [Qreal]) (by rwa [Qreal]) (by rwa [Qreal])
    rw [Qreal] at S
    rw [Qint] at Tq
    exact ⟨t,i,j,ht,Tq.trans_le Qq,S⟩

theorem avoiding_multiplier (a b : ℝ) (pa : 0 < a) (hab : a ≤ b) (hbc : b ≤ 1-a-b)
    (N : ¬ListedPair a b) :
    ∃ t : ℤ, NearlyRamseyUniform.Small ((t:ℝ)*a) ∧ NearlyRamseyUniform.Small ((t:ℝ)*b) ∧ NearlyRamseyUniform.Small ((t:ℝ)*(1-a-b)) :=
  avoiding_multiplier_of_rational rational_safety a b pa hab hbc N

end NearlyRamseyLattice
