module

public import problems.balanced_beta_designs.lean.SpectralData
public import problems.balanced_beta_designs.lean.ThreeRoots
public import problems.balanced_beta_designs.lean.R4Discriminant

@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial

private theorem det4_tri (a b c d e f g h i j : ℚ) :
    Matrix.det !![a,b,0,0;c,d,e,0;0,f,g,h;0,0,i,j] =
      a*(d*(g*j-h*i)-e*f*j)-b*c*(g*j-h*i) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

private theorem det5_tri (a b c d e f g h i j l m n : ℚ) :
    Matrix.det !![a,b,0,0,0;c,d,e,0,0;0,f,g,h,0;0,0,i,j,l;0,0,0,m,n] =
      a*(d*(g*(j*n-l*m)-h*i*n)-e*f*(j*n-l*m))-b*c*(g*(j*n-l*m)-h*i*n) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,one_mul,pow_zero]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

/-- The actual R=3 quotient characteristic polynomial, evaluated at x. -/
theorem q3_charpoly_eval (k : ℕ) (x : ℚ) : (Q k 3).charpoly.eval x =
    (x-(k:ℚ)^2)*(x+k)*((x+k)^2+(10-6*(k:ℚ))*(x+k)+6*((k:ℚ)-1)*((k:ℚ)-2)) := by
  rw [Matrix.eval_charpoly]
  have E : Matrix.scalar (Fin 4) x - Q k 3 =
    !![x,-(k:ℚ)^2,0,0;-1,x-2*((k:ℚ)-1),-((k:ℚ)-1)^2,0;
       0,-4,x-4*((k:ℚ)-2),-((k:ℚ)-2)^2;0,0,-3*(k:ℚ),x-(k:ℚ)^2+3*k] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.scalar_apply,Matrix.diagonal] <;> ring
  rw [E,det4_tri]
  ring

/-- The actual R=4 quotient characteristic polynomial, evaluated at x. -/
theorem q4_charpoly_eval (k : ℕ) (x : ℚ) : (Q k 4).charpoly.eval x =
    (x-(k:ℚ)^2)*(x+k)*((x+k)^3+(28-12*(k:ℚ))*(x+k)^2+
      (36*(k:ℚ)^2-156*k+156)*(x+k)-24*((k:ℚ)-3)*((k:ℚ)-2)*((k:ℚ)-1)) := by
  rw [Matrix.eval_charpoly]
  have E : Matrix.scalar (Fin 5) x - Q k 4 =
    !![x,-(k:ℚ)^2,0,0,0;-1,x-2*((k:ℚ)-1),-((k:ℚ)-1)^2,0,0;
      0,-4,x-4*((k:ℚ)-2),-((k:ℚ)-2)^2,0;
      0,0,-9,x-6*((k:ℚ)-3),-((k:ℚ)-3)^2;
      0,0,0,-4*(k:ℚ),x-(k:ℚ)^2+4*k] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.scalar_apply,Matrix.diagonal] <;> ring
  rw [E,det5_tri]
  ring


/-- The actual R=2 quotient characteristic polynomial. -/
theorem q2_charpoly_eval (k : ℕ) (x : ℚ) : (Q k 2).charpoly.eval x =
    (x-(k:ℚ)^2)*(x+k)*(x-k+2) := by
  rw [Matrix.eval_charpoly]
  have E : Matrix.scalar (Fin 3) x-Q k 2 =
    !![x,-(k:ℚ)^2,0;-1,x-2*((k:ℚ)-1),-((k:ℚ)-1)^2;
      0,-2*(k:ℚ),x-(k:ℚ)^2+2*k] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.scalar_apply,Matrix.diagonal] <;> ring
  rw [E,Matrix.det_fin_three]
  simp
  ring

private theorem root_nonprincipal {k a : ℕ} (ha : 0<a) (hak : a<k) :
    rootVal k a-(k:ℚ)^2 ≠ 0 ∧ rootVal k a+k ≠ 0 := by
  have h1 := rootVal_strictMono k hak
  have h2 := rootVal_strictMono k ha
  rw [rootVal_self] at h1
  rw [rootVal_zero] at h2
  constructor <;> linarith

/-- Every nonprincipal, nonbottom root for R=3 satisfies its quadratic equation. -/
theorem q3_root_quad {k a : ℕ} (ha : 0<a) (hak : a<k)
    (hroot : (Q k 3).charpoly.IsRoot (rootVal k a)) :
    ((a:ℚ)*(a+1))^2+(10-6*(k:ℚ))*((a:ℚ)*(a+1))+6*((k:ℚ)-1)*((k:ℚ)-2)=0 := by
  unfold Polynomial.IsRoot at hroot
  rw [q3_charpoly_eval] at hroot
  obtain ⟨hl,hr⟩:=root_nonprincipal ha hak
  have H := (mul_eq_zero.mp hroot).resolve_left (mul_ne_zero hl hr)
  unfold rootVal at H
  linear_combination H

/-- Distinct triangular roots give the exact natural-number Vieta data. -/
theorem q3_vieta {k a b : ℕ} (hk : 6<k) (ha : 0<a) (hb : 0<b)
    (hak : a<k) (hbk : b<k) (hab : a≠b)
    (hA : (Q k 3).charpoly.IsRoot (rootVal k a))
    (hB : (Q k 3).charpoly.IsRoot (rootVal k b)) :
    BalancedBetaThree.z a+BalancedBetaThree.z b=6*k-10 ∧
      BalancedBetaThree.z a*BalancedBetaThree.z b=6*(k-1)*(k-2) := by
  let u := (a:ℚ)*(a+1)
  let v := (b:ℚ)*(b+1)
  have h1 : u^2+(10-6*(k:ℚ))*u+6*((k:ℚ)-1)*((k:ℚ)-2)=0 := q3_root_quad ha hak hA
  have h2 : v^2+(10-6*(k:ℚ))*v+6*((k:ℚ)-1)*((k:ℚ)-2)=0 := q3_root_quad hb hbk hB
  have hne : u≠v := by
    intro H
    apply hab
    apply (rootVal_strictMono k).injective
    unfold rootVal
    change u-k=v-k
    rw [H]
  have hsum : u+v=6*(k:ℚ)-10 := by
    have H := (mul_eq_zero.mp (show (u-v)*(u+v+10-6*(k:ℚ))=0 by linear_combination h1-h2)).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hprod : u*v=6*((k:ℚ)-1)*((k:ℚ)-2) := by
    have hv : v=6*(k:ℚ)-10-u := by linarith
    rw [hv]
    nlinarith
  constructor
  · unfold BalancedBetaThree.z
    have H : u+v=((6*k-10:ℕ):ℚ) := by rw [Nat.cast_sub (by omega)]; push_cast; exact hsum
    dsimp [u,v] at H
    exact_mod_cast H
  · unfold BalancedBetaThree.z
    have H : u*v=((6*(k-1)*(k-2):ℕ):ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1≤k),Nat.cast_sub (by omega : 2≤k)]
      exact hprod
    dsimp [u,v] at H
    exact_mod_cast H

/-- The R=3 universal spectral data and factor identity instantiate the exact
arithmetic theorem, with the larger root identified as the maximum. -/
theorem q3_RootData {k F : ℕ} (a : Fin 2→ℕ) (hk : 6<k)
    (hk4 : k%4=2) (hk3 : k%3=0) (hinj : Function.Injective a)
    (ha : ∀ i,0<a i ∧ a i<k)
    (hroot : ∀ i,(Q k 3).charpoly.IsRoot (rootVal k (a i)))
    (hfactor : 12*F=(k+1)*∏ i : Fin 2, (k-a i)*(k+a i+1)) :
    ∃ c d : ℕ, BalancedBetaThree.RootData k c d F ∧ d=max (a 0) (a 1) := by
  have hne : a 0≠a 1 := fun H=> (by decide : (0:Fin 2)≠1) (hinj H)
  obtain ⟨hs,hp⟩:=q3_vieta hk (ha 0).1 (ha 1).1 (ha 0).2 (ha 1).2 hne (hroot 0) (hroot 1)
  have hf : 12*F=(k+1)*(k-a 0)*(k+a 0+1)*(k-a 1)*(k+a 1+1) := by
    simpa [Fin.prod_univ_two,mul_assoc] using hfactor
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨a 0,a 1,⟨hk,hk4,hk3,⟨hlt,(ha 1).2⟩,hs,hp,hf⟩,(max_eq_right hlt.le).symm⟩
  · refine ⟨a 1,a 0,⟨hk,hk4,hk3,⟨hgt,(ha 0).2⟩,?_,?_,?_⟩,(max_eq_left hgt.le).symm⟩
    · simpa [add_comm] using hs
    · simpa [mul_comm] using hp
    · calc
        12*F=(k+1)*(k-a 0)*(k+a 0+1)*(k-a 1)*(k+a 1+1) := hf
        _ = _ := by ring

/-- Every R=4 spectral root above -k and below k² is an actual integral root
of the cubic used by the independent discriminant certificate. -/
theorem q4_root_cubic {k a : ℕ} (ha : 0<a) (hak : a<k)
    (hroot : (Q k 4).charpoly.IsRoot (rootVal k a)) :
    r4Cubic (k:ℤ) ((a:ℤ)*(a+1))=0 := by
  unfold Polynomial.IsRoot at hroot
  rw [q4_charpoly_eval] at hroot
  obtain ⟨hl,hr⟩:=root_nonprincipal ha hak
  have H := (mul_eq_zero.mp hroot).resolve_left (mul_ne_zero hl hr)
  unfold rootVal at H
  unfold r4Cubic
  exact_mod_cast (show ((a:ℚ)*(a+1))^3+(28-12*(k:ℚ))*((a:ℚ)*(a+1))^2+
      (36*(k:ℚ)^2-156*k+156)*((a:ℚ)*(a+1))-24*((k:ℚ)-3)*((k:ℚ)-2)*((k:ℚ)-1)=0 by
    linear_combination H)

theorem q4_no_three_roots {k : ℕ} (a : Fin 3→ℕ) (hk : 48≤k)
    (hk4 : 4∣k) (hk5 : 5∣k+2) (hinj : Function.Injective a)
    (ha : ∀ i,0<a i ∧ a i<k)
    (hroot : ∀ i,(Q k 4).charpoly.IsRoot (rootVal k (a i))) : False := by
  let z (i : Fin 3) : ℤ := (a i:ℤ)*(a i+1)
  have hzr (i : Fin 3) : r4Cubic (k:ℤ) (z i)=0 := q4_root_cubic (ha i).1 (ha i).2 (hroot i)
  have hzi : Function.Injective z := by
    intro i j he
    apply hinj
    apply (rootVal_strictMono k).injective
    unfold rootVal
    dsimp [z] at he
    have H : (a i:ℚ)*(a i+1)=(a j:ℚ)*(a j+1) := by exact_mod_cast he
    rw [H]
  exact r4_cubic_no_three_integer_roots _ _ _ _ (by exact_mod_cast hk)
    (by exact_mod_cast hk4) (by exact_mod_cast hk5)
    (hzr 0) (hzr 1) (hzr 2)
    (fun h=> (by decide : (0:Fin 3)≠1) (hzi h))
    (fun h=> (by decide : (0:Fin 3)≠2) (hzi h))
    (fun h=> (by decide : (1:Fin 3)≠2) (hzi h))

#print axioms q2_charpoly_eval
#print axioms q3_charpoly_eval
#print axioms q4_charpoly_eval
#print axioms q3_RootData
#print axioms q4_no_three_roots
end BalancedBeta
