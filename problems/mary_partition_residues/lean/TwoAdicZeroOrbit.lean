module

public import problems.mary_partition_residues.lean.TwoAdicOrbit

@[expose] public section
namespace TwoAdicZeroOrbit
open Matrix TwoAdicOrbit

def zeroMat (m l : ℤ) : Mat := fun i j => if i=0 then if j=0 then 1 else m else if j=0 then 0 else l
def lin (a b : ℤ) : Vec →+ ℤ where
  toFun v := a*v 0+b*v 1
  map_zero' := by simp
  map_add' v w := by simp [Pi.add_apply]; ring

theorem lin_apply (a b : ℤ) (v : Vec) : lin a b v = a*v 0+b*v 1 := rfl

theorem zero_apply0 (m l : ℤ) (v : Vec) : (zeroMat m l *ᵥ v) 0 = v 0+m*v 1 := by
  simp [zeroMat,vec_apply]

theorem zero_apply1 (m l : ℤ) (v : Vec) : (zeroMat m l *ᵥ v) 1 = l*v 1 := by
  simp [zeroMat,vec_apply]

theorem zero_sq (m l : ℤ) : zeroMat m l ^ 2 = zeroMat (m*(1+l)) (l*l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two,zeroMat,Matrix.mul_apply,Fin.sum_univ_two]; ring

/-- A zero operation with an upper right entry equal to four modulo eight.
The odd coefficient of the first-coordinate functional guarantees all lifts
within its present class modulo four, even after an odd-digit transport. -/
theorem four_orbit (m l a b : ℤ) (hm : m%8=4) (hl : l%4=1)
    (ha : a%2=1) (hb : b%2=0)
    (v : Vec) (hv : v 1%2=1) (x : ℤ) (hx : lin a b v ≡ x [ZMOD 4]) :
    ∀ k, ∃ n, lin a b (zeroMat m l ^ n *ᵥ v) ≡ x [ZMOD (2^(2+k):ℤ)] := by
  have hf : ∀ i j, (zeroMat m l i j - (1:Mat) i j) % (2^2:ℤ)=0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [zeroMat] <;> omega
  obtain ⟨A,hA⟩ := factor_matrix (zeroMat m l) 2 hf
  have h00 : A 0 0 = 0 := by
    have hh := congrArg (fun M : Mat => M 0 0) hA
    change 1 = (1:Mat) 0 0+4*A 0 0 at hh
    norm_num at hh
    omega
  have h01 : A 0 1%2=1 := by
    have hh := congrArg (fun M : Mat => M 0 1) hA
    change m=(1:Mat) 0 1+4*A 0 1 at hh
    norm_num at hh
    omega
  have hAv : lin a b (A *ᵥ v)%2=1 := by
    have hp : (A *ᵥ v) 0%2=1 := by
      rw [vec_apply,h00,zero_mul,zero_add,Int.mul_emod,h01,hv]
      decide
    rw [lin_apply,mod_linear,ha,hb,hp]
    norm_num
  rw [hA]
  exact orbit_lift_linear A 2 (by decide) (lin a b) v hAv x hx

theorem two_orbit (m l a b : ℤ) (hm : m%4=2) (hl : l%4=1)
    (ha : a%2=1) (hb : b%2=0)
    (v : Vec) (hv : v 1%2=1) (x : ℤ) (hx : lin a b v ≡ x [ZMOD 2]) :
    ∀ k : ℕ, ∃ n, lin a b (zeroMat m l ^ n *ᵥ v) ≡ x [ZMOD (2^(2+k):ℤ)] := by
  have hm' : (m*(1+l))%8=4 := by
    rw [Int.mul_emod]
    have h1 : m%8=2 ∨ m%8=6 := by omega
    have h2 : (1+l)%8=2 ∨ (1+l)%8=6 := by omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> decide
  have hl' : (l*l)%4=1 := by rw [Int.mul_emod,hl]; decide
  intro k
  by_cases h : lin a b v ≡ x [ZMOD 4]
  · obtain ⟨n,hn⟩ := four_orbit _ _ a b hm' hl' ha hb v hv x h k
    refine ⟨2*n,?_⟩
    rwa [pow_mul,zero_sq]
  let w := zeroMat m l *ᵥ v
  have hw : w 1%2=1 := by
    change (zeroMat m l *ᵥ v) 1%2=1
    rw [zero_apply1,Int.mul_emod,hv]
    have : l%2=1 := by omega
    rw [this]; decide
  have hflip : lin a b w %4 = (lin a b v+2)%4 := by
    change lin a b (zeroMat m l *ᵥ v)%4 = _
    rw [lin_apply,zero_apply0,zero_apply1,lin_apply]
    have he : a*(v 0+m*v 1)+b*(l*v 1) =
        a*v 0+b*v 1+a*m*v 1+b*(l-1)*v 1 := by ring
    rw [he]
    have h₁ : (a*m*v 1)%4=2 := by
      have ha' : a%4=1 ∨ a%4=3 := by omega
      have hv' : v 1%4=1 ∨ v 1%4=3 := by omega
      rw [Int.mul_emod (a*m),Int.mul_emod a,hm]
      rcases ha' with ha'|ha' <;> rcases hv' with hv'|hv' <;>
        rw [ha',hv'] <;> decide
    have h₂ : (b*(l-1)*v 1)%4=0 := by
      have hl' : (l-1)%4=0 := by omega
      rw [Int.mul_emod (b*(l-1)),Int.mul_emod b,hl']
      simp
    omega
  have hwx : lin a b w ≡ x [ZMOD 4] := by
    unfold Int.ModEq at *
    omega
  obtain ⟨n,hn⟩ := four_orbit _ _ a b hm' hl' ha hb w hw x hwx k
  refine ⟨2*n+1,?_⟩
  rw [show zeroMat m l^(2*n+1)=(zeroMat m l^2)^n*zeroMat m l from by rw [pow_add,pow_mul,pow_one],zero_sq,←mulVec_mulVec]
  exact hn


def scale : Mat := fun i j => if i=0 then (if j=0 then 1 else 0) else
  (if j=0 then 0 else 2)

theorem scale_apply0 (v : Vec) : (scale *ᵥ v) 0=v 0 := by simp [scale,vec_apply]
theorem scale_apply1 (v : Vec) : (scale *ᵥ v) 1=2*v 1 := by simp [scale,vec_apply]

theorem commute_scale (m l : ℤ) :
    zeroMat m l * scale = scale * zeroMat (2*m) l := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroMat,scale,Matrix.mul_apply,Fin.sum_univ_two,Int.mul_comm]

theorem power_commute (m l : ℤ) (n : ℕ) :
    zeroMat m l ^ n * scale = scale * zeroMat (2*m) l ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,←mul_assoc,commute_scale,mul_assoc,←pow_succ']

theorem lin_scale (a b : ℤ) (v : Vec) :
    lin a b (scale *ᵥ v)=lin a (2*b) v := by
  simp [lin_apply,scale_apply0,scale_apply1]; ring

/-- Exceptional unit case: initial second coordinate has exact two-adic
valuation one, so all and only the permitted modulo-four class is reached. -/
theorem valuation_one_orbit (m l a b : ℤ) (hm : m%4=2) (hl : l%4=1)
    (ha : a%2=1) (v : Vec) (hv : v 1%4=2)
    (x : ℤ) (hx : lin a b v ≡ x [ZMOD 4]) :
    ∀ k, ∃ n, lin a b (zeroMat m l ^ n *ᵥ v) ≡ x [ZMOD (2^(2+k):ℤ)] := by
  let w : Vec := fun i => if i=0 then v 0 else v 1/2
  have hw : w 1%2=1 := by
    change (if (1:Fin 2)=0 then v 0 else v 1/2)%2=1
    norm_num
    omega
  have he : scale *ᵥ w = v := by
    funext i
    fin_cases i
    · change (scale *ᵥ w) 0=v 0
      rw [scale_apply0]; simp [w]
    · change (scale *ᵥ w) 1=v 1
      rw [scale_apply1]; simp [w]; omega
  have htarget : lin a (2*b) w ≡ x [ZMOD 4] := by
    rw [←lin_scale,he]
    exact hx
  have hm' : (2*m)%8=4 := by omega
  intro k
  obtain ⟨n,hn⟩ := four_orbit (2*m) l a (2*b) hm' hl ha (by omega) w hw x htarget k
  refine ⟨n,?_⟩
  rw [←he,mulVec_mulVec,power_commute,←mulVec_mulVec,lin_scale]
  exact hn

end TwoAdicZeroOrbit
