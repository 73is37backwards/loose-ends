module

public import problems.mary_partition_residues.lean.TruncatedPairReduction
public import problems.mary_partition_residues.lean.TwoAdicZeroOrbit
public import problems.mary_partition_residues.lean.TwoAdicStateMatrix

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Matrix TwoAdicOrbit TwoAdicZeroOrbit TwoAdicStateMatrix

theorem mulLift_intCast (m q : ℕ) [NeZero q] (x : ℤ) :
    mulLift m q (x:ZMod q) = ((m:ℤ)*x : ZMod (m*q)) := by
  let z : ZMod q := x
  have he : (x:ZMod q)=((z.val:ℤ):ZMod q) := by
    norm_cast
    exact (ZMod.natCast_zmod_val z).symm
  have hm := ((ZMod.intCast_eq_intCast_iff _ _ q).mp he).mul_left' (c:=(m:ℤ))
  have hh : (((m:ℤ)*x:ℤ):ZMod (m*q)) =
      (((m:ℤ)*(z.val:ℤ):ℤ):ZMod (m*q)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    push_cast
    exact hm
  rw [←Int.cast_mul]
  rw [hh]
  simp [mulLift,z]

theorem castHom_self (q : ℕ) [NeZero q] (x : ZMod q) :
    ZMod.castHom (dvd_refl q) (ZMod q) x=x := by
  obtain ⟨a,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast]

theorem pairReduce_zero_first (m q e : ℕ) [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (l : ZMod q) (s : MixedPair m q e) :
    (pairReduce m q e q (dvd_refl q) (pairZeroMixed m q e hcop l s)).1 =
      (pairReduce m q e q (dvd_refl q) s).1 + mulLift m q s.2 := by
  unfold pairReduce pairZeroMixed
  simp only [map_add]
  rw [reduce_mulLift]
  change _ + mulLift m q (toQ q e (crtLift q e hcop s.2)) = _ + mulLift m q s.2
  rw [toQ_crtLift]

theorem pairReduce_second_self (m q e : ℕ) [NeZero q] (s : MixedPair m q e) :
    (pairReduce m q e q (dvd_refl q) s).2=s.2 := castHom_self q _

theorem pairReduce_zero_action (m q e : ℕ) [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (l : ZMod q) (s : MixedPair m q e)
    (v : Vec) (hv : pairReduce m q e q (dvd_refl q) s=pairOf (m*q) q v) :
    pairReduce m q e q (dvd_refl q) (pairZeroMixed m q e hcop l s)=
      pairOf (m*q) q (zeroMat m l.val *ᵥ v) := by
  have hv0 := congrArg Prod.fst hv
  have hv1 := congrArg Prod.snd hv
  rw [pairReduce_second_self] at hv1
  apply Prod.ext
  · rw [pairReduce_zero_first,hv0,hv1]
    change (v 0:ZMod (m*q))+mulLift m q (v 1:ZMod q) =
      ((zeroMat m l.val *ᵥ v) 0 : ZMod (m*q))
    rw [mulLift_intCast,zero_apply0]
    push_cast
    rfl
  · rw [pairReduce_second_self]
    change l*s.2=((zeroMat m l.val *ᵥ v) 1:ZMod q)
    rw [hv1,zero_apply1]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rfl

theorem pairReduce_zero_iterate (m q e : ℕ) [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (l : ZMod q) (s : MixedPair m q e)
    (v : Vec) (hv : pairReduce m q e q (dvd_refl q) s=pairOf (m*q) q v)
    (k : ℕ) :
    pairReduce m q e q (dvd_refl q) ((pairZeroMixed m q e hcop l)^[k] s)=
      pairOf (m*q) q ((zeroMat m l.val)^k *ᵥ v) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',←mulVec_mulVec]
    exact pairReduce_zero_action m q e hcop l _ _ ih


theorem pairReduce_pairOf (m q e : ℕ) (v : Vec) :
    pairReduce m q e q (dvd_refl q) (pairOf (m*(q*e)) q v) =
      pairOf (m*q) q v := by
  unfold pairReduce pairOf
  rw [map_intCast,map_intCast]

theorem low_matrix_congr (m q : ℕ) (A : Mat) (hA : (m:ℤ) ∣ A 0 1)
    (v w : Vec) (h : pairOf (m*q) q v=pairOf (m*q) q w) :
    pairOf (m*q) q (A *ᵥ v)=pairOf (m*q) q (A *ᵥ w) := by
  have h0 := (ZMod.intCast_eq_intCast_iff (v 0) (w 0) (m*q)).mp (congrArg Prod.fst h)
  have h1 := (ZMod.intCast_eq_intCast_iff (v 1) (w 1) q).mp (congrArg Prod.snd h)
  have h0' : v 0 ≡ w 0 [ZMOD (q:ℤ)] :=
    h0.of_dvd (by exact_mod_cast (dvd_mul_left q m))
  apply Prod.ext
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    rw [vec_apply,vec_apply]
    have h1' := h1.mul_left' (c:=A 0 1)
    have hdiv : ((m*q:ℕ):ℤ) ∣ A 0 1*(q:ℤ) := by push_cast; exact mul_dvd_mul_right hA _
    exact (h0.mul_left (A 0 0)).add (h1'.of_dvd hdiv)
  · apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    rw [vec_apply,vec_apply]
    exact (h0'.mul_left (A 1 0)).add (h1.mul_left (A 1 1))

theorem pairReduce_rep_action (m q e : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (f : MixedPair m q e →+ MixedPair m q e) (s : MixedPair m q e)
    (v : Vec) (hv : pairReduce m q e q (dvd_refl q) s=pairOf (m*q) q v) :
    pairReduce m q e q (dvd_refl q) (f s)=pairOf (m*q) q (rep f *ᵥ v) := by
  let : NeZero (m*(q*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne e))⟩
  obtain ⟨w,hw⟩ := pairOf_surjective (m*(q*e)) q s
  rw [←hw] at hv ⊢
  rw [pairReduce_pairOf] at hv
  rw [←rep_action,pairReduce_pairOf]
  apply low_matrix_congr m q _ _ _ _ hv
  exact rep_topright_multiple m (m*(q*e)) q ⟨e,by ring⟩ f


theorem rep_odd_row_of_scalar (m q e : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hm : Even m) (f : MixedPair m q e →+ MixedPair m q e) (j : ℕ) (hj : Odd j)
    (hscalar : ∀ s, ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e q)) (ZMod (m*e)) (f s).1 =
      (j:ZMod (m*e))*ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e q)) (ZMod (m*e)) s.1) :
    rep f 0 0%2=1 ∧ rep f 0 1%2=0 := by
  let : NeZero (m*(q*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne e))⟩
  have hh := hscalar (1,0)
  rw [map_one,mul_one] at hh
  have hval : ((f (1,0)).1.val:ZMod (m*e))=(j:ZMod (m*e)) := by
    rw [← map_natCast (ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e q)) (ZMod (m*e))),
      ZMod.natCast_zmod_val]
    exact hh
  have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
  have hdiv : 2∣m*e := dvd_mul_of_dvd_left hm.two_dvd _
  have ht' := ht.of_dvd hdiv
  have hodd : (f (1,0)).1.val%2=1 := by
    change (f (1,0)).1.val%2=j%2 at ht'
    rw [ht',Nat.odd_iff.mp hj]
  refine ⟨?_,?_⟩
  · change ((f (1,0)).1.val:ℤ)%2=1
    exact_mod_cast hodd
  · apply rep_topright_even
    obtain ⟨k,hk⟩ := hm
    exact ⟨k*e,by rw [hk];ring⟩

end EvenAry.Truncated
