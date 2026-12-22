module

public import problems.mary_partition_residues.lean.TruncatedPairReduction
public import problems.mary_partition_residues.lean.TwoAdicUnitKernel

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Matrix TwoAdicOrbit TwoAdicStateMatrix

/-- The odd-component scalar and the heterogeneous 2-adic kernel test
suffice for invertibility of a homomorphism on the mixed pair. -/
theorem mixed_unit_bijective
    (m e a : ℕ) [NeZero m] [NeZero e] (hm : m%4=2) (he : Odd e)
    (F : MixedPair m (2^a) e →+ MixedPair m (2^a) e)
    (alpha : ZMod (m*e)) (ha : IsUnit alpha)
    (hscalar : ∀ s,
      ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e (2^a))) (ZMod (m*e)) (F s).1 =
      alpha * ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e (2^a))) (ZMod (m*e)) s.1)
    (h00 : rep F 0 0 % 2 = 1) (h01 : rep F 0 1 % 2 = 0)
    (h11 : rep F 1 1 % 2 = 1) :
    Function.Bijective F := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne e))⟩
  have hker : ∀ s, F s=0 → s=0 := by
    intro s hs
    obtain ⟨v,rfl⟩ := pairOf_surjective (m*(2^a*e)) (2^a) s
    have hh := rep_action F v
    rw [hs] at hh
    have hh0 : ((rep F *ᵥ v) 0 : ZMod (m*(2^a*e)))=0 := congrArg Prod.fst hh
    have hh1 : ((rep F *ᵥ v) 1 : ZMod (2^a))=0 := congrArg Prod.snd hh
    have hmod0 : (rep F *ᵥ v) 0 ≡ 0 [ZMOD (m*(2^a*e):ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hh0)
    have hmod1 : (rep F *ᵥ v) 1 ≡ 0 [ZMOD (2^a:ℤ)] := by
      exact_mod_cast ((ZMod.intCast_eq_intCast_iff ((rep F *ᵥ v) 1) 0 (2^a)).mp (by simpa using hh1))
    have hd : (2^(a+1):ℤ) ∣ ((m*(2^a*e):ℕ):ℤ) := by
      have hme : m=2*(m/2) := by omega
      have h : 2^(a+1) ∣ m*(2^a*e) := by
        refine ⟨(m/2)*e,?_⟩
        conv_lhs => rw [hme]
        rw [pow_succ]
        ring
      exact_mod_cast h
    obtain ⟨hz0,hz1⟩ := TwoAdicUnitKernel.mixed_two_kernel (rep F) h00 h01 h11 a v
      (hmod0.of_dvd hd) hmod1
    have ho := hscalar (pairOf (m*(2^a*e)) (2^a) v)
    rw [hs] at ho
    simp [pairOf] at ho
    have hoddzero : ((v 0 : ℤ):ZMod (m*e))=0 := by
      obtain ⟨u,hu⟩ := ha
      rw [← hu] at ho
      have h := congrArg (fun x : ZMod (m*e) => (↑u⁻¹:ZMod (m*e))*x) ho
      simpa [← mul_assoc] using h.symm
    have hodd : v 0 ≡ 0 [ZMOD (m*e:ℕ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hoddzero)
    have hx : ((v 0:ℤ):ZMod (m*(2^a*e)))=0 := by
      have hm' : m=2*(m/2) := by omega
      have hu : Odd ((m/2)*e) := (show Odd (m/2) from ⟨m/4,by omega⟩).mul he
      have hcop : ((m/2)*e).Coprime (2^(a+1)) :=
        (Nat.coprime_two_right.mpr hu).pow_right _
      have hcop' : (((m/2)*e:ℕ):ℤ).natAbs.Coprime ((2^(a+1):ℤ).natAbs) := by
        rw [Int.natAbs_natCast, Int.natAbs_pow]
        exact hcop
      have hd : (((m/2)*e:ℕ):ℤ) ∣ ((m*e:ℕ):ℤ) := by
        have h : (m/2)*e ∣ m*e := Nat.mul_dvd_mul_right (show m/2∣m from ⟨2,by omega⟩) e
        exact_mod_cast h
      have hx' := hodd.of_dvd hd
      have hh := (Int.modEq_and_modEq_iff_modEq_mul hcop').mp ⟨hx',hz0⟩
      have heq : (((m/2)*e:ℕ):ℤ) * 2^(a+1) = ((m*(2^a*e):ℕ):ℤ) := by
        have hh : (m/2)*e*2^(a+1)=m*(2^a*e) := by
          conv_rhs => rw [hm']
          rw [pow_succ]
          ring
        exact_mod_cast hh
      rw [heq] at hh
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hh
    have hy : ((v 1:ℤ):ZMod (2^a))=0 := by
      have h : ((v 1:ℤ):ZMod (2^a)) = ((0:ℤ):ZMod (2^a)) :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by exact_mod_cast hz1)
      simpa using h
    exact Prod.ext hx hy
  have hinj : Function.Injective F := by
    intro x y hxy
    have h : F (x-y)=0 := by rw [map_sub,hxy,sub_self]
    exact sub_eq_zero.mp (hker _ h)
  exact ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩

theorem cast_eq_nat_parity {M k : ℕ} [NeZero M] (hk : k∣M) (h2 : 2∣k)
    (x : ZMod M) (z : ℕ)
    (hx : ZMod.castHom hk (ZMod k) x=(z:ZMod k)) :
    x.val%2=z%2 := by
  rw [← ZMod.natCast_zmod_val x,map_natCast] at hx
  have hh := congrArg ZMod.val hx
  rw [ZMod.val_natCast,ZMod.val_natCast] at hh
  have h := congrArg (·%2) hh
  simpa only [Nat.mod_mod_of_dvd _ h2] using h

/-- Effective unit-digit transformations are permutations of the full mixed pair. -/
theorem effectivePair_unit_bijective {m : ℕ} {B : ℕ→ℕ} (hm2 : 2≤m) [NeZero m]
    (h0 : B 0=1) (hstep : ∀ t,B (t+1)=B t+B ((t+1)/m))
    (e a n N r : ℕ) [NeZero e] (he : Odd e) (hcop : (2^a).Coprime e)
    (h4q : 4∣2^a) (H : Fin n→ZMod (2^a)) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1) (hm : m%4=2) (hc : Odd (tri m)) (hN : 8∣N)
    (hr : r<m) (hrEven : Even r) (h : (m:ZMod e)^n=0)
    (halpha : IsUnit (B (m^N*r):ZMod (m*e))) :
    Function.Bijective (effectivePairHom m (2^a) e n N r hcop H (by omega)) := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne e))⟩
  let F := effectivePairHom m (2^a) e n N r hcop H (by omega)
  have hmEven : 2∣m := ⟨m/2,by omega⟩
  have hscalar := effectivePair_odd_scalar hm2 h0 hstep (2^a) e n N r hcop H (by omega) hr h
  have hA := congrArg Prod.fst (effectivePair_low4 m (2^a) e n N r hcop h4q H hn hH0 hmEven hc hN (1,0))
  have hB := congrArg Prod.fst (effectivePair_low4 m (2^a) e n N r hcop h4q H hn hH0 hmEven hc hN (0,1))
  have hD := congrArg Prod.snd (effectivePair_low4 m (2^a) e n N r hcop h4q H hn hH0 hmEven hc hN (0,1))
  simp only [pairReduce,map_one,map_zero,mulLift_zero,mul_one,mul_zero,add_zero,zero_add] at hA hB hD
  have hB0 : mulLift m 4 (1:ZMod 4) = (m:ZMod (m*4)) := by
    simpa using mulLift_natCast m 4 1
  rw [hB0] at hB
  have hA' := cast_eq_nat_parity (Nat.mul_dvd_mul_left m (dvd_trans h4q (dvd_mul_right (2^a) e)))
    (show 2∣m*4 from dvd_mul_of_dvd_left hmEven _) (F (1,0)).1 (r+1) hA
  have hB' := cast_eq_nat_parity (Nat.mul_dvd_mul_left m (dvd_trans h4q (dvd_mul_right (2^a) e)))
    (show 2∣m*4 from dvd_mul_of_dvd_left hmEven _) (F (0,1)).1 m hB
  have hD' := cast_eq_nat_parity h4q (by decide : 2∣4) (F (0,1)).2 (tri m+m*r)
    (by simpa only [Nat.cast_add,Nat.cast_mul] using hD)
  apply mixed_unit_bijective m e a hm he F _ halpha hscalar
  · have hh : (F (1,0)).1.val%2=1 := by obtain ⟨k,hk⟩:=hrEven; omega
    simpa [rep] using (show (((F (1,0)).1.val:ℕ):ℤ)%2=1 by exact_mod_cast hh)
  · have hh : (F (0,1)).1.val%2=0 := by omega
    simpa [rep] using (show (((F (0,1)).1.val:ℕ):ℤ)%2=0 by exact_mod_cast hh)
  · have hh : (F (0,1)).2.val%2=1 := by
      obtain ⟨k,hk⟩:=hc
      obtain ⟨t,ht⟩:=hmEven
      have hmr : m*r%2=0 := by rw [Nat.mul_mod,show m%2=0 by omega,zero_mul,Nat.zero_mod]
      rw [hD',Nat.add_mod,hk]
      omega
    simpa [rep] using (show (((F (0,1)).2.val:ℕ):ℤ)%2=1 by exact_mod_cast hh)

/-- A finite bijection has an inverse represented by a nonnegative forward iterate. -/
theorem finite_bijective_inverse_iterate {A : Type*} [Finite A] (f : A→A)
    (hf : Function.Bijective f) :
    ∃ k : ℕ, (∀ s,f^[k] (f s)=s) ∧ (∀ s,f (f^[k] s)=s) := by
  classical
  obtain ⟨i,j,hne,heq⟩:=Finite.exists_ne_map_eq_of_infinite (fun n : ℕ=>f^[n])
  wlog hij : i<j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  let k := j-i-1
  have hj : j=i+(k+1) := by dsimp [k]; omega
  have he : ∀ s,f^[k+1] s=s := by
    intro s
    apply hf.injective.iterate i
    have hh := congrFun heq s
    rw [hj,Function.iterate_add_apply] at hh
    exact hh.symm
  exact ⟨k,fun s=>by rw [←Function.iterate_succ_apply,he],
    fun s=>(Function.iterate_succ_apply' f k s).symm.trans (he s)⟩

end EvenAry.Truncated
