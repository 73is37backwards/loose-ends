module

public import problems.mary_partition_residues.lean.TruncatedActions
public import problems.mary_partition_residues.lean.TwoAdicZeroOrbit

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix
open TwoAdicZeroOrbit

variable {m e a : ℕ} [NeZero m] [NeZero e]

omit [NeZero m] [NeZero e] in
theorem oddX_intPair (D : MixedSetup m e a) (v : Vec) (r : ℕ)
    (h : D.oddX (pairOf (m*(2^a*e)) (2^a) v)=(r:ZMod (m*e))) :
    v 0 ≡ (r:ℤ) [ZMOD ((m*e:ℕ):ℤ)] := by
  change ZMod.castHom _ (ZMod (m*e)) ((v 0:ℤ):ZMod (m*(2^a*e))) = _ at h
  rw [map_intCast] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)

omit [NeZero m] in
theorem zstep_iterate_reach (D : MixedSetup m e a) (hm : 2≤m) (s : D.Pair) (hs : D.Reach hm s)
    (k : ℕ) : D.Reach hm (D.zstep^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact D.reach_zero hm _ ih

theorem zstep_iterate_odd (D : MixedSetup m e a) (hm : 3≤m) (s : D.Pair) (k : ℕ) :
    D.oddX (D.zstep^[k] s)=D.oddX s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',D.zstep_odd_same hm,ih]

/-- Lift a selected seed through a zero orbit, then apply a fixed odd-digit
transport. The second seed coordinate is either odd or exactly 2 mod 4. -/
theorem six_orbit_transport (D : MixedSetup m e a) (hm : 3≤m) (hm4 : m%4=2)
    (he : Odd e) (ha : 3≤a)
    (zM zL : ℤ) (hzM : zM%4=2) (hzL : zL%4=1)
    (hzact : ∀ v : Vec, pairOf (m*(2^a*e)) (2^a) (zeroMat zM zL *ᵥ v) =
      D.zstep (pairOf (m*(2^a*e)) (2^a) v))
    (F : D.Pair →+ D.Pair)
    (hfReach : ∀ s, D.Reach (by omega) s→D.Reach (by omega) (F s))
    (hfOdd : ∀ s t, D.oddX s=D.oddX t→D.oddX (F s)=D.oddX (F t))
    (hf00 : rep F 0 0%2=1) (hf01 : rep F 0 1%2=0)
    (s : D.Pair) (hs : D.Reach (by omega) s) (r : ℕ)
    (htarget : D.oddX (F s)=(r:ZMod (m*e)))
    (hseed : s.2.val%2=1 ∨ (s.2.val%4=2 ∧ (F s).1.val%4=r%4)) :
    ∃ t : D.Pair, D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) := by
  let : NeZero (2^a:ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  let v : Vec := fun i=>if i=0 then (s.1.val:ℤ) else (s.2.val:ℤ)
  have hv : pairOf (m*(2^a*e)) (2^a) v=s := by
    apply Prod.ext <;> simp [pairOf,v]
  have hrep := rep_action F v
  rw [hv] at hrep
  have hh : D.oddX (pairOf (m*(2^a*e)) (2^a) (rep F*ᵥ v))=(r:ZMod (m*e)) := by rwa [hrep]
  have ho := oddX_intPair D _ r hh
  have hlin : (rep F*ᵥ v) 0=lin (rep F 0 0) (rep F 0 1) v := by rw [vec_apply,lin_apply]
  have hlift : ∃ k : ℕ, lin (rep F 0 0) (rep F 0 1) (zeroMat zM zL^k*ᵥ v) ≡
      (r:ℤ) [ZMOD (2^(a+1):ℤ)] := by
    rcases hseed with hy|⟨hy,h4⟩
    · have h2 : (2:ℤ) ∣ ((m*e:ℕ):ℤ) := by
        exact_mod_cast (show 2∣m*e from dvd_mul_of_dvd_left (show 2∣m from ⟨m/2,by omega⟩) _)
      have hpar : v 1%2=1 := by
        dsimp [v]
        simpa using (show ((s.2.val:ℕ):ℤ)%2=1 by exact_mod_cast hy)
      obtain ⟨k,hk⟩ := two_orbit zM zL _ _ hzM hzL hf00 hf01 v hpar _ (hlin ▸ ho.of_dvd h2) (a-1)
      refine ⟨k,?_⟩
      rwa [show 2+(a-1)=a+1 by omega] at hk
    · have h4d : (4:ℤ) ∣ ((m*(2^a*e):ℕ):ℤ) := by
        exact_mod_cast (show 4∣m*(2^a*e) from dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_left (show 4∣2^a by rw [show 4=2^2 by decide];exact pow_dvd_pow _ (by omega)) e) m)
      have h1 := congrArg Prod.fst hrep
      change ((rep F*ᵥ v) 0:ZMod (m*(2^a*e)))=(F s).1 at h1
      rw [← ZMod.natCast_zmod_val (F s).1,←Int.cast_natCast] at h1
      have hh := ((ZMod.intCast_eq_intCast_iff _ _ _).mp h1).of_dvd h4d
      have hr : ((F s).1.val:ℤ) ≡ (r:ℤ) [ZMOD (4:ℤ)] := by exact_mod_cast h4
      have ht4 : lin (rep F 0 0) (rep F 0 1) v≡(r:ℤ) [ZMOD (4:ℤ)] :=
        hlin ▸ hh.trans hr
      have hpar : v 1%4=2 := by
        dsimp [v]
        simpa using (show ((s.2.val:ℕ):ℤ)%4=2 by exact_mod_cast hy)
      obtain ⟨k,hk⟩ := valuation_one_orbit zM zL _ _ hzM hzL hf00 v hpar _ ht4 (a-1)
      refine ⟨k,?_⟩
      rwa [show 2+(a-1)=a+1 by omega] at hk
  obtain ⟨k,hk⟩ := hlift
  let w := zeroMat zM zL^k*ᵥ v
  have hwp (n : ℕ) : pairOf (m*(2^a*e)) (2^a) (zeroMat zM zL^n*ᵥ v)=D.zstep^[n] s := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',←mulVec_mulVec,hzact,ih,Function.iterate_succ_apply']
  have hw : pairOf (m*(2^a*e)) (2^a) w=D.zstep^[k] s := hwp k
  let t := F (D.zstep^[k] s)
  refine ⟨t,hfReach _ (D.zstep_iterate_reach (by omega) s hs k),?_⟩
  have ht := rep_action F w
  rw [hw] at ht
  change pairOf (m*(2^a*e)) (2^a) (rep F*ᵥ w)=t at ht
  have hot : D.oddX t=(r:ZMod (m*e)) := (hfOdd _ _ (D.zstep_iterate_odd hm s k)).trans htarget
  have ho' := oddX_intPair D (rep F*ᵥ w) r (ht ▸ hot)
  have ht2 : (rep F*ᵥ w) 0 ≡ (r:ℤ) [ZMOD (2^(a+1):ℤ)] := by
    rw [vec_apply,←lin_apply]
    exact hk
  have hc := mixed_CRT_cast m e a hm4 he ho' ht2
  have heq : m*e*2^a=m*(2^a*e) := by ring
  -- avoid dependent casts using the integer congruence before transporting the modulus.
  have hc' := (ZMod.intCast_eq_intCast_iff _ _ _).mp hc
  rw [heq] at hc'
  have hc'' : ((rep F*ᵥ w) 0:ZMod (m*(2^a*e)))=(r:ZMod (m*(2^a*e))) := by
    exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr hc')
  exact (congrArg Prod.fst ht).symm.trans hc''

end EvenAry.Truncated.MixedSetup
