module

public import problems.mary_partition_residues.lean.TwoAdicStateMatrix
public import problems.mary_partition_residues.lean.Odd2ScalarSeeds

@[expose] public section

noncomputable section
namespace Odd2LiftAssembly
open Matrix TwoAdicOrbit TwoAdicStateMatrix

abbrev PairM (m e a : ℕ) := Pair (m*(2^a*e)) (2^a)

def oddPart (m e a : ℕ) (s : PairM m e a) : ZMod (m*e) :=
  ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_left e (2^a))) (ZMod (m*e)) s.1

theorem oddPart_pairOf {m e a : ℕ} (v : Vec) :
    oddPart m e a (pairOf (m*(2^a*e)) (2^a) v)=(v 0:ZMod (m*e)) := by
  simp [oddPart,pairOf]

theorem oddPart_congr {m e a r : ℕ} {v : Vec}
    (h : oddPart m e a (pairOf (m*(2^a*e)) (2^a) v)=(r:ZMod (m*e))) :
    v 0 ≡ (r:ℤ) [ZMOD ((m*e:ℕ):ℤ)] := by
  rw [oddPart_pairOf,←Int.cast_natCast] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h

theorem mixed_target {m e a r : ℕ} (hm : m%4=2) (he : Odd e) (v : Vec)
    (ho : oddPart m e a (pairOf (m*(2^a*e)) (2^a) v)=(r:ZMod (m*e)))
    (ht : v 0 ≡ (r:ℤ) [ZMOD (2^(a+1):ℤ)]) :
    (pairOf (m*(2^a*e)) (2^a) v).1=(r:ZMod (m*(2^a*e))) := by
  have hc := mixed_CRT_cast m e a hm he (oddPart_congr ho) ht
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).mp hc
  change (v 0:ZMod (m*(2^a*e))) = (r:ZMod (m*(2^a*e)))
  rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff]
  convert h using 1
  push_cast
  ring

theorem iterate_reach {S : Type*} (R : S→Prop) (P : S→ZMod n)
    (f : S→S) (hr : ∀ s,R s→R (f s)) (hp : ∀ s,P (f s)=P s)
    (s : S) (hs : R s) (j : ℕ) : R (f^[j] s) ∧ P (f^[j] s)=P s := by
  induction j with
  | zero => exact ⟨hs,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hr _ ih.1,(hp _).trans ih.2⟩

/-- Assemble the 2-adic odd-target lift with an unchanged odd component. -/
theorem lift_odd {m e a r : ℕ} (hm : m%4=2) (he : Odd e) (ha : 3≤a)
    (R : PairM m e a→Prop) (Cf Kf : PairM m e a→+PairM m e a) (C K : Mat)
    (hCa : ∀ v, pairOf (m*(2^a*e)) (2^a) (C *ᵥ v)=Cf (pairOf _ _ v))
    (hKa : ∀ v, pairOf (m*(2^a*e)) (2^a) (K *ᵥ v)=Kf (pairOf _ _ v))
    (hCr : ∀ s,R s→R (Cf s)) (hKr : ∀ s,R s→R (Kf s))
    (hCp : ∀ s,oddPart m e a (Cf s)=oddPart m e a s)
    (hKp : ∀ s,oddPart m e a (Kf s)=oddPart m e a s)
    (hc00 : C 0 0%4=3) (hc01 : C 0 1%4=0)
    (hk00 : K 0 0%8=5) (hk01 : K 0 1%8=0)
    (hk10 : K 1 0%4=0) (hk11 : K 1 1%4=1)
    (v : Vec) (hv : R (pairOf (m*(2^a*e)) (2^a) v))
    (hvp : oddPart m e a (pairOf (m*(2^a*e)) (2^a) v)=(r:ZMod (m*e)))
    (hr : Odd r) : ∃ s,R s ∧ s.1=(r:ZMod (m*(2^a*e))) := by
  have hro : (r:ℤ)%2=1 := by exact_mod_cast (Nat.odd_iff.mp hr)
  have hvodd : v 0%2=1 := by
    have hm2 : 2∣m := by omega
    have hh := (oddPart_congr hvp).of_dvd (show (2:ℤ)∣((m*e:ℕ):ℤ) by exact_mod_cast hm2.trans (dvd_mul_right m e))
    change v 0%2=(r:ℤ)%2 at hh
    exact hh.trans hro
  obtain ⟨z,hz,n,hn⟩ := odd_lift C K hc00 hc01 hk00 hk01 hk10 hk11
    v hvodd r hro (a-1)
  have hzR : R (pairOf (m*(2^a*e)) (2^a) z) := by
    rcases hz with rfl|rfl
    · exact hv
    · rw [hCa]; exact hCr _ hv
  have hzP : oddPart m e a (pairOf (m*(2^a*e)) (2^a) z)=(r:ZMod (m*e)) := by
    rcases hz with rfl|rfl
    · exact hvp
    · rw [hCa,hCp,hvp]
  have hiter := iterate_reach R (oddPart m e a) Kf hKr hKp _ hzR n
  let w := K^n *ᵥ z
  have hw : pairOf (m*(2^a*e)) (2^a) w=Kf^[n] (pairOf _ _ z) :=
    matrix_action_power Kf K hKa n z
  refine ⟨pairOf _ _ w,?_,?_⟩
  · rw [hw]; exact hiter.1
  · apply mixed_target hm he w
    · rw [hw,hiter.2,hzP]
    · simpa only [w,show 2+(a-1)=a+1 by omega] using hn

/-- Assemble the four even seed classes and C² lifts with an unchanged odd component. -/
theorem lift_even {m e a r : ℕ} (hm : m%4=2) (he : Odd e) (ha : 3≤a)
    (R : PairM m e a→Prop) (Tf Cf C2f : PairM m e a→+PairM m e a) (T C C2 : Mat)
    (hTa : ∀ v, pairOf (m*(2^a*e)) (2^a) (T *ᵥ v)=Tf (pairOf _ _ v))
    (hCa : ∀ v, pairOf (m*(2^a*e)) (2^a) (C *ᵥ v)=Cf (pairOf _ _ v))
    (hC2a : ∀ v, pairOf (m*(2^a*e)) (2^a) (C2 *ᵥ v)=C2f (pairOf _ _ v))
    (hTr : ∀ s,R s→R (Tf s)) (hCr : ∀ s,R s→R (Cf s)) (hC2r : ∀ s,R s→R (C2f s))
    (hTp : ∀ s,oddPart m e a (Tf s)=oddPart m e a s)
    (hCp : ∀ s,oddPart m e a (Cf s)=oddPart m e a s)
    (hC2p : ∀ s,oddPart m e a (C2f s)=oddPart m e a s)
    (ht00 : T 0 0%4=1) (ht01 : T 0 1%4=2) (ht10 : T 1 0%2=0) (ht11 : T 1 1%2=1)
    (hc00 : C 0 0%4=3) (hc01 : C 0 1%8=4) (hc10 : C 1 0%2=0) (hc11 : C 1 1%2=1)
    (hs00 : C2 0 0%8=1) (hs01 : C2 0 1%16=8) (hs10 : C2 1 0%8=0) (hs11 : C2 1 1%8=1)
    (v w : Vec) (hv : R (pairOf (m*(2^a*e)) (2^a) v))
    (hw : R (pairOf (m*(2^a*e)) (2^a) w))
    (hvp : oddPart m e a (pairOf (m*(2^a*e)) (2^a) v)=(r:ZMod (m*e)))
    (hwp : oddPart m e a (pairOf (m*(2^a*e)) (2^a) w)=(r:ZMod (m*e)))
    (hv0 : v 0%2=0) (hv1 : v 1%2=1)
    (hneg0 : w 0%8=(-v 0)%8) (hneg1 : w 1%4=(-v 1)%4)
    (hr : Even r) : ∃ s,R s ∧ s.1=(r:ZMod (m*(2^a*e))) := by
  have hre : (r:ℤ)%2=0 := by exact_mod_cast (Nat.even_iff.mp hr)
  obtain ⟨z,hz,n,hn⟩ := even_lift T C C2 ht00 ht01 ht10 ht11
    hc00 hc01 hc10 hc11 hs00 hs01 hs10 hs11 v w hv0 hv1 hneg0 hneg1
    r hre (a-2)
  have hzR : R (pairOf (m*(2^a*e)) (2^a) z) := by
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hv
    · exact hw
    · rw [hTa]; exact hTr _ hv
    · rw [hTa]; exact hTr _ hw
    · rw [hCa]; exact hCr _ hv
    · rw [hCa,hTa]; exact hCr _ (hTr _ hv)
  have hzP : oddPart m e a (pairOf (m*(2^a*e)) (2^a) z)=(r:ZMod (m*e)) := by
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hvp
    · exact hwp
    · rw [hTa,hTp,hvp]
    · rw [hTa,hTp,hwp]
    · rw [hCa,hCp,hvp]
    · rw [hCa,hTa,hCp,hTp,hvp]
  have hiter := iterate_reach R (oddPart m e a) C2f hC2r hC2p _ hzR n
  let u := C2^n *ᵥ z
  have hu : pairOf (m*(2^a*e)) (2^a) u=C2f^[n] (pairOf _ _ z) :=
    matrix_action_power C2f C2 hC2a n z
  refine ⟨pairOf _ _ u,?_,?_⟩
  · rw [hu]; exact hiter.1
  · apply mixed_target hm he u
    · rw [hu,hiter.2,hzP]
    · simpa only [u,show 3+(a-2)=a+1 by omega] using hn

end Odd2LiftAssembly
