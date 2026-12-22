module

public import problems.mary_partition_residues.lean.TruncatedWordActions
public import problems.mary_partition_residues.lean.TruncatedTableBridge
public import problems.mary_partition_residues.lean.Odd2LiftAssembly

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix Odd2Scalar SmoothOdd
variable {m e a : ℕ} [NeZero m] [NeZero e]

omit [NeZero m] [NeZero e] in
theorem start_pair (D : MixedSetup m e a) :
    pairOf (m*(2^a*e)) (2^a) startVec=((1,0):D.Pair) := by
  ext <;> simp [pairOf,startVec]

theorem word_matrix (D : MixedSetup m e a) (w : List ℕ) (v : Vec) :
    pairOf (m*(2^a*e)) (2^a) (applyWord (w.map (fun j=>rep (D.eff j))) v)=
      D.word w (pairOf _ _ v) := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  induction w generalizing v with
  | nil => rfl
  | cons j w ih =>
    change pairOf _ _ (applyWord (w.map (fun j=>rep (D.eff j))) (rep (D.eff j) *ᵥ v)) =
      D.word w (D.eff j (pairOf _ _ v))
    rw [ih,rep_action]

theorem seed_odd_word (D : MixedSetup m e a) (hm : 3≤m) (he : Odd e)
    (H : Supported m e) (r : ℕ) :
    ∃ v : Vec, D.Reach0 (by omega) (pairOf (m*(2^a*e)) (2^a) v) ∧
      D.oddX (pairOf _ _ v)=(r:ZMod (m*e)) := by
  obtain ⟨w,hw,hv⟩ := effective_word (N:=D.N) hm he H (by have := D.hN; omega) r
  let v := applyWord (w.map (fun j=>rep (D.eff j))) startVec
  refine ⟨v,?_,?_⟩
  · rw [show v=applyWord (w.map (fun j=>rep (D.eff j))) startVec from rfl,word_matrix,start_pair D]
    exact D.word_reach0 (by omega) w hw _ (D.reach0_init (by omega))
  · rw [show v=applyWord (w.map (fun j=>rep (D.eff j))) startVec from rfl,word_matrix,start_pair D,
      D.word_odd_projection hm w hw,D.oddX_init,mul_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv

theorem eff_rep_low4 (D : MixedSetup m e a) (ha : 3≤a)
    (hme : 2∣m) (hc : Odd (tri m)) (j : ℕ) (hj : 1≤j) :
    (rep (D.eff j)) 0 0%8=(j:ℤ)%8 ∧
    (rep (D.eff j)) 0 1%8=(m:ℤ)%8 ∧
    (rep (D.eff j)) 1 0%4=(tri (j-1):ℤ)%4 ∧
    (rep (D.eff j)) 1 1%4=((tri m+m*(j-1):ℕ):ℤ)%4 := by
  have h4q : 4∣2^a := by rw [show 4=2^2 by decide]; exact pow_dvd_pow _ (by omega)
  have hh := effectivePair_rep_low4 m (2^a) e D.n D.N (j-1) D.cop h4q D.H D.hn D.H0 hme hc D.hN8
  simpa only [eff,show j-1+1=j by omega] using hh

theorem eff_rep_even_odd (D : MixedSetup m e a) (ha : 3≤a)
    (hme : 2∣m) (hc : Odd (tri m)) (j : ℕ) (hj : 1≤j) :
    (rep (D.eff j)) 0 1%2=0 ∧ (rep (D.eff j)) 1 1%2=1 := by
  obtain ⟨_,h01,_,h11⟩ := D.eff_rep_low4 ha hme hc j hj
  have hm2 : (m:ℤ)%2=0 := by exact_mod_cast Nat.mod_eq_zero_of_dvd hme
  have hc2 : (tri m:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp hc
  have hmix : ((tri m+m*(j-1):ℕ):ℤ)%2=1 := by
    push_cast
    rw [Int.add_emod,Int.mul_emod,hm2,zero_mul,Int.zero_emod,hc2]
    decide
  omega

theorem seed_even_word (D : MixedSetup m e a) (hm : 3≤m) (hm4 : m%4=2)
    (hm8 : m%8=2) (ha : 3≤a) (he : Odd e) (H : Supported m e) (r : ℕ) (hr : Even r)
    (Cf : D.Pair→+D.Pair) (C : Mat)
    (hCa : ∀ v, pairOf (m*(2^a*e)) (2^a) (C *ᵥ v)=Cf (pairOf _ _ v))
    (hCr : ∀ s,D.Reach0 (by omega) s→D.Reach0 (by omega) (Cf s))
    (hCp : ∀ s,D.oddX (Cf s)=D.oddX s)
    (hc00 : C 0 0%4=3) (hc10 : C 1 0%4=0) :
    ∃ v w : Vec,
      D.Reach0 (by omega) (pairOf (m*(2^a*e)) (2^a) v) ∧
      D.Reach0 (by omega) (pairOf (m*(2^a*e)) (2^a) w) ∧
      D.oddX (pairOf _ _ v)=(r:ZMod (m*e)) ∧ D.oddX (pairOf _ _ w)=(r:ZMod (m*e)) ∧
      v 0%2=0 ∧ v 1%2=1 ∧ w 0%8=(-v 0)%8 ∧ w 1%4=(-v 1)%4 := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  let F := rep (D.eff 2)
  let v0 := F *ᵥ startVec
  let w0 := F *ᵥ (C *ᵥ startVec)
  have hm2 : 2∣m := by omega
  have hc := tri_odd_of_mod4_two m hm4
  obtain ⟨hf00,hf01,hf10,_⟩ := D.eff_rep_low4 ha hm2 hc 2 (by decide)
  have hf00' : F 0 0%8=2 := hf00
  have hf01' : F 0 1%8=2 := by
    change F 0 1%8=(m:ℤ)%8 at hf01
    have hm8' : (m:ℤ)%8=2 := by exact_mod_cast hm8
    exact hf01.trans hm8'
  have hf10' : F 1 0%4=1 := by simpa [tri] using hf10
  have hseed := seed_pair_neg F C hf00' hf01' hf10' hc00 hc10
  change v0 0%8=2 ∧ v0 1%4=1 ∧ w0 0%8=6 ∧ w0 1%4=3 ∧
    w0 0%8=(-v0 0)%8 ∧ w0 1%4=(-v0 1)%4 at hseed
  obtain ⟨hv0,hv1,hw0,hw1,hneg0,hneg1⟩ := hseed
  have hvr : D.Reach0 (by omega) (pairOf (m*(2^a*e)) (2^a) v0) := by
    rw [show v0=rep (D.eff 2) *ᵥ startVec from rfl,rep_action,start_pair D]
    exact D.reach0_eff (by omega) _ (D.reach0_init (by omega)) 2 (by omega)
  have hwr : D.Reach0 (by omega) (pairOf (m*(2^a*e)) (2^a) w0) := by
    rw [show w0=rep (D.eff 2) *ᵥ (C *ᵥ startVec) from rfl,rep_action,hCa,start_pair D]
    exact D.reach0_eff (by omega) _ (hCr _ (D.reach0_init (by omega))) 2 (by omega)
  have hvp : D.oddX (pairOf _ _ v0)=(Mary.effective m (by omega) D.N 2:ZMod (m*e)) := by
    rw [show v0=rep (D.eff 2) *ᵥ startVec from rfl,rep_action,start_pair D,
      D.eff_odd_scalar hm 2 (by omega),D.oddX_init,mul_one]
  have hwp : D.oddX (pairOf _ _ w0)=(Mary.effective m (by omega) D.N 2:ZMod (m*e)) := by
    rw [show w0=rep (D.eff 2) *ᵥ (C *ᵥ startVec) from rfl,rep_action,hCa,start_pair D,
      D.eff_odd_scalar hm 2 (by omega),hCp,D.oddX_init,mul_one]
  obtain ⟨word,hw,hval⟩ := effective_seed_two (N:=D.N) hm hm4 he H (by have := D.hN; omega) (even_iff_two_dvd.mp hr)
  let L := word.map (fun j=>rep (D.eff j))
  have hL : ∀ A∈L,A 0 1%2=0 ∧ A 1 1%2=1 := by
    intro A hA
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hA
    exact D.eff_rep_even_odd ha hm2 hc j (hw j hj).1
  obtain ⟨hl0,hl1,hln0,hln1⟩ := word_low_neg L hL v0 w0 (by omega) (by omega) hneg0 hneg1
  refine ⟨applyWord L v0,applyWord L w0,?_,?_,?_,?_,hl0,hl1,hln0,hln1⟩
  · rw [show applyWord L v0=applyWord (word.map (fun j=>rep (D.eff j))) v0 from rfl,word_matrix]
    exact D.word_reach0 (by omega) word hw _ hvr
  · rw [show applyWord L w0=applyWord (word.map (fun j=>rep (D.eff j))) w0 from rfl,word_matrix]
    exact D.word_reach0 (by omega) word hw _ hwr
  · rw [show applyWord L v0=applyWord (word.map (fun j=>rep (D.eff j))) v0 from rfl,word_matrix]
    exact D.word_seed hm word hw 2 r hval _ hvp
  · rw [show applyWord L w0=applyWord (word.map (fun j=>rep (D.eff j))) w0 from rfl,word_matrix]
    exact D.word_seed hm word hw 2 r hval _ hwp

end EvenAry.Truncated.MixedSetup
