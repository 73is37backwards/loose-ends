module

public import problems.mary_partition_residues.lean.BinaryActualAssembly
public import problems.mary_partition_residues.lean.BinaryStableSetup
public import problems.mary_partition_residues.lean.BinaryRaw

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Polynomial
open scoped Polynomial
variable {a : ℕ}

def binScalar (D : MixedSetup 2 1 a) (s : D.binS) : ℕ :=
  s.1.val+(s.2 ⟨0,by have := D.hn; omega⟩).val

theorem bin_fixed_line (D : MixedSetup 2 1 a) (s : D.binS)
    (hs : D.binProj s=s) :
    s.2=s.2 ⟨0,by have := D.hn; omega⟩ • (binaryH (R:=ZMod (2^a*1)) D.n) := by
  have hh := D.line
  rw [D.binary_H] at hh
  have hline (q : ℕ) (hq : q=2^a) : ∀ v : Fin D.n→ZMod q, (zeroT 2 D.n)^[D.N] v=v →
      v=v ⟨0,by have := D.hn; omega⟩ • (binaryH (R:=ZMod q) D.n) := by
    subst q
    exact hh
  apply hline (2^a*1) (Nat.mul_one _)
  rw [←zero_iterate_snd 2 (2^a*1) D.n (by have := D.hn; omega) D.N s]
  have hfix := congrArg Prod.snd hs
  unfold binProj at hfix
  rw [iterHom_apply] at hfix
  exact hfix

theorem bin_seed_eq (D : MixedSetup 2 1 a) :
    D.binSeed=D.binProj ((2:ZMod (2*(2^a*1))),low D.n (1:(ZMod (2^a*1))[X])) := by
  let q := 2^a*1
  let : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hraw := binary_raw_rank_one q D.n (by have := D.hn; omega) D.nilMixed
    (1:ZMod (2*q)) (0:ZMod q)
  have hq : 0<q := by dsimp [q]; positivity
  have hone : (1:ZMod (2*q)).val=1 := ZMod.val_one'' (by omega)
  rw [hone,ZMod.val_zero,add_zero,one_smul,zero_smul] at hraw
  change D.binProj (step 2 q D.n 1 (by have := D.hn; omega) (1,0)) = _
  rw [hraw]

/-- Every projected binary state is sent by the projected digit 1
to its scalar times the same reachable seed. -/
theorem binE_rank (D : MixedSetup 2 1 a) (s : D.binS) (hs : D.binProj s=s) :
    D.binE s=(D.binScalar s) • D.binSeed := by
  let q := 2^a*1
  let : NeZero q := ⟨by dsimp [q]; positivity⟩
  let y := s.2 ⟨0,by have := D.hn; omega⟩
  have hpoly := D.bin_fixed_line s hs
  have heq : s=(s.1,y • (binaryH (R:=ZMod q) D.n)) := Prod.ext rfl hpoly
  have hraw : step 2 q D.n 1 (by have := D.hn; omega) s =
      (D.binScalar s) • ((2:ZMod (2*q)),low D.n (1:(ZMod q)[X])) := by
    calc
      _ = step 2 q D.n 1 (by have := D.hn; omega) (s.1,y • binaryH D.n) := congrArg _ heq
      _ = _ := binary_raw_rank_one q D.n (by have := D.hn; omega) D.nilMixed s.1 y
  change D.binProj (step 2 q D.n 1 (by have := D.hn; omega) s)=_
  rw [hraw,map_nsmul,←D.bin_seed_eq]

theorem bin_seed_scalar (D : MixedSetup 2 1 a) :
    D.binE D.binSeed=(D.binScalar D.binSeed) • D.binSeed := by
  obtain ⟨t,ht,hte,hfixed⟩ := D.reach_seed
  exact D.binE_rank _ hfixed

theorem bin_W_scalar (D : MixedSetup 2 1 a) :
    D.binE (D.binW D.binSeed)=(D.binScalar (D.binW D.binSeed)) • D.binSeed := by
  obtain ⟨t,ht,hte,hfixed⟩ := D.reach_W D.binSeed D.reach_seed
  exact D.binE_rank _ hfixed

/-- All remaining arithmetic is in the six low residues of the
actual seed, macro, and terminal reads. -/
theorem binary_coverage_low (D : MixedSetup 2 1 a) (ha : 4≤a)
    (hα : D.binScalar D.binSeed %8=7)
    (hβ : D.binScalar (D.binW D.binSeed)%16=9)
    (hf0 : (D.binTerminal 0 D.binSeed).val%16=10)
    (hf1 : (D.binTerminal 1 D.binSeed).val%16=14)
    (hf2 : (D.binTerminal 2 D.binSeed).val%32=4)
    (hf3 : (D.binTerminal 3 D.binSeed).val%32=12)
    (r K : ℕ) (hr : 2∣r) (hr8 : r%8≠0) :
    ∃ n>K,(Mary.b 2 (by decide) n:ZMod (2^(a+1)))=(r:ZMod (2^(a+1))) := by
  have hmod : 2*(2^a*1)=2^(a+1) := by simp [pow_succ']
  let f := fun j=> (D.binTerminal j D.binSeed).val
  let g := ZMod.castHom (show 2^(a+1)∣2*(2^a*1) by rw [hmod]) (ZMod (2^(a+1)))
  let P : Fin 4→D.binS→+ZMod (2^(a+1)) := fun j=>g.toAddMonoidHom.comp (D.binTerminal j)
  have hP (j : Fin 4) : P j D.binSeed=(f j:ZMod (2^(a+1))) := by
    change g (D.binTerminal j D.binSeed)=(f j:ZMod (2^(a+1)))
    rw [←map_natCast g,ZMod.natCast_zmod_val]
  obtain ⟨s,hs,j,hj⟩ := BinaryScalar.abstract_coverage ha hα hβ D.binReach D.binE D.binW
    D.binSeed D.reach_seed D.reach_E D.reach_W D.bin_seed_scalar D.bin_W_scalar P f hP hf0 hf1 hf2 hf3 hr hr8
  obtain ⟨n,hn,hnv⟩ := D.terminal_unbounded s hs j K
  refine ⟨n,hn,?_⟩
  have h := congrArg g hnv
  change g (Mary.b 2 (by decide) n : ZMod (2*(2^a*1)))=P j s at h
  rw [map_natCast,hj] at h
  exact h

end EvenAry.Truncated.MixedSetup
