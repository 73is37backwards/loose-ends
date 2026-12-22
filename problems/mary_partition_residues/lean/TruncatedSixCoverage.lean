module

public import problems.mary_partition_residues.lean.TruncatedSixSeeds
public import problems.mary_partition_residues.lean.SixaryResidues
public import problems.mary_partition_residues.lean.EvenAryArithmetic

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicZeroOrbit Odd2Scalar SmoothOdd

variable {m e a : ℕ} [NeZero m] [NeZero e]
variable (D : MixedSetup m e a) (hm : 3≤m) (hm4 : m%4=2) (he : Odd e) (ha : 3≤a)
variable (zM zL : ℤ) (hzM : zM%4=2) (hzL : zL%4=1)
variable (hzact : ∀ v : Vec, pairOf (m*(2^a*e)) (2^a) (zeroMat zM zL *ᵥ v) =
      D.zstep (pairOf (m*(2^a*e)) (2^a) v))
include hm hm4 he ha hzM hzL hzact

theorem word_orbit (w : List ℕ) (hw : Odd2Scalar.valid m w) (hwo : ∀ j∈w,Odd j)
    (s : D.Pair) (hs : D.Reach (by omega) s) (r : ℕ)
    (htarget : D.oddX (D.word w s)=(r:ZMod (m*e)))
    (hseed : s.2.val%2=1 ∨ (s.2.val%4=2 ∧ (D.word w s).1.val%4=r%4)) :
    ∃ t : D.Pair, D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) := by
  obtain ⟨h0,h1⟩:=D.word_odd_rep ha hm4 w hw hwo
  exact D.six_orbit_transport hm hm4 he ha zM zL hzM hzL hzact (D.word w)
    (fun s hs=>D.word_reach (by omega) w hw s hs)
    (fun s t h=>by rw [D.word_odd_projection hm w hw,D.word_odd_projection hm w hw,h])
    h0 h1 s hs r htarget hseed

theorem direct_orbit (s : D.Pair) (hs : D.Reach (by omega) s) (r : ℕ)
    (htarget : D.oddX s=(r:ZMod (m*e))) (hseed : s.2.val%2=1) :
    ∃ t : D.Pair, D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) :=
  D.word_orbit hm hm4 he ha zM zL hzM hzL hzact [] (by simp [Odd2Scalar.valid]) (by simp)
    s hs r htarget (Or.inl hseed)

theorem even_target (H : Supported m e) (r : ℕ) (hr : 2∣r) :
    ∃ t : D.Pair, D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) := by
  obtain ⟨w,hw,hv⟩:=effective_seed_two (N:=D.N) hm hm4 he H (by have := D.hN;omega) hr
  let s := D.eff 2 (1,0)
  have hs : D.Reach (by omega) s := D.reach_eff_from0 (by omega) _ (D.reach0_init (by omega)) 2 (by omega)
  have hsc : D.oddX s=(Mary.effective m (by omega) D.N 2:ZMod (m*e)) := by
    dsimp [s]
    rw [D.eff_odd_scalar hm 2 (by omega),D.oddX_init,mul_one]
  let t := D.word w s
  have ht := D.word_reach (by omega) w hw s hs
  have htarget := D.word_seed hm w hw 2 r hv s hsc
  obtain ⟨hx,hy⟩ := D.seed_two_parity hm ha hm4
  obtain ⟨_,hyt⟩ := D.word_even_odd ha hm4 w hw s hx hy
  have hyt' := congrArg ZMod.val hyt
  rw [D.y2_val] at hyt'
  exact D.direct_orbit hm hm4 he ha zM zL hzM hzL hzact t ht r htarget (by change (D.word w s).2.val%2=1 at hyt'; exact hyt')

end EvenAry.Truncated.MixedSetup

namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicZeroOrbit Odd2Scalar SmoothOdd
variable {e a : ℕ} [NeZero e]
variable (D : MixedSetup 6 e a) (he : Odd e) (ha : 3≤a)
variable (zM zL : ℤ) (hzM : zM%4=2) (hzL : zL%4=1)
variable (hzact : ∀ v : Vec, pairOf (6*(2^a*e)) (2^a) (zeroMat zM zL *ᵥ v) =
      D.zstep (pairOf (6*(2^a*e)) (2^a) v))
include he ha hzM hzL hzact

theorem three_target (H : Supported 6 e) (r : ℕ) (hr : 3∣r) (hro : Odd r) :
    ∃ t : D.Pair, D.Reach (by decide : 2≤6) t ∧ t.1=(r:ZMod (6*(2^a*e))) := by
  obtain ⟨w,hw,hwo,hv⟩:=effective_seed_three_six (N:=D.N) he H (by have := D.hN;omega) hr hro
  let s := D.eff 3 (1,0)
  have hs : D.Reach (by decide : 2≤6) s := D.reach_eff_from0 (by decide) _ (D.reach0_init (by decide)) 3 (by decide)
  have hsc : D.oddX s=(Mary.effective 6 (by decide) D.N 3:ZMod (6*e)) := by
    dsimp [s]
    rw [D.eff_odd_scalar (by decide) 3 (by decide),D.oddX_init,mul_one]
  have htarget := D.word_seed (by decide) w hw 3 r hv s hsc
  have hy := D.seed_three_parity ha
  have hy' := congrArg ZMod.val hy
  rw [D.y2_val] at hy'
  exact D.word_orbit (by decide) (by decide) he ha zM zL hzM hzL hzact w hw hwo
    s hs r htarget (Or.inl (by change (D.eff 3 (1,0)).2.val%2=1 at hy'; exact hy'))

omit he hzM hzL hzact in
theorem seed_five_val4 : (D.eff 5 (1,0)).2.val%4=2 := by
  have h4q : 4∣2^a := by rw [show 4=2^2 by decide];exact pow_dvd_pow _ (by omega)
  have h := effectivePair_low4 6 (2^a) e D.n D.N 4 D.cop h4q D.H D.hn D.H0
    (by decide) (tri_odd_of_mod4_two 6 (by decide)) D.hN8 (1,0)
  have hy := congrArg Prod.snd h
  change ZMod.castHom h4q (ZMod 4) (D.eff 5 (1,0)).2 = _ at hy
  simp only [pairReduce,map_one,map_zero,reduce,mul_one,mul_zero,add_zero] at hy
  have hh : ZMod.castHom h4q (ZMod 4) (D.eff 5 (1,0)).2=(2:ZMod 4) := hy.trans (by decide)
  rw [← ZMod.natCast_zmod_val (D.eff 5 (1,0)).2,map_natCast] at hh
  have hh' := congrArg ZMod.val hh
  rw [ZMod.val_natCast] at hh'
  exact hh'

omit [NeZero e] he hzM hzL hzact in
theorem reachable_unit_mod4 (s : D.Pair) (hs : D.Reach (by decide : 2≤6) s)
    (r : ℕ) (hr : r.Coprime (6*e)) (hodd : D.oddX s=(r:ZMod (6*e))) :
    s.1.val%4=1 := by
  obtain ⟨t,ht,heq⟩:=hs
  have hx : (Mary.block 6 (by decide) t:ZMod (6*(2^a*e)))=s.1 := congrArg Prod.fst heq
  have hodd' := congrArg (ZMod.castHom (Nat.mul_dvd_mul_left 6 (dvd_mul_left e (2^a))) (ZMod (6*e))) hx
  rw [map_natCast] at hodd'
  change (Mary.block 6 (by decide) t:ZMod (6*e))=D.oddX s at hodd'
  rw [hodd] at hodd'
  have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hodd').of_dvd (dvd_mul_right 6 e)
  change Mary.block 6 (by decide) t%6=r%6 at hmod
  have hcop := hr.of_dvd_right (dvd_mul_right 6 e)
  have heq' : Mary.block 6 (by decide) t%6=1 ∨ Mary.block 6 (by decide) t%6=5 := by
    rw [hmod]
    have hh : Nat.gcd (r%6) 6=1 := by
      rw [← Nat.gcd_rec]
      exact Nat.coprime_iff_gcd_eq_one.mp hcop.symm
    have hlt : r%6<6 := by omega
    interval_cases r%6 <;> norm_num at hh
    all_goals decide
  have h := (Sixary.unit_invariant (Mary.block_zero 6 (by decide)) (Mary.block_succ 6 (by decide)) t heq').1
  have hm4 : 4∣6*(2^a*e) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (show 4∣2^a by rw [show 4=2^2 by decide];exact pow_dvd_pow _ (by omega)) e) 6
  rw [←hx,ZMod.val_natCast,Nat.mod_mod_of_dvd _ hm4,h]

theorem five_target (H : Supported 6 e) (r : ℕ) (hr : r.Coprime (6*e)) (hr4 : r%4=1) :
    ∃ t : D.Pair, D.Reach (by decide : 2≤6) t ∧ t.1=(r:ZMod (6*(2^a*e))) := by
  obtain ⟨w,hw,hwu,hv⟩:=effective_seed_five_six (N:=D.N) he H (by have := D.hN;omega) hr
  have hwo : ∀ j∈w,Odd j := fun j hj=>Nat.coprime_two_right.mp ((hwu j hj).of_dvd_right (by decide : 2∣6))
  let s := D.eff 5 (1,0)
  have hs : D.Reach (by decide : 2≤6) s := D.reach_eff_from0 (by decide) _ (D.reach0_init (by decide)) 5 (by decide)
  have hsc : D.oddX s=(Mary.effective 6 (by decide) D.N 5:ZMod (6*e)) := by
    dsimp [s]
    rw [D.eff_odd_scalar (by decide) 5 (by decide),D.oddX_init,mul_one]
  have htarget := D.word_seed (by decide) w hw 5 r hv s hsc
  have hyt := D.seed_five_val4 ha
  have hc := D.reachable_unit_mod4 ha _ (D.word_reach (by decide) w hw s hs) r hr htarget
  exact D.word_orbit (by decide) (by decide) he ha zM zL hzM hzL hzact w hw hwo s hs r htarget
    (Or.inr ⟨hyt,hc.trans hr4.symm⟩)

end EvenAry.Truncated.MixedSetup
