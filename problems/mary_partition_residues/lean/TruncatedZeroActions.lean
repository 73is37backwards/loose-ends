module

public import problems.mary_partition_residues.lean.TruncatedCommutatorActions
public import problems.mary_partition_residues.lean.TruncatedZeroBridge

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicZeroOrbit

theorem tri_mod4_of_mod8_six (m : ℕ) (hm : m%8=6) : tri m%4=1 := by
  let k := m/8
  have he : m=8*k+6 := by dsimp [k]; omega
  rw [tri_eq_half,he,show (8*k+6)*(8*k+6+1)=((4*k+3)*(8*k+7))*2 by ring,
    Nat.mul_div_cancel _ (by decide : 0<2),Nat.mul_mod]
  rw [show (4*k+3)%4=3 by omega,show (8*k+7)%4=3 by omega]

namespace MixedSetup
variable {m e a : ℕ} [NeZero m] [NeZero e]

omit [NeZero m] [NeZero e] in
theorem lam_mod4 (D : MixedSetup m e a) (ha : 3≤a) (hm : m%8=6) :
    D.lam.val%4=1 := by
  have h4q : 4∣2^a := by rw [show 4=2^2 by decide]; exact pow_dvd_pow _ (by omega)
  let f := ZMod.castHom h4q (ZMod 4)
  have hc : f D.lam=1 := by
    rw [D.lamFormula,map_add,map_mul,map_mul,map_natCast,map_natCast]
    have hm0 : (m:ZMod 4)*(m:ZMod 4)=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
      refine ⟨(m/2)*(m/2),?_⟩
      have hh : m=2*(m/2) := by omega
      conv_lhs => rw [hh]
      ring
    rw [hm0,zero_mul,zero_add]
    exact (ZMod.natCast_eq_natCast_iff (tri m) 1 4).mpr (by
      change tri m%4=1%4
      rw [tri_mod4_of_mod8_six m hm])
  have hh : f (D.lam.val:ZMod (2^a))=1 := by rwa [ZMod.natCast_zmod_val]
  rw [map_natCast,← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hh
  exact hh

omit [NeZero m] [NeZero e] in
theorem lam_mod4_int (D : MixedSetup m e a) (ha : 3≤a) (hm : m%8=6) :
    (D.lam.val:ℤ)%4=1 := by exact_mod_cast D.lam_mod4 ha hm

omit [NeZero m] in
/-- Zero action on the projected 2-adic pair, exactly the matrix used by the orbit lemmas. -/
theorem zstep_iterate_low (D : MixedSetup m e a) (s : D.Pair) (v : Vec)
    (hv : pairReduce m (2^a) e (2^a) (dvd_refl _) s=pairOf (m*2^a) (2^a) v)
    (k : ℕ) :
    pairReduce m (2^a) e (2^a) (dvd_refl _) (D.zstep^[k] s)=
      pairOf (m*2^a) (2^a) ((zeroMat m D.lam.val)^k *ᵥ v) := by
  exact pairReduce_zero_iterate m (2^a) e D.cop D.lam s v hv k

/-- The actual matrix representative of zero has diagonal (1,λ), zero lower-left,
and top-right congruent to m modulo m·2^a. -/
theorem zstep_rep (D : MixedSetup m e a) (hm : 3≤m) (_ha : 1≤a) :
    rep (D.eff 1) 0 0=1 ∧ rep (D.eff 1) 1 0=0 ∧
    rep (D.eff 1) 1 1=(D.lam.val:ℤ) ∧
    rep (D.eff 1) 0 1 ≡ (m:ℤ) [ZMOD ((m*2^a:ℕ):ℤ)] := by
  have h0 : D.eff 1 (1,0)=(1,0) := by rw [D.eff_one_zero]; simp [zstep,pairZeroMixed,crtLift_zero,mulLift_zero]
  have h1 : D.eff 1 (0,1)=(mulLift m (2^a*e) (crtLift (2^a) e D.cop 1),D.lam) := by
    rw [D.eff_one_zero]
    simp [zstep,pairZeroMixed]
  have hp : 1<m*(2^a*e) := by
    have := Nat.mul_pos (by positivity : 0<2^a) (Nat.pos_of_ne_zero (NeZero.ne e))
    nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · change ((D.eff 1 (1,0)).1.val:ℤ)=1
    rw [h0]
    change ((1:ZMod (m*(2^a*e))).val:ℤ)=1
    have hh : (1:ZMod (m*(2^a*e))).val=1 := by simpa using ZMod.val_natCast_of_lt hp
    rw [hh]
    rfl
  · simp [rep,h0]
  · simp [rep,h1]
  · change ((D.eff 1 (0,1)).1.val:ℤ) ≡ (m:ℤ) [ZMOD ((m*2^a:ℕ):ℤ)]
    rw [h1]
    have hh := reduce_mulLift m (2^a*e) (2^a) (dvd_mul_right (2^a) e)
      (crtLift (2^a) e D.cop 1)
    change _ = mulLift m (2^a) (toQ (2^a) e (crtLift (2^a) e D.cop 1)) at hh
    rw [toQ_crtLift] at hh
    have hmul : mulLift m (2^a) 1=(m:ZMod (m*2^a)) := by simpa using mulLift_natCast m (2^a) 1
    rw [hmul] at hh
    let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,← map_natCast
      (ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_mul_right (2^a) e)) (ZMod (m*2^a))),
      ZMod.natCast_zmod_val,Int.cast_natCast]
    exact hh

theorem word_even_parity (D : MixedSetup m e a) (ha : 3≤a) (hme : 2∣m) (hc : Odd (tri m))
    (w : List ℕ) (hw : Odd2Scalar.valid m w) (s : D.Pair)
    (hx : D.x2 (by omega) s=0) (hy : D.y2 (by omega) s=1) :
    D.x2 (by omega) (D.word w s)=0 ∧ D.y2 (by omega) (D.word w s)=1 := by
  induction w generalizing s with
  | nil => exact ⟨hx,hy⟩
  | cons j w ih =>
    have hj := hw j (by simp)
    obtain ⟨hxa,hya⟩ := D.eff_parity ha hme hc j hj.1 s
    rw [hx,mul_zero] at hxa
    rw [hx,mul_zero,add_zero,hy] at hya
    exact ih (fun i hi=>hw i (List.mem_cons_of_mem j hi)) _ hxa hya

end MixedSetup

end EvenAry.Truncated
