module

public import problems.mary_partition_residues.lean.Odd2SeedAssembly
public import problems.mary_partition_residues.lean.TruncatedCommutatorActions

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicTableTransfer SmoothOdd
open Odd2LiftAssembly
variable {m e a : ℕ} [NeZero m] [NeZero e]

theorem coverage_two (D : MixedSetup m e a) (hm : 10≤m) (hm8 : m%8=2)
    (ha : 3≤a) (he : Odd e) (H : Supported m e) (r : ℕ) :
    ∃ s : D.Pair,D.Reach (by omega) s ∧ s.1=(r:ZMod (m*(2^a*e))) := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  have hm4 : m%4=2 := by omega
  have hm2 : 2∣m := by omega
  have hc := tri_odd_of_mod4_two m hm4
  have h4q : 4∣2^a := by rw [show 4=2^2 by decide]; exact pow_dvd_pow _ (by omega)
  have h8q : 8∣2^a := by rw [show 8=2^3 by decide]; exact pow_dvd_pow _ ha
  obtain ⟨u,hu1,hum,hu4,huc,hvc⟩ := unit_digit_mod8_two m hm hm8
  let T := D.eff 1
  let U := D.eff u
  let V := D.eff (m-u)
  have hTb : Function.Bijective T := D.eff_zero_bijective
  have hUb : Function.Bijective U := D.eff_unit_of_coprime (by omega) ha hm4 hc he H u (by omega) huc
  have hVb : Function.Bijective V := D.eff_unit_of_coprime (by omega) ha hm4 hc he H (m-u) (by omega) hvc
  let Ti := invHom T hTb
  let Ui := invHom U hUb
  let Vi := invHom V hVb
  let R := D.Reach0 (by omega)
  let P := D.oddX
  have hTr : ∀ s,R s→R (T s) := fun s hs=>D.reach0_eff (by omega) s hs 1 (by omega)
  have hUr : ∀ s,R s→R (U s) := fun s hs=>D.reach0_eff (by omega) s hs u (by omega)
  have hVr : ∀ s,R s→R (V s) := fun s hs=>D.reach0_eff (by omega) s hs (m-u) (by omega)
  have hTir : ∀ s,R s→R (Ti s) := invHom_reach R T hTb hTr
  have hUir : ∀ s,R s→R (Ui s) := invHom_reach R U hUb hUr
  have hVir : ∀ s,R s→R (Vi s) := invHom_reach R V hVb hVr
  have hTp : ∀ s,P (T s)=P s := by
    intro s
    change D.oddX (D.eff 1 s)=D.oddX s
    rw [D.eff_one_zero,D.zstep_odd_same (by omega)]
  have hTip : ∀ s,P (Ti s)=P s := invHom_preserve P T hTb hTp
  have hUp := D.eff_odd_scalar (by omega : 3≤m) u (by omega)
  have hVp := D.eff_odd_scalar (by omega : 3≤m) (m-u) (by omega)
  let Cf := commHom T U Ti Ui
  let Df := commHom T V Ti Vi
  have hCb : Function.Bijective Cf := hTb.comp (hUb.comp ((invHom_bijective T hTb).comp (invHom_bijective U hUb)))
  let Ci := invHom Cf hCb
  let Kf := Df.comp Ci
  let C2f := Cf.comp Cf
  have hCr : ∀ s,R s→R (Cf s) := commHom_reach R T U Ti Ui hTr hUr hTir hUir
  have hDr : ∀ s,R s→R (Df s) := commHom_reach R T V Ti Vi hTr hVr hTir hVir
  have hCp : ∀ s,P (Cf s)=P s := commHom_preserve P T U Ti Ui hTp hTip _ hUp (invHom_right U hUb)
  have hDp : ∀ s,P (Df s)=P s := commHom_preserve P T V Ti Vi hTp hTip _ hVp (invHom_right V hVb)
  have hCir : ∀ s,R s→R (Ci s) := invHom_reach R Cf hCb hCr
  have hCip : ∀ s,P (Ci s)=P s := invHom_preserve P Cf hCb hCp
  have hKr : ∀ s,R s→R (Kf s) := fun s hs=>hDr _ (hCir _ hs)
  have hKp : ∀ s,P (Kf s)=P s := fun s=>(hDp _).trans (hCip s)
  have hC2r : ∀ s,R s→R (C2f s) := fun s hs=>hCr _ (hCr _ hs)
  have hC2p : ∀ s,P (C2f s)=P s := fun s=>(hCp _).trans (hCp s)
  let TM := rep T
  let CM := comm TM (rep U) (rep Ti) (rep Ui)
  let DM := comm TM (rep V) (rep Ti) (rep Vi)
  let KM := DM*rep Ci
  let C2M := CM*CM
  have hTa (v : Vec) : pairOf (m*(2^a*e)) (2^a) (TM *ᵥ v)=T (pairOf _ _ v) := rep_action T v
  have hCa (v : Vec) : pairOf (m*(2^a*e)) (2^a) (CM *ᵥ v)=Cf (pairOf _ _ v) := by
    dsimp [CM,TwoAdicTableTransfer.comm,Cf,commHom,TM]
    rw [←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,rep_action,rep_action,rep_action,rep_action]
  have hDa (v : Vec) : pairOf (m*(2^a*e)) (2^a) (DM *ᵥ v)=Df (pairOf _ _ v) := by
    dsimp [DM,TwoAdicTableTransfer.comm,Df,commHom,TM]
    rw [←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,rep_action,rep_action,rep_action,rep_action]
  have hKa (v : Vec) : pairOf (m*(2^a*e)) (2^a) (KM *ᵥ v)=Kf (pairOf _ _ v) := by
    dsimp only [KM]
    rw [←mulVec_mulVec,hDa,rep_action]
    rfl
  have hC2a (v : Vec) : pairOf (m*(2^a*e)) (2^a) (C2M *ᵥ v)=C2f (pairOf _ _ v) := by
    dsimp only [C2M]
    rw [←mulVec_mulVec,hCa,hCa]
    rfl
  have hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (D.H ⟨1,D.hn⟩)=1 :=
    D.H1 (by omega)
  have hprops := effectivePair_commutator_properties m (2^a) e D.n D.N u
    D.cop h8q D.H D.hn D.H0 hH1 hm8 hc hu4 hum D.hN8 Ti Ui Vi Ci
    (invHom_right T hTb) (invHom_right U hUb) (invHom_right V hVb) (invHom_right Cf hCb)
  change CM 0 0%4=3 ∧ CM 0 1%8=4 ∧ CM 1 0%4=0 ∧ CM 1 1%4=3 ∧
    C2M 0 0%8=1 ∧ C2M 0 1%16=8 ∧ C2M 1 0%8=0 ∧ C2M 1 1%8=1 ∧
    KM 0 0%8=5 ∧ KM 0 1%8=0 ∧ KM 1 0%4=0 ∧ KM 1 1%4=1 at hprops
  obtain ⟨hC00,hC01,hC10,hC11,hS00,hS01,hS10,hS11,hK00,hK01,hK10,hK11⟩ := hprops
  obtain ⟨hT00,hT01,hT10,hT11⟩ := D.eff_rep_low4 ha hm2 hc 1 (by decide)
  change TM 0 0%8=1 at hT00
  change TM 0 1%8=(m:ℤ)%8 at hT01
  have hm8' : (m:ℤ)%8=2 := by exact_mod_cast hm8
  rw [hm8'] at hT01
  have ht10 : TM 1 0%4=0 := by simpa [TM,T,tri] using hT10
  have ht11 : TM 1 1%2=1 := (D.eff_rep_even_odd ha hm2 hc 1 (by decide)).2
  obtain hs : ∃ s : D.Pair,R s ∧ s.1=(r:ZMod (m*(2^a*e))) := by
    rcases Nat.even_or_odd r with hre|hro
    · obtain ⟨v,w,hvr,hwr,hvp,hwp,hv0,hv1,hneg0,hneg1⟩ :=
        D.seed_even_word (by omega) hm4 hm8 ha he H r hre Cf CM hCa hCr hCp hC00 hC10
      exact lift_even hm4 he ha R T Cf C2f TM CM C2M hTa hCa hC2a hTr hCr hC2r
        hTp hCp hC2p (by omega) (by omega) (by omega) ht11 hC00 hC01 (by omega) (by omega)
        hS00 hS01 hS10 hS11 v w hvr hwr hvp hwp hv0 hv1 hneg0 hneg1 hre
    · obtain ⟨v,hvr,hvp⟩ := D.seed_odd_word (by omega) he H r
      exact lift_odd hm4 he ha R Cf Kf CM KM hCa hKa hCr hKr hCp hKp hC00 (by omega)
        hK00 hK01 hK10 hK11 v hvr hvp hro
  obtain ⟨s,hs0,hsval⟩ := hs
  exact ⟨s,D.reach_of_reach0 (by omega) u (by omega) hUb s hs0,hsval⟩

end EvenAry.Truncated.MixedSetup
