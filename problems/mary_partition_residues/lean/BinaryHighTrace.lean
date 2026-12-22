module

public import problems.mary_partition_residues.lean.BinaryLowTrace
public import problems.mary_partition_residues.lean.BinaryActualAssembly

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup

variable {a : ℕ}

theorem bin_degree_ge (D : MixedSetup 2 1 a) (ha : 4≤a) : 4≤D.n := by
  have hn := D.nil2
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff] at hn
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp hn
  omega

theorem bin_mod_dvd (ha : 4≤a) : 16∣2^a*1 := by
  rw [mul_one,show 16=2^4 by decide]
  exact pow_dvd_pow _ ha

/-- Reduce the binary state modulo (32,16) and retain four polynomial coefficients. -/
def binLow (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) : BinLow :=
  lowBin (D.bin_degree_ge ha) (reduceState 2 (2^a*1) 16 D.n (bin_mod_dvd ha) s)

theorem binLow_step (D : MixedSetup 2 1 a) (ha : 4≤a) (r : ℕ) (s : D.binS) :
    D.binLow ha (step 2 (2^a*1) D.n r (by have := D.hn;omega) s)=
      step 2 16 4 r (by decide) (D.binLow ha s) := by
  let : NeZero (2^a*1:ℕ) := ⟨by positivity⟩
  unfold binLow
  rw [reduceState_step,lowBin_step]

theorem binLow_iterate (D : MixedSetup 2 1 a) (ha : 4≤a) (r k : ℕ) (s : D.binS) :
    D.binLow ha ((step 2 (2^a*1) D.n r (by have := D.hn;omega))^[k] s)=
      (step 2 16 4 r (by decide))^[k] (D.binLow ha s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',D.binLow_step ha,ih,Function.iterate_succ_apply']

theorem binLow_proj (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    D.binLow ha (D.binProj s)=ZstateZero^[D.N] (D.binLow ha s) := by
  unfold binProj
  rw [iterHom_apply]
  change D.binLow ha ((step 2 (2^a*1) D.n 0 (by have := D.hn;omega))^[D.N] s)=_
  rw [D.binLow_iterate]
  have h : step 2 16 4 0 (by decide)=ZstateZero := funext step_zero_fast
  rw [h]

theorem binLow_raw (D : MixedSetup 2 1 a) (ha : 4≤a) (w : List ℕ) (s : D.binS) :
    D.binLow ha (D.binRaw w s)=w.foldl (fun u r=>step 2 16 4 r (by decide) u) (D.binLow ha s) := by
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    change D.binLow ha (D.binRaw w (step 2 (2^a*1) D.n r (by have := D.hn;omega) s))=_
    rw [ih,D.binLow_step]
    rfl

theorem binLow_init (D : MixedSetup 2 1 a) (ha : 4≤a) : D.binLow ha (1,0)=(1,0) := by
  apply Prod.ext
  · exact map_one _
  · funext i
    exact map_zero _

theorem binLow_raw1 (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    D.binLow ha (D.binRaw [1] s)=ZstateOne (D.binLow ha s) := by
  rw [D.binLow_raw]
  change step 2 16 4 1 (by decide) (D.binLow ha s)=_
  exact step_one_fast _

theorem binLow_raw0 (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    D.binLow ha (D.binRaw [0] s)=ZstateZero (D.binLow ha s) := by
  rw [D.binLow_raw]
  change step 2 16 4 0 (by decide) (D.binLow ha s)=_
  exact step_zero_fast _

theorem binLow_raw1011 (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    D.binLow ha (D.binRaw [1,0,1,1] s)=fast1011 (D.binLow ha s) := by
  rw [D.binLow_raw]
  change step 2 16 4 1 (by decide) (step 2 16 4 1 (by decide)
    (step 2 16 4 0 (by decide) (step 2 16 4 1 (by decide) (D.binLow ha s))))=_
  rw [step_one_fast,step_one_fast,step_zero_fast,step_one_fast]
  rfl

theorem binLow_raw110 (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    D.binLow ha (D.binRaw [1,1,0] s)=fast110 (D.binLow ha s) := by
  rw [D.binLow_raw]
  change step 2 16 4 0 (by decide) (step 2 16 4 1 (by decide)
    (step 2 16 4 1 (by decide) (D.binLow ha s)))=_
  rw [step_zero_fast,step_one_fast,step_one_fast]
  rfl

theorem binLow_seed (D : MixedSetup 2 1 a) (ha : 4≤a) :
    D.binLow ha D.binSeed=traceV := by
  unfold binSeed binE
  rw [AddMonoidHom.comp_apply,D.binLow_proj,D.binLow_raw1,D.binLow_init]
  rw [show ZstateOne ((1,0):BinLow)=traceSeed by decide]
  exact trace_seed_N D.N D.hN8 (by have := D.hN; have := D.hN8; omega)

theorem binLow_Wseed (D : MixedSetup 2 1 a) (ha : 4≤a) :
    D.binLow ha (D.binW D.binSeed)=traceW := by
  unfold binW
  rw [AddMonoidHom.comp_apply,D.binLow_proj,D.binLow_raw1011,D.binLow_seed]
  exact trace_w_N D.N D.hN8 (by have := D.hN; have := D.hN8; omega)

theorem binLow_fst_val (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    (D.binLow ha s).1.val=s.1.val%32 := by
  let : NeZero (2*(2^a*1):ℕ) := ⟨by positivity⟩
  change (ZMod.castHom (Nat.mul_dvd_mul_left 2 (bin_mod_dvd ha)) (ZMod 32) s.1).val=_
  rw [←ZMod.natCast_zmod_val s.1,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem binLow_snd_val (D : MixedSetup 2 1 a) (ha : 4≤a) (s : D.binS) :
    ((D.binLow ha s).2 0).val=(s.2 ⟨0,by have := D.hn;omega⟩).val%16 := by
  let : NeZero (2^a*1:ℕ) := ⟨by positivity⟩
  change (ZMod.castHom (bin_mod_dvd ha) (ZMod 16) (s.2 ⟨0,by have := D.hn;omega⟩)).val=_
  rw [←ZMod.natCast_zmod_val (s.2 ⟨0,by have := D.hn;omega⟩),map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem binSeed_alpha (D : MixedSetup 2 1 a) (ha : 4≤a) :
    (D.binSeed.1.val+(D.binSeed.2 ⟨0,by have := D.hn;omega⟩).val)%8=7 := by
  have hx := D.binLow_fst_val ha D.binSeed
  have hy := D.binLow_snd_val ha D.binSeed
  rw [D.binLow_seed ha] at hx hy
  change 10=D.binSeed.1.val%32 at hx
  change 13=(D.binSeed.2 ⟨0,by have := D.hn;omega⟩).val%16 at hy
  omega

theorem binSeed_beta (D : MixedSetup 2 1 a) (ha : 4≤a) :
    ((D.binW D.binSeed).1.val+((D.binW D.binSeed).2 ⟨0,by have := D.hn;omega⟩).val)%16=9 := by
  have hx := D.binLow_fst_val ha (D.binW D.binSeed)
  have hy := D.binLow_snd_val ha (D.binW D.binSeed)
  rw [D.binLow_Wseed ha] at hx hy
  change 30=(D.binW D.binSeed).1.val%32 at hx
  change 11=((D.binW D.binSeed).2 ⟨0,by have := D.hn;omega⟩).val%16 at hy
  omega

theorem binTerminal_low (D : MixedSetup 2 1 a) (ha : 4≤a) (j : Fin 4) :
    (D.binTerminal j D.binSeed).val%32 = (![10,14,4,12] : Fin 4→ℕ) j := by
  have hx := D.binLow_fst_val ha (D.binRaw (terminalWord j) D.binSeed)
  change (D.binLow ha (D.binRaw (terminalWord j) D.binSeed)).1.val =
    (D.binTerminal j D.binSeed).val%32 at hx
  fin_cases j
  · change (D.binLow ha D.binSeed).1.val = _ at hx
    rw [D.binLow_seed] at hx
    exact hx.symm
  · change (D.binLow ha (D.binRaw [1] D.binSeed)).1.val = _ at hx
    rw [D.binLow_raw1,D.binLow_seed] at hx
    exact hx.symm
  · change (D.binLow ha (D.binRaw [0] D.binSeed)).1.val = _ at hx
    rw [D.binLow_raw0,D.binLow_seed] at hx
    exact hx.symm
  · change (D.binLow ha (D.binRaw [1,1,0] D.binSeed)).1.val = _ at hx
    rw [D.binLow_raw110,D.binLow_seed] at hx
    exact hx.symm

theorem bin_terminal_values (D : MixedSetup 2 1 a) (ha : 4≤a) :
    (D.binTerminal 0 D.binSeed).val%16=10 ∧
    (D.binTerminal 1 D.binSeed).val%16=14 ∧
    (D.binTerminal 2 D.binSeed).val%32=4 ∧
    (D.binTerminal 3 D.binSeed).val%32=12 := by
  have h0 := D.binTerminal_low ha 0
  have h1 := D.binTerminal_low ha 1
  have h2 := D.binTerminal_low ha 2
  have h3 := D.binTerminal_low ha 3
  change (D.binTerminal 0 D.binSeed).val%32=10 at h0
  change (D.binTerminal 1 D.binSeed).val%32=14 at h1
  change (D.binTerminal 2 D.binSeed).val%32=4 at h2
  change (D.binTerminal 3 D.binSeed).val%32=12 at h3
  exact ⟨by omega,by omega,h2,h3⟩

end EvenAry.Truncated.MixedSetup
