module

public import problems.mary_partition_residues.lean.TruncatedSixOrbit
public import problems.mary_partition_residues.lean.TruncatedWordActions

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix
open Odd2Scalar SmoothOdd

variable {m e a : ℕ} [NeZero m] [NeZero e]

omit [NeZero m] [NeZero e] in
theorem x2_init (D : MixedSetup m e a) (ha : 1≤a) : D.x2 ha (1,0)=1 := by unfold x2;exact map_one _
omit [NeZero m] [NeZero e] in
theorem y2_init (D : MixedSetup m e a) (ha : 1≤a) : D.y2 ha (1,0)=0 := by unfold y2;exact map_zero _

theorem x2_val (D : MixedSetup m e a) (ha : 1≤a) (s : D.Pair) :
    (D.x2 ha s).val=s.1.val%2 := by
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  unfold x2
  rw [← ZMod.natCast_zmod_val s.1,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

omit [NeZero m] [NeZero e] in
theorem y2_val (D : MixedSetup m e a) (ha : 1≤a) (s : D.Pair) :
    (D.y2 ha s).val=s.2.val%2 := by
  let : NeZero (2^a : ℕ) := ⟨by positivity⟩
  unfold y2 red2
  rw [← ZMod.natCast_zmod_val s.2,map_natCast,ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem x2_oddX (D : MixedSetup m e a) (hm4 : m%4=2) (ha : 1≤a) (s : D.Pair) :
    D.x2 ha s=ZMod.castHom (show 2∣m*e from dvd_mul_of_dvd_left (show 2∣m from ⟨m/2,by omega⟩) _) (ZMod 2) (D.oddX s) := by
  let : NeZero (m*(2^a*e)) := ⟨Nat.mul_ne_zero (NeZero.ne m) (Nat.mul_ne_zero (by positivity) (NeZero.ne e))⟩
  obtain ⟨v,hv⟩ := ZMod.natCast_zmod_surjective s.1
  unfold x2 oddX
  rw [← hv,map_natCast,map_natCast,map_natCast]

theorem word_even_odd (D : MixedSetup m e a) (ha : 3≤a) (hm4 : m%4=2)
    (w : List ℕ) (hw : Odd2Scalar.valid m w) (s : D.Pair)
    (hx : D.x2 (by omega) s=0) (hy : D.y2 (by omega) s=1) :
    D.x2 (by omega) (D.word w s)=0 ∧ D.y2 (by omega) (D.word w s)=1 := by
  induction w generalizing s with
  | nil => exact ⟨hx,hy⟩
  | cons j w ih =>
    obtain ⟨hX,hY⟩ := D.eff_parity ha (show 2∣m from ⟨m/2,by omega⟩)
      (tri_odd_of_mod4_two m hm4) j (hw j (by simp)).1 s
    rw [hx,mul_zero] at hX
    rw [hx,hy,mul_zero,add_zero] at hY
    exact ih (fun i hi=>hw i (List.mem_cons_of_mem _ hi)) _ hX hY

theorem word_odd_x2 (D : MixedSetup m e a) (ha : 3≤a) (hm4 : m%4=2)
    (w : List ℕ) (hw : Odd2Scalar.valid m w) (hwo : ∀ j∈w,Odd j) (s : D.Pair) :
    D.x2 (by omega) (D.word w s)=D.x2 (by omega) s := by
  induction w generalizing s with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨hX,_⟩ := D.eff_parity ha (show 2∣m from ⟨m/2,by omega⟩)
      (tri_odd_of_mod4_two m hm4) j (hw j (by simp)).1 s
    rw [(hwo j (by simp)).natCast_zmod_two,one_mul] at hX
    change D.x2 (by omega) (D.word w (D.eff j s))=_
    rw [ih (fun i hi=>hw i (List.mem_cons_of_mem _ hi))
      (fun i hi=>hwo i (List.mem_cons_of_mem _ hi)),hX]

theorem word_odd_rep (D : MixedSetup m e a) (ha : 3≤a) (hm4 : m%4=2)
    (w : List ℕ) (hw : Odd2Scalar.valid m w) (hwo : ∀ j∈w,Odd j) :
    rep (D.word w) 0 0%2=1 ∧ rep (D.word w) 0 1%2=0 := by
  have h0 := D.word_odd_x2 ha hm4 w hw hwo (1,0)
  rw [D.x2_init] at h0
  have h1 := D.word_odd_x2 ha hm4 w hw hwo (0,1)
  have he : D.x2 (by omega) (0,1)=0 := by unfold x2; exact map_zero _
  rw [he] at h1
  have h0' := congrArg ZMod.val h0
  have h1' := congrArg ZMod.val h1
  rw [D.x2_val] at h0' h1'
  norm_num at h0' h1'
  constructor
  · simpa [rep] using (show (((D.word w (1,0)).1.val:ℕ):ℤ)%2=1 by exact_mod_cast h0')
  · simpa [rep] using (show (((D.word w (0,1)).1.val:ℕ):ℤ)%2=0 by exact_mod_cast h1')

theorem seed_two_parity (D : MixedSetup m e a) (_hm : 3≤m) (ha : 3≤a) (hm4 : m%4=2) :
    D.x2 (by omega) (D.eff 2 (1,0))=0 ∧ D.y2 (by omega) (D.eff 2 (1,0))=1 := by
  obtain ⟨hX,hY⟩ := D.eff_parity ha (show 2∣m from ⟨m/2,by omega⟩)
    (tri_odd_of_mod4_two m hm4) 2 (by decide) (1,0)
  rw [D.x2_init] at hX hY
  rw [D.y2_init] at hY
  have h1 : (tri (2-1):ZMod 2)=1 := by decide
  rw [h1] at hY
  exact ⟨by simpa using hX.trans (by decide : (2:ZMod 2)*1=0),by simpa using hY⟩

theorem seed_three_parity (D : MixedSetup 6 e a) (ha : 3≤a) :
    D.y2 (by omega) (D.eff 3 (1,0))=1 := by
  obtain ⟨_,hY⟩ := D.eff_parity ha (by decide : 2∣6)
    (tri_odd_of_mod4_two 6 (by decide)) 3 (by decide) (1,0)
  rw [D.x2_init,D.y2_init] at hY
  have h1 : (tri (3-1):ZMod 2)=1 := by decide
  rw [h1] at hY
  simpa using hY

end EvenAry.Truncated.MixedSetup
