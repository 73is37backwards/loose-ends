module

public import problems.mary_partition_residues.lean.TruncatedSixCoverage
public import problems.mary_partition_residues.lean.TruncatedZeroMatrix
public import problems.mary_partition_residues.lean.TruncatedCommutatorActions

@[expose] public section

noncomputable section
namespace EvenAry.Truncated.MixedSetup
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicZeroOrbit Odd2Scalar SmoothOdd

variable {m e a : ℕ} [NeZero m] [NeZero e]

theorem tri_prev_odd {u : ℕ} (h : u%4=3) : Odd (tri (u-1)) := by
  let k := u/4
  have hu : u=4*k+3 := by omega
  have he : tri (u-1)=(2*k+1)*u := by
    rw [tri_eq_half,show u-1=2*(2*k+1) by omega,show 2*(2*k+1)+1=u by omega,
      show 2*(2*k+1)*u=((2*k+1)*u)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  rw [he]
  exact (show Odd (2*k+1) from ⟨k,rfl⟩).mul (Nat.odd_iff.mpr (by omega))

theorem odd_target_large (D : MixedSetup m e a) (hm : 3≤m) (hm8 : m%8=6) (hm6 : 6<m)
    (he : Odd e) (ha : 3≤a) (H : Supported m e) (r : ℕ) (hro : Odd r) :
    ∃ t : D.Pair,D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) := by
  have hm4 : m%4=2 := by omega
  obtain ⟨zM,zL,hzM,hzL,hzact⟩:=D.zero_full_matrix hm ha hm8
  let v := m/2
  have hv : m=2*v := by omega
  obtain ⟨u,hu,hum,hu4,huc⟩ := EvenAryArithmetic.odd_unit v (by omega) (by omega)
  rw [←hv] at hum huc
  have huo : Odd u := Nat.odd_iff.mpr (by omega)
  have hc : Supported m (m*e) := fun p hp hpd=> (hp.dvd_mul.mp hpd).elim id (H p hp)
  have huc' : u.Coprime (m*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes huc hpu (hc p hp hpd))
  let F := Mary.effective m (by omega) D.N
  have hFu : (F u).Coprime (m*e) :=
    coprime_of_modeq hc (Mary.effective_mod_base m (by omega) D.N u ⟨hu,hum⟩) huc'
  have hpos : 0<m*e := Nat.mul_pos (by omega) he.pos
  obtain ⟨z,hz⟩:=OddAryArithmetic.affine_witness (m*e) (F u) 0 r hpos hFu
  rw [add_zero] at hz
  have hzodd : Odd z := by
    have hh := hz.of_dvd (show 2∣m*e from dvd_mul_of_dvd_left (show 2∣m from ⟨m/2,by omega⟩) _)
    change F u*z%2=r%2 at hh
    rw [Nat.odd_iff.mp hro] at hh
    exact (Nat.odd_mul.mp (Nat.odd_iff.mpr hh)).2
  obtain ⟨w,hw,hwval⟩:=effective_word (N:=D.N) hm he H (by have := D.hN;omega) z
  let s := D.word w (1,0)
  have hs0 : D.Reach0 (by omega) s := D.word_reach0 (by omega) w hw _ (D.reach0_init (by omega))
  have hbij : Function.Bijective (D.eff u) := D.eff_unit_of_coprime hm ha hm4 (tri_odd_of_mod4_two m hm4) he H u ⟨hu,hum⟩ huc
  have hs : D.Reach (by omega) s := D.reach_of_reach0 (by omega) u ⟨by omega,hum⟩ hbij s hs0
  have hsc : D.oddX s=(z:ZMod (m*e)) := by
    dsimp [s]
    rw [D.word_odd_projection hm w hw,D.oddX_init,mul_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hwval
  have htarget : D.oddX (D.eff u s)=(r:ZMod (m*e)) := by
    rw [D.eff_odd_scalar hm u ⟨hu,hum⟩,hsc,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
  have hx : D.x2 (by omega) s=1 := by
    rw [D.x2_oddX hm4 (by omega) s,hsc,map_natCast,hzodd.natCast_zmod_two]
  by_cases hy : s.2.val%2=1
  · have hwords : Odd2Scalar.valid m [u] := by
      intro j hj
      have hj' := List.mem_singleton.mp hj
      subst j
      exact ⟨hu,hum⟩
    have hoddword : ∀j∈([u]:List ℕ),Odd j := by intro j hj; have hj' := List.mem_singleton.mp hj; subst j; exact huo
    have hf : D.word [u] s=D.eff u s := rfl
    exact D.word_orbit hm hm4 he ha zM zL hzM hzL hzact [u] hwords hoddword s hs r
      (hf ▸ htarget) (Or.inl hy)
  · have hy0 : D.y2 (by omega) s=0 := by
      apply ZMod.val_injective
      rw [D.y2_val]
      change s.2.val%2=0
      omega
    obtain ⟨_,hyy⟩:=D.eff_parity ha (by exact ⟨m/2,by omega⟩)
      (tri_odd_of_mod4_two m hm4) u hu s
    rw [hy0,hx,(tri_prev_odd hu4).natCast_zmod_two] at hyy
    have hyo := congrArg ZMod.val hyy
    rw [D.y2_val] at hyo
    change (D.eff u s).2.val%2=1 at hyo
    exact D.direct_orbit hm hm4 he ha zM zL hzM hzL hzact (D.eff u s)
      (D.reach_eff (by omega) s hs u ⟨hu,hum⟩) r htarget hyo

theorem reach_all_mod8_six (D : MixedSetup m e a) (hm : 3≤m) (hm8 : m%8=6)
    (hm6 : 6<m) (he : Odd e) (ha : 3≤a) (H : Supported m e) (r : ℕ) :
    ∃ t : D.Pair,D.Reach (by omega) t ∧ t.1=(r:ZMod (m*(2^a*e))) := by
  by_cases hr : 2∣r
  · obtain ⟨zM,zL,hzM,hzL,hzact⟩:=D.zero_full_matrix hm ha hm8
    exact D.even_target hm (by omega) he ha zM zL hzM hzL hzact H r hr
  · exact D.odd_target_large hm hm8 hm6 he ha H r (Nat.not_even_iff_odd.mp (fun h=>hr (even_iff_two_dvd.mp h)))

theorem reach_six_exact (D : MixedSetup 6 e a) (he : Odd e) (ha : 3≤a)
    (H : Supported 6 e) (r : ℕ) (hr7 : r%12≠7) (hr11 : r%12≠11) :
    ∃ t : D.Pair,D.Reach (by decide : 2≤6) t ∧ t.1=(r:ZMod (6*(2^a*e))) := by
  obtain ⟨zM,zL,hzM,hzL,hzact⟩:=D.zero_full_matrix (by decide) ha (by decide)
  by_cases hr : 2∣r
  · exact D.even_target (by decide) (by decide) he ha zM zL hzM hzL hzact H r hr
  have hro : Odd r := Nat.not_even_iff_odd.mp (fun h=>hr (even_iff_two_dvd.mp h))
  by_cases hr3 : 3∣r
  · exact D.three_target he ha zM zL hzM hzL hzact H r hr3 hro
  have hc : r.Coprime (6*e) := by
    apply Nat.coprime_of_dvd
    intro p hp hpr hpd
    have hp6 : p∣6 := (hp.dvd_mul.mp hpd).elim id (H p hp)
    rw [show 6=2*3 by decide] at hp6
    rcases hp.dvd_mul.mp hp6 with h|h
    · exact hr ((Nat.dvd_prime_two_le (by decide : Nat.Prime 2) hp.two_le).mp h ▸ hpr)
    · exact hr3 ((Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hp.two_le).mp h ▸ hpr)
  have hr4 : r%4=1 := by
    have h2 := Nat.odd_iff.mp hro
    have h3 : r%3≠0 := fun h=>hr3 (Nat.dvd_of_mod_eq_zero h)
    omega
  exact D.five_target he ha zM zL hzM hzL hzact H r hc hr4

end EvenAry.Truncated.MixedSetup
