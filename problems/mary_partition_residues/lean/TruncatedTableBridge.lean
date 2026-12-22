module

public import problems.mary_partition_residues.lean.TruncatedPairReduction
public import problems.mary_partition_residues.lean.TwoAdicTableTransfer
public import problems.mary_partition_residues.lean.MaryPrefixSquare

@[expose] public section

noncomputable section
namespace EvenAry.Truncated
open Matrix TwoAdicOrbit TwoAdicStateMatrix TwoAdicTableTransfer

theorem effectivePair_rep_low8 (m q e n N r : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h8q : 8∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (H ⟨1,hn⟩)=1)
    (hm : m%8=2) (hc : Odd (tri m)) (hr : Even r) (hN : 8∣N) :
    reduceMat (rep (effectivePairHom m q e n N r hcop H (by omega))) =
      TwoAdicCommutator.digit m (r+1) := by
  let f := effectivePairHom m q e n N r hcop H (by omega)
  let d : 16∣m*8 := ⟨m/2,by omega⟩
  have h0 := effectivePair_low8 m q e n N r hcop h8q H hn hH0 hH1 hm hc hr hN (1,0)
  have h1 := effectivePair_low8 m q e n N r hcop h8q H hn hH0 hH1 hm hc hr hN (0,1)
  have hmul1 : mulLift m 8 1 = (m:ZMod (m*8)) := by
    simpa using mulLift_natCast m 8 1
  have hz0 : pairReduce m q e 8 h8q (1,0)=(1,0) := by
    unfold pairReduce
    simp only [map_one,map_zero]
  have hz1 : pairReduce m q e 8 h8q (0,1)=(0,1) := by
    unfold pairReduce
    simp only [map_one,map_zero]
  rw [hz0] at h0
  rw [hz1] at h1
  simp only [mul_one,mul_zero,add_zero,zero_add,mulLift_zero,hmul1,map_one,map_zero] at h0 h1
  unfold pairReduce at h0 h1
  rw [Prod.mk.injEq] at h0 h1
  let castTop := ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_trans h8q (dvd_mul_right q e))) (ZMod (m*8))
  change _ ∧ _ at h0 h1
  obtain ⟨h00,h10⟩ := h0
  obtain ⟨h01,h11⟩ := h1
  have ha0 : ((f (1,0)).1.val : ZMod (m*8))=((r+1:ℕ):ZMod (m*8)) := by
    rw [← map_natCast castTop,ZMod.natCast_zmod_val]
    exact h00
  have ha1 : ((f (0,1)).1.val : ZMod (m*8))=(m:ZMod (m*8)) := by
    rw [← map_natCast castTop,ZMod.natCast_zmod_val]
    exact h01
  have hb0 : ((f (1,0)).2.val : ZMod 8)=(tri r:ZMod 8) := by
    rw [← map_natCast (ZMod.castHom h8q (ZMod 8)),ZMod.natCast_zmod_val]
    exact h10
  have hb1 : ((f (0,1)).2.val : ZMod 8)=((tri m+4+m*r:ℕ):ZMod 8) := by
    rw [← map_natCast (ZMod.castHom h8q (ZMod 8)),ZMod.natCast_zmod_val]
    push_cast
    exact h11
  have ha0' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha0).of_dvd d
  have ha1' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha1).of_dvd d
  have hb0' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hb0
  have hb1' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hb1
  change _%16=_%16 at ha0' ha1'
  change _%8=_%8 at hb0' hb1'
  apply low_ext
  · change ((rep f 0 0)%16).toNat=(r+1)%16
    change (((f (1,0)).1.val:ℤ)%16).toNat=_
    exact ha0'
  · change ((rep f 0 1)%16).toNat=m%16
    change (((f (0,1)).1.val:ℤ)%16).toNat=_
    exact ha1'
  · change ((rep f 1 0)%8).toNat=((r+1)*((r+1)-1)/2)%8
    rw [show (r+1)-1=r by omega,mul_comm (r+1),←tri_eq_half]
    change (((f (1,0)).2.val:ℤ)%8).toNat=_
    exact hb0'
  · change ((rep f 1 1)%8).toNat=(m*(m+1)/2+4+m*((r+1)-1))%8
    rw [show (r+1)-1=r by omega,←tri_eq_half]
    change (((f (0,1)).2.val:ℤ)%8).toNat=_
    exact hb1'


theorem effectivePair_rep_digit (m q e n N j : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h8q : 8∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (H ⟨1,hn⟩)=1)
    (hm : m%8=2) (hc : Odd (tri m)) (hj : Odd j) (hN : 8∣N) :
    reduceMat (rep (effectivePairHom m q e n N (j-1) hcop H (by omega))) =
      TwoAdicCommutator.digit m j := by
  obtain ⟨k,hk⟩ := hj
  have he : Even (j-1) := ⟨k,by omega⟩
  have h := effectivePair_rep_low8 m q e n N (j-1) hcop h8q H hn hH0 hH1 hm hc he hN
  rwa [show j-1+1=j by omega] at h

theorem digit_table_indices (m u : ℕ) (hm : m%8=2) (hu : u%4=3) (hu' : u<m) :
    ∃ i : Fin 2, ∃ j : Fin 4,
      TwoAdicCommutator.digit m 1 = TwoAdicCommutator.digit (2+8*i.val) 1 ∧
      TwoAdicCommutator.digit m u = TwoAdicCommutator.digit (2+8*i.val) (3+4*j.val) ∧
      TwoAdicCommutator.digit m (m-u) =
        TwoAdicCommutator.digit (2+8*i.val) ((2+8*i.val+16-(3+4*j.val))%16) := by
  let i : Fin 2 := ⟨(m%16)/8,by omega⟩
  let j : Fin 4 := ⟨(u%16)/4,by omega⟩
  have hm' : m%16=2+8*i.val := by dsimp [i]; omega
  have hu'' : u%16=3+4*j.val := by dsimp [j]; omega
  have hv : (m-u)%16=((m%16+16-u%16)%16) := by omega
  have hvpos : 0<(m-u)%16 := by omega
  refine ⟨i,j,?_,?_,?_⟩
  · rw [digit_period m 1 (by decide),hm']
  · rw [digit_period m u (by omega),hm',hu'']
  · rw [digit_period m (m-u) hvpos,hv,hm',hu'']

/-- The actual effective digit maps and their additive inverse maps
supply all commutator congruences used in the abstract orbit theorem. -/
theorem effectivePair_commutator_properties
    (m q e n N u : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h8q : 8∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hH1 : ZMod.castHom (dvd_trans (by decide : 2∣8) h8q) (ZMod 2) (H ⟨1,hn⟩)=1)
    (hm : m%8=2) (hc : Odd (tri m)) (hu : u%4=3) (hu' : u<m) (hN : 8∣N)
    (Ti Ui Vi Ci : MixedPair m q e →+ MixedPair m q e)
    (hTi : ∀ s, effectivePairHom m q e n N 0 hcop H (by omega) (Ti s)=s)
    (hUi : ∀ s, effectivePairHom m q e n N (u-1) hcop H (by omega) (Ui s)=s)
    (hVi : ∀ s, effectivePairHom m q e n N (m-u-1) hcop H (by omega) (Vi s)=s)
    (hCi : ∀ s, effectivePairHom m q e n N 0 hcop H (by omega)
      (effectivePairHom m q e n N (u-1) hcop H (by omega) (Ti (Ui (Ci s))))=s) :
    let T := rep (effectivePairHom m q e n N 0 hcop H (by omega))
    let U := rep (effectivePairHom m q e n N (u-1) hcop H (by omega))
    let V := rep (effectivePairHom m q e n N (m-u-1) hcop H (by omega))
    let C := TwoAdicTableTransfer.comm T U (rep Ti) (rep Ui)
    let D := TwoAdicTableTransfer.comm T V (rep Ti) (rep Vi)
    let K := D*rep Ci
    let C2 := C*C
    C 0 0%4=3 ∧ C 0 1%8=4 ∧ C 1 0%4=0 ∧ C 1 1%4=3 ∧
    C2 0 0%8=1 ∧ C2 0 1%16=8 ∧ C2 1 0%8=0 ∧ C2 1 1%8=1 ∧
    K 0 0%8=5 ∧ K 0 1%8=0 ∧ K 1 0%4=0 ∧ K 1 1%4=1 := by
  let T := effectivePairHom m q e n N 0 hcop H (by omega)
  let U := effectivePairHom m q e n N (u-1) hcop H (by omega)
  let V := effectivePairHom m q e n N (m-u-1) hcop H (by omega)
  have he : Odd u := ⟨u/2,by omega⟩
  have hev : Odd (m-u) := ⟨(m-u)/2,by omega⟩
  have hT := effectivePair_rep_digit m q e n N 1 hcop h8q H hn hH0 hH1 hm hc (by decide) hN
  have hU := effectivePair_rep_digit m q e n N u hcop h8q H hn hH0 hH1 hm hc he hN
  have hV := effectivePair_rep_digit m q e n N (m-u) hcop h8q H hn hH0 hH1 hm hc hev hN
  obtain ⟨i,j,di,dj,dk⟩ := digit_table_indices m u hm hu hu'
  rw [di] at hT
  rw [dj] at hU
  rw [dk] at hV
  have hM : 16∣m*(q*e) := by
    obtain ⟨v,hv⟩ := h8q
    refine ⟨(m/2)*v*e,?_⟩
    have hm' : m=2*(m/2) := by omega
    conv_lhs => rw [hm',hv]
    ring
  have hM2 : 2*q∣m*(q*e) := by
    refine ⟨(m/2)*e,?_⟩
    have hm' : m=2*(m/2) := by omega
    conv_lhs => rw [hm']
    ring
  have hCinv : reduceMat (TwoAdicTableTransfer.comm (rep T) (rep U) (rep Ti) (rep Ui)*rep Ci)=TwoAdicCommutator.one := by
    rw [←reduce_one]
    apply reduce_eq_of_action hM h8q
    intro w
    unfold TwoAdicTableTransfer.comm
    rw [←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,←mulVec_mulVec,
      rep_action,rep_action,rep_action,rep_action,rep_action,one_mulVec]
    exact hCi _
  exact commutator_properties i j (rep T) (rep U) (rep V) (rep Ti) (rep Ui) (rep Vi) (rep Ci)
    (rep_topright_even _ _ hM2 T) (rep_topright_even _ _ hM2 U) (rep_topright_even _ _ hM2 V)
    (rep_topright_even _ _ hM2 Ti) (rep_topright_even _ _ hM2 Ui) (rep_topright_even _ _ hM2 Vi)
    hT hU hV (reduce_comp_inverse hM h8q T Ti hTi)
    (reduce_comp_inverse hM h8q U Ui hUi) (reduce_comp_inverse hM h8q V Vi hVi) hCinv

theorem effectivePair_rep_low4 (m q e n N r : ℕ) [NeZero m] [NeZero q] [NeZero e]
    (hcop : q.Coprime e) (h4q : 4∣q) (H : Fin n→ZMod q) (hn : 1<n)
    (hH0 : H ⟨0,by omega⟩=1)
    (hm : 2∣m) (hc : Odd (tri m)) (hN : 8∣N) :
    let F := rep (effectivePairHom m q e n N r hcop H (by omega))
    F 0 0%8=((r+1:ℕ):ℤ)%8 ∧ F 0 1%8=(m:ℤ)%8 ∧
    F 1 0%4=(tri r:ℤ)%4 ∧ F 1 1%4=((tri m+m*r:ℕ):ℤ)%4 := by
  let f := effectivePairHom m q e n N r hcop H (by omega)
  let d : 8∣m*4 := by obtain ⟨k,hk⟩ := hm; exact ⟨k,by rw [hk];ring⟩
  have h0 := effectivePair_low4 m q e n N r hcop h4q H hn hH0 hm hc hN (1,0)
  have h1 := effectivePair_low4 m q e n N r hcop h4q H hn hH0 hm hc hN (0,1)
  have hmul1 : mulLift m 4 1 = (m:ZMod (m*4)) := by
    simpa using mulLift_natCast m 4 1
  have hz0 : pairReduce m q e 4 h4q (1,0)=(1,0) := by
    unfold pairReduce
    simp only [map_one,map_zero]
  have hz1 : pairReduce m q e 4 h4q (0,1)=(0,1) := by
    unfold pairReduce
    simp only [map_one,map_zero]
  rw [hz0] at h0
  rw [hz1] at h1
  simp only [mul_one,mul_zero,add_zero,zero_add,mulLift_zero,hmul1,map_one,map_zero] at h0 h1
  unfold pairReduce at h0 h1
  rw [Prod.mk.injEq] at h0 h1
  let castTop := ZMod.castHom (Nat.mul_dvd_mul_left m (dvd_trans h4q (dvd_mul_right q e))) (ZMod (m*4))
  change _ ∧ _ at h0 h1
  obtain ⟨h00,h10⟩ := h0
  obtain ⟨h01,h11⟩ := h1
  have ha0 : ((f (1,0)).1.val : ZMod (m*4))=((r+1:ℕ):ZMod (m*4)) := by
    rw [← map_natCast castTop,ZMod.natCast_zmod_val]
    exact h00
  have ha1 : ((f (0,1)).1.val : ZMod (m*4))=(m:ZMod (m*4)) := by
    rw [← map_natCast castTop,ZMod.natCast_zmod_val]
    exact h01
  have hb0 : ((f (1,0)).2.val : ZMod 4)=(tri r:ZMod 4) := by
    rw [← map_natCast (ZMod.castHom h4q (ZMod 4)),ZMod.natCast_zmod_val]
    exact h10
  have hb1 : ((f (0,1)).2.val : ZMod 4)=((tri m+m*r:ℕ):ZMod 4) := by
    rw [← map_natCast (ZMod.castHom h4q (ZMod 4)),ZMod.natCast_zmod_val]
    push_cast
    exact h11
  have ha0' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha0).of_dvd d
  have ha1' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha1).of_dvd d
  have hb0' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hb0
  have hb1' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hb1
  change _%8=_%8 at ha0' ha1'
  change _%4=_%4 at hb0' hb1'
  change (((f (1,0)).1.val:ℤ)%8=((r+1:ℕ):ℤ)%8 ∧
    ((f (0,1)).1.val:ℤ)%8=(m:ℤ)%8 ∧
    ((f (1,0)).2.val:ℤ)%4=(tri r:ℤ)%4 ∧
    ((f (0,1)).2.val:ℤ)%4=((tri m+m*r:ℕ):ℤ)%4)
  exact ⟨by exact_mod_cast ha0',by exact_mod_cast ha1',
    by exact_mod_cast hb0',by exact_mod_cast hb1'⟩

end EvenAry.Truncated
