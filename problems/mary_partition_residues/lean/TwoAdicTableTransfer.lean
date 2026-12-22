module

public import problems.mary_partition_residues.lean.TwoAdicStateMatrix
public import problems.mary_partition_residues.lean.TwoAdicCommutatorTable

@[expose] public section
namespace TwoAdicTableTransfer
open Matrix TwoAdicOrbit
abbrev Low := TwoAdicCommutator.Mat

def reduceMat (A : Mat) : Low :=
  ⟨(A 0 0%16).toNat,(A 0 1%16).toNat,(A 1 0%8).toNat,(A 1 1%8).toNat⟩

theorem cast_red00 (A : Mat) : ((reduceMat A).a:ℤ)=A 0 0%16 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem cast_red01 (A : Mat) : ((reduceMat A).b:ℤ)=A 0 1%16 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem cast_red10 (A : Mat) : ((reduceMat A).c:ℤ)=A 1 0%8 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem cast_red11 (A : Mat) : ((reduceMat A).d:ℤ)=A 1 1%8 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem reduce_one : reduceMat (1:Mat)=TwoAdicCommutator.one := by
  simp [reduceMat,TwoAdicCommutator.one]

theorem mul_entry (A B : Mat) (i j : Fin 2) :
    (A*B) i j=A i 0*B 0 j+A i 1*B 1 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem mul_mod_small (a b : ℤ) (ha : a%2=0) :
    (a*b)%16=((a%16)*(b%8))%16 := by
  have h : b ≡ b%8 [ZMOD 8] := (Int.mod_modEq b 8).symm
  have h' := h.mul_left' (c:=a)
  have hd : (16:ℤ) ∣ a*8 := by
    refine ⟨a/2,?_⟩
    omega
  have h'' := h'.of_dvd hd
  calc
    (a*b)%16=(a*(b%8))%16 := h''
    _=((a%16)*(b%8))%16 := by
      exact ((Int.mod_modEq a 16).symm.mul_right (b%8))

theorem mul_top (a b c d : ℤ) (hb : b%2=0) :
    (a*c + b*d)%16 = (((a%16)*(c%16))+((b%16)*(d%8)))%16 := by
  calc
    (a*c+b*d)%16=((a*c)%16+(b*d)%16)%16 := Int.add_emod _ _ _
    _=(((a%16)*(c%16))%16+((b%16)*(d%8))%16)%16 := by
      rw [mul_mod_small b d hb,Int.mul_emod a c]
    _=_ := (Int.add_emod _ _ _).symm

theorem mul_bottom (a b c d : ℤ) :
    (a*c+b*d)%8 = (((a%8)*(c%16))+((b%8)*(d%8)))%8 := by
  have h : c ≡ c%16 [ZMOD 8] :=
    ((Int.mod_modEq c 16).symm).of_dvd (by decide)
  have h' := ((Int.mod_modEq a 8).symm.mul h).add
    ((Int.mod_modEq b 8).symm.mul (Int.mod_modEq d 8).symm)
  exact h'

theorem low_ext {A B : Low} (h0 : A.a=B.a) (h1 : A.b=B.b) (h2 : A.c=B.c) (h3 : A.d=B.d) : A=B := by
  cases A; cases B; simp_all

theorem reduce_mul (A B : Mat) (hA : A 0 1%2=0) :
    reduceMat (A*B) = TwoAdicCommutator.mul (reduceMat A) (reduceMat B) := by
  have h0 := mul_top (A 0 0) (A 0 1) (B 0 0) (B 1 0) hA
  have h1 := mul_top (A 0 0) (A 0 1) (B 0 1) (B 1 1) hA
  have h2 := mul_bottom (A 1 0) (A 1 1) (B 0 0) (B 1 0)
  have h3 := mul_bottom (A 1 0) (A 1 1) (B 0 1) (B 1 1)
  apply low_ext
  · apply Int.ofNat_inj.mp
    rw [cast_red00,mul_entry]
    simp only [TwoAdicCommutator.mul, Int.natCast_emod,Nat.cast_add,Nat.cast_mul,cast_red00,cast_red01,cast_red10]
    exact h0
  · apply Int.ofNat_inj.mp
    rw [cast_red01,mul_entry]
    simp only [TwoAdicCommutator.mul, Int.natCast_emod,Nat.cast_add,Nat.cast_mul,cast_red00,cast_red01,cast_red11]
    exact h1
  · apply Int.ofNat_inj.mp
    rw [cast_red10,mul_entry]
    simp only [TwoAdicCommutator.mul, Int.natCast_emod,Nat.cast_add,Nat.cast_mul,cast_red00,cast_red10,cast_red11]
    exact h2
  · apply Int.ofNat_inj.mp
    rw [cast_red11,mul_entry]
    simp only [TwoAdicCommutator.mul, Int.natCast_emod,Nat.cast_add,Nat.cast_mul,cast_red01,cast_red10,cast_red11]
    exact h3

theorem even_top_mul (A B : Mat) (ha : A 0 1%2=0) (hb : B 0 1%2=0) :
    (A*B) 0 1%2=0 := by
  rw [mul_entry,mod_linear,ha,hb]; norm_num


def fromLow (A : Low) : Mat :=
  fun i j => if i=0 then (if j=0 then A.a else A.b) else (if j=0 then A.c else A.d)

theorem reduce_fromLow (A : Low)
    (h0 : A.a<16) (h1 : A.b<16) (h2 : A.c<8) (h3 : A.d<8) :
    reduceMat (fromLow A)=A := by
  apply low_ext <;> simp [reduceMat,fromLow] <;> omega

theorem fromLow_even (A : Low) (h : A.b%2=0) :
    fromLow A 0 1%2=0 := by
  simp [fromLow]
  exact_mod_cast (Nat.dvd_of_mod_eq_zero h)

theorem low_left_one (A : Mat) :
    TwoAdicCommutator.mul TwoAdicCommutator.one (reduceMat A)=reduceMat A := by
  apply low_ext <;> simp [TwoAdicCommutator.mul,TwoAdicCommutator.one,reduceMat] <;> omega

theorem low_right_one (A : Mat) :
    TwoAdicCommutator.mul (reduceMat A) TwoAdicCommutator.one=reduceMat A := by
  apply low_ext <;> simp [TwoAdicCommutator.mul,TwoAdicCommutator.one,reduceMat] <;> omega

theorem reduce_inverse (A B : Mat) (hA : A 0 1%2=0)
    (hAB : reduceMat (A*B)=TwoAdicCommutator.one)
    (L : Low) (hL0 : L.a<16) (hL1 : L.b<16) (hL2 : L.c<8) (hL3 : L.d<8)
    (hLe : L.b%2=0)
    (hLA : TwoAdicCommutator.mul L (reduceMat A)=TwoAdicCommutator.one) :
    reduceMat B=L := by
  let R := fromLow L
  have hR : reduceMat R=L := reduce_fromLow L hL0 hL1 hL2 hL3
  have hRe : R 0 1%2=0 := fromLow_even L hLe
  have hRA : reduceMat (R*A)=TwoAdicCommutator.one := by
    rw [reduce_mul _ _ hRe,hR,hLA]
  calc
    reduceMat B = reduceMat ((R*A)*B) := by
      rw [reduce_mul _ _ (even_top_mul _ _ hRe hA),hRA,low_left_one]
    _ = reduceMat (R*(A*B)) := by rw [mul_assoc]
    _ = L := by rw [reduce_mul _ _ hRe,hAB,low_right_one,hR]

theorem basis_entry (A : Mat) (i j : Fin 2) :
    (A *ᵥ (fun k => if k=j then 1 else 0)) i = A i j := by
  rw [vec_apply]
  fin_cases j <;> simp

theorem reduce_eq_of_action {M q : ℕ} (hM : 16∣M) (hq : 8∣q) (A B : Mat)
    (h : ∀ v, TwoAdicStateMatrix.pairOf M q (A *ᵥ v) =
      TwoAdicStateMatrix.pairOf M q (B *ᵥ v)) :
    reduceMat A=reduceMat B := by
  have ht (j : Fin 2) : A 0 j%16=B 0 j%16 := by
    have hh := congrArg Prod.fst (h (fun k => if k=j then 1 else 0))
    change ((A *ᵥ _) 0 : ZMod M)=((B *ᵥ _) 0 : ZMod M) at hh
    rw [basis_entry,basis_entry] at hh
    exact ((ZMod.intCast_eq_intCast_iff _ _ M).mp hh).of_dvd (by exact_mod_cast hM)
  have hb (j : Fin 2) : A 1 j%8=B 1 j%8 := by
    have hh := congrArg Prod.snd (h (fun k => if k=j then 1 else 0))
    change ((A *ᵥ _) 1 : ZMod q)=((B *ᵥ _) 1 : ZMod q) at hh
    rw [basis_entry,basis_entry] at hh
    exact ((ZMod.intCast_eq_intCast_iff _ _ q).mp hh).of_dvd (by exact_mod_cast hq)
  apply low_ext
  · exact congrArg Int.toNat (ht 0)
  · exact congrArg Int.toNat (ht 1)
  · exact congrArg Int.toNat (hb 0)
  · exact congrArg Int.toNat (hb 1)

theorem reduce_comp_inverse {M q : ℕ} [NeZero M] [NeZero q]
    (hM : 16∣M) (hq : 8∣q)
    (f g : TwoAdicStateMatrix.Pair M q →+ TwoAdicStateMatrix.Pair M q)
    (h : ∀ x, f (g x)=x) :
    reduceMat (TwoAdicStateMatrix.rep f*TwoAdicStateMatrix.rep g)=TwoAdicCommutator.one := by
  rw [←reduce_one]
  apply reduce_eq_of_action hM hq
  intro v
  rw [←mulVec_mulVec,TwoAdicStateMatrix.rep_action,TwoAdicStateMatrix.rep_action,h,one_mulVec]


theorem inv_bounds (A : Low) :
    (TwoAdicCommutator.inv A).a<16 ∧ (TwoAdicCommutator.inv A).b<16 ∧
    (TwoAdicCommutator.inv A).c<8 ∧ (TwoAdicCommutator.inv A).d<8 := by
  unfold TwoAdicCommutator.inv
  dsimp
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

theorem inv_even (A : Low) (h : A.b%2=0) :
    (TwoAdicCommutator.inv A).b%2=0 := by
  unfold TwoAdicCommutator.inv
  dsimp
  have hd : 2∣16-A.b := by
    refine ⟨(16-A.b)/2,?_⟩
    omega
  have hdiv : 2∣((A.a*A.d+256-A.b*A.c)%16)^3%16*(16-A.b) :=
    dvd_mul_of_dvd_right hd _
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  omega

theorem reduce_inverse_table (A B : Mat) (hA : A 0 1%2=0)
    (hAB : reduceMat (A*B)=TwoAdicCommutator.one)
    (hLA : TwoAdicCommutator.mul (TwoAdicCommutator.inv (reduceMat A))
      (reduceMat A)=TwoAdicCommutator.one) :
    reduceMat B=TwoAdicCommutator.inv (reduceMat A) := by
  obtain ⟨h0,h1,h2,h3⟩ := inv_bounds (reduceMat A)
  have he : (reduceMat A).b%2=0 := by
    change (A 0 1%16).toNat%2=0
    omega
  exact reduce_inverse A B hA hAB _ h0 h1 h2 h3 (inv_even _ he) hLA


def comm (A B Ai Bi : Mat) : Mat := A*B*Ai*Bi

theorem comm_even (A B Ai Bi : Mat) (hA : A 0 1%2=0)
    (hB : B 0 1%2=0) (hAi : Ai 0 1%2=0) (hBi : Bi 0 1%2=0) :
    comm A B Ai Bi 0 1%2=0 :=
  even_top_mul _ _ (even_top_mul _ _ (even_top_mul _ _ hA hB) hAi) hBi

theorem reduce_comm (A B Ai Bi : Mat) (hA : A 0 1%2=0)
    (hB : B 0 1%2=0) (hAi : Ai 0 1%2=0)
    (ha : reduceMat Ai=TwoAdicCommutator.inv (reduceMat A))
    (hb : reduceMat Bi=TwoAdicCommutator.inv (reduceMat B)) :
    reduceMat (comm A B Ai Bi)=TwoAdicCommutator.comm (reduceMat A) (reduceMat B) := by
  unfold comm TwoAdicCommutator.comm
  rw [reduce_mul _ _ (even_top_mul _ _ (even_top_mul _ _ hA hB) hAi),
    reduce_mul _ _ (even_top_mul _ _ hA hB),reduce_mul _ _ hA,ha,hb]

/-- End-to-end transfer of the table to arbitrary representatives of the
actual stable state transformations and their inverses. -/
theorem commutator_properties (i : Fin 2) (j : Fin 4)
    (T U V Ti Ui Vi Ci : Mat)
    (ht : T 0 1%2=0) (hu : U 0 1%2=0) (hv : V 0 1%2=0)
    (hti : Ti 0 1%2=0) (hui : Ui 0 1%2=0) (hvi : Vi 0 1%2=0)
    (hT : reduceMat T=TwoAdicCommutator.digit (2+8*i.val) 1)
    (hU : reduceMat U=TwoAdicCommutator.digit (2+8*i.val) (3+4*j.val))
    (hV : reduceMat V=TwoAdicCommutator.digit (2+8*i.val) ((2+8*i.val+16-(3+4*j.val))%16))
    (hTinv : reduceMat (T*Ti)=TwoAdicCommutator.one)
    (hUinv : reduceMat (U*Ui)=TwoAdicCommutator.one)
    (hVinv : reduceMat (V*Vi)=TwoAdicCommutator.one)
    (hCinv : reduceMat (comm T U Ti Ui*Ci)=TwoAdicCommutator.one) :
    let C := comm T U Ti Ui
    let D := comm T V Ti Vi
    let K := D*Ci
    let C2 := C*C
    C 0 0%4=3 ∧ C 0 1%8=4 ∧ C 1 0%4=0 ∧ C 1 1%4=3 ∧
    C2 0 0%8=1 ∧ C2 0 1%16=8 ∧ C2 1 0%8=0 ∧ C2 1 1%8=1 ∧
    K 0 0%8=5 ∧ K 0 1%8=0 ∧ K 1 0%4=0 ∧ K 1 1%4=1 := by
  let C := comm T U Ti Ui
  let D := comm T V Ti Vi
  let K := D*Ci
  have hh := TwoAdicCommutator.table i j
  dsimp only at hh
  obtain ⟨_,hTi,_,hUi,_,hVi,_,hCi,hCa,hCb,hCc,hCd,hC2a,hC2b,hC2c,hC2d,hKa,hKb,hKc,hKd⟩ := hh
  have hTi' : reduceMat Ti=TwoAdicCommutator.inv (reduceMat T) :=
    reduce_inverse_table T Ti ht hTinv (by rw [hT]; exact hTi)
  have hUi' : reduceMat Ui=TwoAdicCommutator.inv (reduceMat U) :=
    reduce_inverse_table U Ui hu hUinv (by rw [hU]; exact hUi)
  have hVi' : reduceMat Vi=TwoAdicCommutator.inv (reduceMat V) :=
    reduce_inverse_table V Vi hv hVinv (by rw [hV]; exact hVi)
  have hC : reduceMat C=TwoAdicCommutator.Cmat (2+8*i.val) (3+4*j.val) := by
    change reduceMat (comm T U Ti Ui)=_
    rw [reduce_comm _ _ _ _ ht hu hti hTi' hUi',hT,hU]
    rfl
  have hD : reduceMat D=TwoAdicCommutator.Dmat (2+8*i.val) (3+4*j.val) := by
    change reduceMat (comm T V Ti Vi)=_
    rw [reduce_comm _ _ _ _ ht hv hti hTi' hVi',hT,hV]
    rfl
  have hCev : C 0 1%2=0 := comm_even _ _ _ _ ht hu hti hui
  have hDev : D 0 1%2=0 := comm_even _ _ _ _ ht hv hti hvi
  have hCi' : reduceMat Ci=TwoAdicCommutator.inv (reduceMat C) :=
    reduce_inverse_table C Ci hCev hCinv (by rw [hC]; exact hCi)
  have hK : reduceMat K=TwoAdicCommutator.Kmat (2+8*i.val) (3+4*j.val) := by
    change reduceMat (D*Ci)=_
    rw [reduce_mul _ _ hDev,hCi',hD,hC]
    rfl
  have eCa := congrArg TwoAdicCommutator.Mat.a hC
  have eCb := congrArg TwoAdicCommutator.Mat.b hC
  have eCc := congrArg TwoAdicCommutator.Mat.c hC
  have eCd := congrArg TwoAdicCommutator.Mat.d hC
  have eKa := congrArg TwoAdicCommutator.Mat.a hK
  have eKb := congrArg TwoAdicCommutator.Mat.b hK
  have eKc := congrArg TwoAdicCommutator.Mat.c hK
  have eKd := congrArg TwoAdicCommutator.Mat.d hK
  have eC2 : reduceMat (C*C)=TwoAdicCommutator.mul
      (TwoAdicCommutator.Cmat (2+8*i.val) (3+4*j.val))
      (TwoAdicCommutator.Cmat (2+8*i.val) (3+4*j.val)) := by
    rw [reduce_mul _ _ hCev,hC]
  have eC2a := congrArg TwoAdicCommutator.Mat.a eC2
  have eC2b := congrArg TwoAdicCommutator.Mat.b eC2
  have eC2c := congrArg TwoAdicCommutator.Mat.c eC2
  have eC2d := congrArg TwoAdicCommutator.Mat.d eC2
  change (C 0 0%4=3 ∧ C 0 1%8=4 ∧ C 1 0%4=0 ∧ C 1 1%4=3 ∧
    (C*C) 0 0%8=1 ∧ (C*C) 0 1%16=8 ∧ (C*C) 1 0%8=0 ∧ (C*C) 1 1%8=1 ∧
    K 0 0%8=5 ∧ K 0 1%8=0 ∧ K 1 0%4=0 ∧ K 1 1%4=1)
  simp only [reduceMat] at eCa eCb eCc eCd eKa eKb eKc eKd eC2a eC2b eC2c eC2d
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega⟩


theorem tri_period (n k : ℕ) :
    ((n+16*k)*(n+16*k+1)/2)%8=(n*(n+1)/2)%8 := by
  have he : (n+16*k)*(n+16*k+1)=n*(n+1)+16*(2*n*k+16*k*k+k) := by ring
  rw [he]
  omega

theorem choose2_period (j k : ℕ) (hj : 0<j) :
    ((j+16*k)*(j+16*k-1)/2)%8=(j*(j-1)/2)%8 := by
  obtain ⟨n,rfl⟩ : ∃ n, j=n+1 := ⟨j-1,by omega⟩
  have he : n+1+16*k-1=n+16*k := by omega
  rw [he,show n+1+16*k=n+16*k+1 by omega,mul_comm (n+16*k+1),mul_comm (n+1)]
  have he' : n+1-1=n := by omega
  rw [he']
  exact tri_period n k

theorem digit_period (m j : ℕ) (hj : 0<j%16) :
    TwoAdicCommutator.digit m j=TwoAdicCommutator.digit (m%16) (j%16) := by
  let r := m%16
  let s := j%16
  let u := m/16
  let v := j/16
  have hm : m=r+16*u := by
    dsimp [r,u]; omega
  have hj' : j=s+16*v := by dsimp [s,v]; omega
  have hc : (m*(m+1)/2)%8=(r*(r+1)/2)%8 := by
    conv_lhs => rw [hm]
    exact tri_period r u
  have hb : (j*(j-1)/2)%8=(s*(s-1)/2)%8 := by
    conv_lhs => rw [hj']
    exact choose2_period s v hj
  have hsub : j-1=s-1+16*v := by omega
  have hprod : (m*(j-1))%8=(r*(s-1))%8 := by
    rw [hm,hsub]
    have he : (r+16*u)*(s-1+16*v) =
        r*(s-1)+16*(r*v+u*(s-1)+16*u*v) := by ring
    rw [he]
    omega
  apply low_ext
  · simp [TwoAdicCommutator.digit]
  · simp [TwoAdicCommutator.digit]
  · exact hb
  · change (m*(m+1)/2+4+m*(j-1))%8=(r*(r+1)/2+4+r*(s-1))%8
    omega

end TwoAdicTableTransfer
