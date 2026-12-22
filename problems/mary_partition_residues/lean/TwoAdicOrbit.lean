module

public import problems.mary_partition_residues.lean.TwoAdicPower
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section
namespace TwoAdicOrbit
open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Vec := Fin 2 → ℤ

theorem factor_matrix (W : Mat) (s : ℕ)
    (h : ∀ i j, (W i j - (1:Mat) i j) % (2^s:ℤ)=0) :
    ∃ A : Mat, W = 1 + (2^s:ℕ) • A := by
  refine ⟨fun i j => (W i j - (1:Mat) i j) / (2^s:ℤ), ?_⟩
  ext i j
  have hh := Int.emod_add_mul_ediv (W i j - (1:Mat) i j) (2^s:ℤ)
  rw [h] at hh
  change W i j = (1:Mat) i j + (2^s:ℤ)*((W i j-(1:Mat) i j)/(2^s:ℤ))
  omega

theorem power_vec_expand (A B : Mat) (v : Vec) (d : ℕ) :
    ((1+d•(A+2•B)) *ᵥ v) =
      v + d • (A *ᵥ v + 2 • (B *ᵥ v)) := by
  rw [add_mulVec,one_mulVec,smul_mulVec,add_mulVec,smul_mulVec]

theorem pow_parity (A : Mat) (s : ℕ) (hs : 2 ≤ s) (v : Vec) (n : ℕ) :
    ∃ w : Vec, (1+(2^s:ℕ)•A)^n *ᵥ v = v + 2 • w := by
  obtain ⟨B,hB⟩ := TwoAdicPower.any_power_factor (R:=Mat) (2^s) (by
    obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
    exact ⟨2^k*2,by rw [pow_add]; ring⟩) A n
  refine ⟨(2^(s-1):ℕ) • ((n•A+2•B) *ᵥ v),?_⟩
  rw [hB,add_mulVec,one_mulVec,smul_mulVec,smul_smul]
  congr 2
  obtain ⟨k,rfl⟩ : ∃ k, s=k+1 := ⟨s-1,by omega⟩
  simp [pow_succ,Nat.mul_comm]

theorem orbit_lift (A : Mat) (s : ℕ) (hs : 2 ≤ s)
    (v : Vec) (hv : (A *ᵥ v) 0 % 2 = 1)
    (x : ℤ) (hx : (v 0) ≡ x [ZMOD (2^s:ℤ)]) :
    ∀ a : ℕ, ∃ n : ℕ, ((1+(2^s:ℕ)•A)^n *ᵥ v) 0 ≡ x [ZMOD (2^(s+a):ℤ)] := by
  intro a
  induction a with
  | zero => exact ⟨0,by simpa using hx⟩
  | succ a ih =>
    obtain ⟨n,hn⟩ := ih
    let W : Mat := 1+(2^s:ℕ)•A
    let w : Vec := W^n *ᵥ v
    have hpar : (A *ᵥ w) 0 % 2 = 1 := by
      obtain ⟨u,hu⟩ := pow_parity A s hs v n
      change w = v + 2 • u at hu
      rw [hu,mulVec_add,mulVec_smul]
      change ((A *ᵥ v) 0 + 2 * (A *ᵥ u) 0) % 2 = 1
      omega
    obtain ⟨B,hB⟩ := TwoAdicPower.power_two_factor (R:=Mat) (2^s)
      (by
        obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
        simp [pow_add]) A a
    have hstep : (W^(2^a) *ᵥ w) 0 = w 0 + (2^(s+a):ℤ)*
        ((A *ᵥ w) 0 + 2*(B *ᵥ w) 0) := by
      rw [show W^(2^a) = 1 + (2^s*2^a:ℕ)•(A+2•B) from hB,power_vec_expand]
      simp [Pi.add_apply,nsmul_eq_mul,pow_add]; ring
    change w 0 ≡ x [ZMOD (2^(s+a):ℤ)] at hn
    by_cases h : w 0 ≡ x [ZMOD (2^(s+(a+1)):ℤ)]
    · exact ⟨n,h⟩
    · refine ⟨2^a+n,?_⟩
      change (W^(2^a+n) *ᵥ v) 0 ≡ x [ZMOD _]
      rw [show W^(2^a+n)=W^(2^a)*W^n from pow_add _ _ _,←mulVec_mulVec]
      change (W^(2^a)*ᵥ w) 0 ≡ x [ZMOD _]
      rw [hstep]
      rw [Int.modEq_iff_dvd] at hn h ⊢
      obtain ⟨q,hq⟩ := hn
      have hpow : (2^(s+(a+1)):ℤ) = 2*(2^(s+a):ℤ) := by rw [← Nat.add_assoc,pow_succ]; ring
      rw [hpow] at h ⊢
      have hqodd : q%2=1 := by
        by_contra hnq
        have hqeven : q%2=0 := by omega
        apply h
        refine ⟨q/2,?_⟩
        have he : q=2*(q/2) := by omega
        calc
          x-w 0 = (2^(s+a):ℤ)*q := hq
          _ = 2*(2^(s+a):ℤ)*(q/2) := by
            conv_lhs => rw [he]
            ring
      let g := (A *ᵥ w) 0 + 2*(B *ᵥ w) 0
      have hg : (q-g)%2=0 := by dsimp [g]; omega
      refine ⟨(q-g)/2,?_⟩
      have hgg : q-g=2*((q-g)/2) := by omega
      change x - (w 0+(2^(s+a):ℤ)*g) = 2*(2^(s+a):ℤ)*((q-g)/2)
      calc
        x-(w 0+(2^(s+a):ℤ)*g) = (x-w 0)-(2^(s+a):ℤ)*g := by ring
        _ = (2^(s+a):ℤ)*(q-g) := by rw [hq]; ring
        _ = 2*(2^(s+a):ℤ)*((q-g)/2) := by
          conv_lhs => rw [hgg]
          ring


theorem orbit_lift_linear (A : Mat) (s : ℕ) (hs : 2 ≤ s)
    (L : Vec →+ ℤ) (v : Vec) (hv : L (A *ᵥ v) % 2 = 1)
    (x : ℤ) (hx : (L v) ≡ x [ZMOD (2^s:ℤ)]) :
    ∀ a : ℕ, ∃ n : ℕ, L ((1+(2^s:ℕ)•A)^n *ᵥ v) ≡ x [ZMOD (2^(s+a):ℤ)] := by
  intro a
  induction a with
  | zero => exact ⟨0,by simpa using hx⟩
  | succ a ih =>
    obtain ⟨n,hn⟩ := ih
    let W : Mat := 1+(2^s:ℕ)•A
    let w : Vec := W^n *ᵥ v
    have hpar : L (A *ᵥ w) % 2 = 1 := by
      obtain ⟨u,hu⟩ := pow_parity A s hs v n
      change w = v + 2 • u at hu
      rw [hu,mulVec_add,mulVec_smul,map_add,map_nsmul]
      change (L (A *ᵥ v) + 2 * L (A *ᵥ u)) % 2 = 1
      omega
    obtain ⟨B,hB⟩ := TwoAdicPower.power_two_factor (R:=Mat) (2^s)
      (by
        obtain ⟨k,rfl⟩ : ∃ k, s=k+2 := ⟨s-2,by omega⟩
        simp [pow_add]) A a
    have hstep : L (W^(2^a) *ᵥ w) = L w + (2^(s+a):ℤ)*
        (L (A *ᵥ w) + 2*L (B *ᵥ w)) := by
      rw [show W^(2^a) = 1 + (2^s*2^a:ℕ)•(A+2•B) from hB,power_vec_expand]
      rw [map_add,map_nsmul,map_add,map_nsmul]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      push_cast
      ring
    change L w ≡ x [ZMOD (2^(s+a):ℤ)] at hn
    by_cases h : L w ≡ x [ZMOD (2^(s+(a+1)):ℤ)]
    · exact ⟨n,h⟩
    · refine ⟨2^a+n,?_⟩
      change L (W^(2^a+n) *ᵥ v) ≡ x [ZMOD _]
      rw [show W^(2^a+n)=W^(2^a)*W^n from pow_add _ _ _,←mulVec_mulVec]
      change L (W^(2^a)*ᵥ w) ≡ x [ZMOD _]
      rw [hstep]
      rw [Int.modEq_iff_dvd] at hn h ⊢
      obtain ⟨q,hq⟩ := hn
      have hpow : (2^(s+(a+1)):ℤ) = 2*(2^(s+a):ℤ) := by rw [← Nat.add_assoc,pow_succ]; ring
      rw [hpow] at h ⊢
      have hqodd : q%2=1 := by
        by_contra hnq
        have hqeven : q%2=0 := by omega
        apply h
        refine ⟨q/2,?_⟩
        have he : q=2*(q/2) := by omega
        calc
          x-L w = (2^(s+a):ℤ)*q := hq
          _ = 2*(2^(s+a):ℤ)*(q/2) := by
            conv_lhs => rw [he]
            ring
      let g := L (A *ᵥ w) + 2*L (B *ᵥ w)
      have hg : (q-g)%2=0 := by dsimp [g]; omega
      refine ⟨(q-g)/2,?_⟩
      have hgg : q-g=2*((q-g)/2) := by omega
      change x - (L w+(2^(s+a):ℤ)*g) = 2*(2^(s+a):ℤ)*((q-g)/2)
      calc
        x-(L w+(2^(s+a):ℤ)*g) = (x-L w)-(2^(s+a):ℤ)*g := by ring
        _ = (2^(s+a):ℤ)*(q-g) := by rw [hq]; ring
        _ = 2*(2^(s+a):ℤ)*((q-g)/2) := by
          conv_lhs => rw [hgg]
          ring


theorem vec_apply (A : Mat) (v : Vec) (i : Fin 2) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [mulVec_apply, dotProduct, Fin.sum_univ_two]

theorem mod_linear (a b x y q : ℤ) :
    (a*x+b*y)%q = ((a%q)*(x%q)+(b%q)*(y%q))%q := by
  calc
    (a*x+b*y)%q = ((a*x)%q+(b*y)%q)%q := Int.add_emod _ _ _
    _ = (((a%q)*(x%q))%q+((b%q)*(y%q))%q)%q :=
      congrArg₂ (fun u v : ℤ => (u+v)%q) (Int.mul_emod _ _ _) (Int.mul_emod _ _ _)
    _ = _ := (Int.add_emod _ _ _).symm

theorem K_lift (K : Mat)
    (h00 : K 0 0 % 8 = 5) (h01 : K 0 1 % 8 = 0)
    (h10 : K 1 0 % 4 = 0) (h11 : K 1 1 % 4 = 1)
    (v : Vec) (hv : v 0 % 2 = 1) (x : ℤ) (hx : v 0 ≡ x [ZMOD 4]) :
    ∀ a : ℕ, ∃ n, (K^n *ᵥ v) 0 ≡ x [ZMOD (2^(2+a):ℤ)] := by
  have hf : ∀ i j, (K i j - (1:Mat) i j) % (2^2:ℤ)=0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  obtain ⟨A,hA⟩ := factor_matrix K 2 hf
  have hA00 : A 0 0 % 2 = 1 := by
    have hh := congrArg (fun M : Mat => M 0 0) hA
    change K 0 0 = (1:Mat) 0 0+4*A 0 0 at hh
    norm_num at hh
    omega
  have hA01 : A 0 1 % 2 = 0 := by
    have hh := congrArg (fun M : Mat => M 0 1) hA
    change K 0 1 = (1:Mat) 0 1+4*A 0 1 at hh
    norm_num at hh
    omega
  have hAv : (A *ᵥ v) 0 % 2 = 1 := by
    rw [vec_apply,mod_linear,hA00,hA01,hv]; norm_num
  rw [hA]
  exact orbit_lift A 2 (by decide) v hAv x hx

theorem C2_lift (C2 : Mat)
    (h00 : C2 0 0 % 8 = 1) (h01 : C2 0 1 % 16 = 8)
    (h10 : C2 1 0 % 8 = 0) (h11 : C2 1 1 % 8 = 1)
    (v : Vec) (hv0 : v 0 % 2 = 0) (hv1 : v 1 % 2 = 1)
    (x : ℤ) (hx : v 0 ≡ x [ZMOD 8]) :
    ∀ a : ℕ, ∃ n, (C2^n *ᵥ v) 0 ≡ x [ZMOD (2^(3+a):ℤ)] := by
  have hf : ∀ i j, (C2 i j - (1:Mat) i j) % (2^3:ℤ)=0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  obtain ⟨A,hA⟩ := factor_matrix C2 3 hf
  have hA01 : A 0 1 % 2 = 1 := by
    have hh := congrArg (fun M : Mat => M 0 1) hA
    change C2 0 1 = (1:Mat) 0 1+8*A 0 1 at hh
    norm_num at hh
    omega
  have hAv : (A *ᵥ v) 0 % 2 = 1 := by
    rw [vec_apply,mod_linear,hA01,hv0,hv1]; norm_num
  rw [hA]
  exact orbit_lift A 3 (by decide) v hAv x hx


theorem C_odd_flip (C : Mat) (h00 : C 0 0 % 4=3) (h01 : C 0 1 % 4=0)
    (v : Vec) (hv : v 0 % 2=1) :
    (C *ᵥ v) 0 % 4 = (v 0+2)%4 := by
  rw [vec_apply,mod_linear,h00,h01]
  have h : v 0%4=1 ∨ v 0%4=3 := by omega
  rcases h with h|h <;> rw [h] <;> norm_num <;> omega

theorem C_even_toggle (C : Mat) (h00 : C 0 0 % 4=3) (h01 : C 0 1 % 8=4)
    (v : Vec) (hv0 : v 0 % 4=0) (hv1 : v 1 % 2=1) :
    (C *ᵥ v) 0 % 8 = (v 0+4)%8 := by
  rw [vec_apply,mod_linear,h01]
  have ha : C 0 0%8=3 ∨ C 0 0%8=7 := by omega
  have hb : v 0%8=0 ∨ v 0%8=4 := by omega
  have hc : v 1%8=1 ∨ v 1%8=3 ∨ v 1%8=5 ∨ v 1%8=7 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    rcases hc with hc|hc|hc|hc <;> rw [ha,hb,hc] <;> norm_num <;> omega

theorem bottom_odd (C : Mat) (h10 : C 1 0%2=0) (h11 : C 1 1%2=1)
    (v : Vec) (hv1 : v 1%2=1) : (C *ᵥ v) 1%2=1 := by
  rw [vec_apply,mod_linear,h10,h11,hv1]
  norm_num

theorem T_even_flip (T : Mat) (h00 : T 0 0%4=1) (h01 : T 0 1%4=2)
    (v : Vec) (hv1 : v 1%2=1) :
    (T *ᵥ v) 0%4=(v 0+2)%4 := by
  rw [vec_apply,mod_linear,h00,h01]
  have : v 1%4=1 ∨ v 1%4=3 := by omega
  rcases this with h|h <;> rw [h] <;> omega

theorem low_neg_top (D : Mat) (h01 : D 0 1%2=0)
    {v w : Vec} (h0 : w 0%8=(-v 0)%8) (h1 : w 1%4=(-v 1)%4) :
    (D *ᵥ w) 0%8=(-(D *ᵥ v) 0)%8 := by
  rw [vec_apply,vec_apply]
  have h0' : 8 ∣ w 0+v 0 := by
    refine ⟨(w 0+v 0)/8,?_⟩
    omega
  have h1' : 4 ∣ w 1+v 1 := by
    refine ⟨(w 1+v 1)/4,?_⟩
    omega
  obtain ⟨z,hz⟩ := h0'
  obtain ⟨t,ht⟩ := h1'
  have hd : D 0 1=2*(D 0 1/2) := by omega
  have hs : (D 0 0*w 0+D 0 1*w 1)+(D 0 0*v 0+D 0 1*v 1) =
      8*(D 0 0*z+(D 0 1/2)*t) := by
    calc
      _ = D 0 0*(w 0+v 0)+D 0 1*(w 1+v 1) := by ring
      _ = _ := by
        rw [hz,ht]
        conv_lhs => rw [hd]
        ring
  omega


theorem low_neg_bottom (D : Mat)
    {v w : Vec} (h0 : w 0%8=(-v 0)%8) (h1 : w 1%4=(-v 1)%4) :
    (D *ᵥ w) 1%4=(-(D *ᵥ v) 1)%4 := by
  rw [vec_apply,vec_apply]
  have h0' : 4 ∣ w 0+v 0 := by
    refine ⟨(w 0+v 0)/4,?_⟩
    omega
  have h1' : 4 ∣ w 1+v 1 := by
    refine ⟨(w 1+v 1)/4,?_⟩
    omega
  obtain ⟨z,hz⟩ := h0'
  obtain ⟨t,ht⟩ := h1'
  have hs : (D 1 0*w 0+D 1 1*w 1)+(D 1 0*v 0+D 1 1*v 1) =
      4*(D 1 0*z+D 1 1*t) := by
    calc
      _ = D 1 0*(w 0+v 0)+D 1 1*(w 1+v 1) := by ring
      _ = _ := by rw [hz,ht]; ring
  omega

/-- Starting with a pair of opposite seeds in the low heterogeneous residues,
the four even classes modulo eight are attained using at most one T and one C. -/
theorem even_seed (T C : Mat)
    (ht00 : T 0 0%4=1) (ht01 : T 0 1%4=2) (ht10 : T 1 0%2=0) (ht11 : T 1 1%2=1)
    (hc00 : C 0 0%4=3) (hc01 : C 0 1%8=4) (hc10 : C 1 0%2=0) (hc11 : C 1 1%2=1)
    (v w : Vec) (hv0 : v 0%2=0) (hv1 : v 1%2=1)
    (hneg0 : w 0%8=(-v 0)%8) (hneg1 : w 1%4=(-v 1)%4)
    (x : ℤ) (hx : x%2=0) :
    ∃ z : Vec, (z=v ∨ z=w ∨ z=T *ᵥ v ∨ z=T *ᵥ w ∨
      z=C *ᵥ v ∨ z=C *ᵥ (T *ᵥ v)) ∧ z 0%8=x%8 ∧ z 1%2=1 := by
  have hT1 := bottom_odd T ht10 ht11 v hv1
  have hTv := T_even_flip T ht00 ht01 v hv1
  have hw1 : w 1%2=1 := by omega
  have hTw1 := bottom_odd T ht10 ht11 w hw1
  have hTneg := low_neg_top T (by omega : T 0 1%2=0) hneg0 hneg1
  have hx4 : x%4=0 ∨ x%4=2 := by omega
  have hv4 : v 0%4=0 ∨ v 0%4=2 := by omega
  rcases hv4 with hv4|hv4
  · have hC := C_even_toggle C hc00 hc01 v hv4 hv1
    have hC1 := bottom_odd C hc10 hc11 v hv1
    rcases hx4 with hx4|hx4
    · by_cases h : v 0%8=x%8
      · exact ⟨v,Or.inl rfl,h,hv1⟩
      · exact ⟨C *ᵥ v,by tauto,by omega,hC1⟩
    · by_cases h : (T *ᵥ v) 0%8=x%8
      · exact ⟨T *ᵥ v,by tauto,h,hT1⟩
      · exact ⟨T *ᵥ w,by tauto,by omega,hTw1⟩
  · have hT4 : (T *ᵥ v) 0%4=0 := by omega
    have hC := C_even_toggle C hc00 hc01 (T *ᵥ v) hT4 hT1
    have hC1 := bottom_odd C hc10 hc11 (T *ᵥ v) hT1
    rcases hx4 with hx4|hx4
    · by_cases h : (T *ᵥ v) 0%8=x%8
      · exact ⟨T *ᵥ v,by tauto,h,hT1⟩
      · exact ⟨C *ᵥ (T *ᵥ v),by tauto,by omega,hC1⟩
    · by_cases h : v 0%8=x%8
      · exact ⟨v,by tauto,h,hv1⟩
      · exact ⟨w,by tauto,by omega,hw1⟩


theorem odd_lift (C K : Mat)
    (hc00 : C 0 0%4=3) (hc01 : C 0 1%4=0)
    (hk00 : K 0 0%8=5) (hk01 : K 0 1%8=0)
    (hk10 : K 1 0%4=0) (hk11 : K 1 1%4=1)
    (v : Vec) (hv : v 0%2=1) (x : ℤ) (hx : x%2=1) (a : ℕ) :
    ∃ z : Vec, (z=v ∨ z=C *ᵥ v) ∧ ∃ n, (K^n *ᵥ z) 0 ≡ x [ZMOD (2^(2+a):ℤ)] := by
  by_cases h : v 0%4=x%4
  · exact ⟨v,Or.inl rfl,K_lift K hk00 hk01 hk10 hk11 v hv x h a⟩
  have hc := C_odd_flip C hc00 hc01 v hv
  have hc' : (C *ᵥ v) 0%2=1 := by omega
  have hcx : (C *ᵥ v) 0%4=x%4 := by omega
  exact ⟨C *ᵥ v,Or.inr rfl,K_lift K hk00 hk01 hk10 hk11 _ hc' x hcx a⟩

theorem even_lift (T C C2 : Mat)
    (ht00 : T 0 0%4=1) (ht01 : T 0 1%4=2) (ht10 : T 1 0%2=0) (ht11 : T 1 1%2=1)
    (hc00 : C 0 0%4=3) (hc01 : C 0 1%8=4) (hc10 : C 1 0%2=0) (hc11 : C 1 1%2=1)
    (hs00 : C2 0 0%8=1) (hs01 : C2 0 1%16=8) (hs10 : C2 1 0%8=0) (hs11 : C2 1 1%8=1)
    (v w : Vec) (hv0 : v 0%2=0) (hv1 : v 1%2=1)
    (hneg0 : w 0%8=(-v 0)%8) (hneg1 : w 1%4=(-v 1)%4)
    (x : ℤ) (hx : x%2=0) (a : ℕ) :
    ∃ z : Vec, (z=v ∨ z=w ∨ z=T *ᵥ v ∨ z=T *ᵥ w ∨
      z=C *ᵥ v ∨ z=C *ᵥ (T *ᵥ v)) ∧ ∃ n, (C2^n *ᵥ z) 0 ≡ x [ZMOD (2^(3+a):ℤ)] := by
  obtain ⟨z,hz,hz0,hz1⟩ := even_seed T C ht00 ht01 ht10 ht11
    hc00 hc01 hc10 hc11 v w hv0 hv1 hneg0 hneg1 x hx
  have hz0' : z 0%2=0 := by omega
  exact ⟨z,hz,C2_lift C2 hs00 hs01 hs10 hs11 z hz0' hz1 x hz0 a⟩


def startVec : Vec := fun i => if i=0 then 1 else 0

theorem seed_pair_neg (F C : Mat)
    (hf00 : F 0 0%8=2) (hf01 : F 0 1%8=2) (hf10 : F 1 0%4=1)
    (hc00 : C 0 0%4=3) (hc10 : C 1 0%4=0) :
    let v := F *ᵥ startVec
    let w := F *ᵥ (C *ᵥ startVec)
    v 0%8=2 ∧ v 1%4=1 ∧ w 0%8=6 ∧ w 1%4=3 ∧
    w 0%8=(-v 0)%8 ∧ w 1%4=(-v 1)%4 := by
  have hs : ∀ A : Mat, ∀ i, (A *ᵥ startVec) i=A i 0 := by
    intro A i
    simp [vec_apply,startVec]
  dsimp only
  rw [hs F 0,hs F 1]
  have hw0 : (F *ᵥ (C *ᵥ startVec)) 0%8=6 := by
    rw [vec_apply,hs C 0,hs C 1,mod_linear,hf00,hf01]
    omega
  have hw1 : (F *ᵥ (C *ᵥ startVec)) 1%4=3 := by
    rw [vec_apply,hs C 0,hs C 1,mod_linear,hf10,hc00,hc10]
    norm_num
  exact ⟨hf00,hf10,hw0,hw1,by omega,by omega⟩

theorem even_odd_preserved (A : Mat) (h01 : A 0 1%2=0) (h11 : A 1 1%2=1)
    (v : Vec) (hv0 : v 0%2=0) (hv1 : v 1%2=1) :
    (A *ᵥ v) 0%2=0 ∧ (A *ᵥ v) 1%2=1 := by
  constructor
  · rw [vec_apply,mod_linear,h01,hv0]; norm_num
  · rw [vec_apply,mod_linear,h11,hv0,hv1]; norm_num

def applyWord (L : List Mat) (v : Vec) : Vec :=
  L.foldl (fun w A => A *ᵥ w) v

theorem word_low_neg (L : List Mat)
    (hL : ∀ A ∈ L, A 0 1%2=0 ∧ A 1 1%2=1)
    (v w : Vec) (hv0 : v 0%2=0) (hv1 : v 1%2=1)
    (hneg0 : w 0%8=(-v 0)%8) (hneg1 : w 1%4=(-v 1)%4) :
    (applyWord L v) 0%2=0 ∧ (applyWord L v) 1%2=1 ∧
    (applyWord L w) 0%8=(-(applyWord L v) 0)%8 ∧
    (applyWord L w) 1%4=(-(applyWord L v) 1)%4 := by
  induction L generalizing v w with
  | nil => exact ⟨hv0,hv1,hneg0,hneg1⟩
  | cons A L ih =>
    obtain ⟨h0,h1⟩ := hL A (by simp)
    obtain ⟨hv0',hv1'⟩ := even_odd_preserved A h0 h1 v hv0 hv1
    exact ih (fun B hB => hL B (by simp [hB])) _ _ hv0' hv1'
      (low_neg_top A h0 hneg0 hneg1) (low_neg_bottom A hneg0 hneg1)

theorem odd_row_mul (A B : Mat) (ha0 : A 0 0%2=1) (ha1 : A 0 1%2=0)
    (hb0 : B 0 0%2=1) (hb1 : B 0 1%2=0) :
    (A*B) 0 0%2=1 ∧ (A*B) 0 1%2=0 := by
  constructor
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    rw [mod_linear,ha0,ha1,hb0]; norm_num
  · simp only [Matrix.mul_apply,Fin.sum_univ_two]
    rw [mod_linear,ha0,ha1,hb1]; norm_num

end TwoAdicOrbit
