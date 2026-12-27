module

public import problems.balanced_beta_designs.lean.Pell
public import problems.balanced_beta_designs.lean.ThreeCutoff

@[expose] public section
namespace BalancedBetaThree

def z (a : ℕ) := a*(a+1)

theorem z_residue (a p : ℕ) : z a % p = z (a%p) % p := by
  unfold z
  conv_lhs => rw [Nat.mul_mod]
  rw [Nat.add_mod]
  conv_rhs => rw [Nat.mul_mod]
  simp

theorem z_even (a : ℕ) : z a % 2=0 := by
  rw [z_residue]
  have H := Nat.mod_lt a (by decide : 0<2)
  interval_cases h : a%2 <;> decide

theorem z_mod3 (a : ℕ) : z a % 3 = if a%3=1 then 2 else 0 := by
  rw [z_residue]
  have H := Nat.mod_lt a (by decide : 0<3)
  interval_cases h : a%3 <;> decide

/-- The arithmetic roots of the balanced beta(3) covering polynomial. -/
structure RootData (k a b F : ℕ) : Prop where
  k_gt : 6<k
  k_mod4 : k%4=2
  k_mod3 : k%3=0
  roots : a<b ∧ b<k
  sum : z a+z b=6*k-10
  prod : z a*z b=6*(k-1)*(k-2)
  factor : 12*F=(k+1)*(k-a)*(k+a+1)*(k-b)*(k+b+1)

theorem z_b_lt {k a b F} (h : RootData k a b F) : z b<5*k := by
  by_contra! hneg
  have hs := h.sum
  have hp := h.prod
  have hk := h.k_gt
  have ha : z a+10≤k := by omega
  have hb : z b≤6*k := by omega
  have H := Nat.mul_le_mul (show z a≤k-10 by omega) hb
  have hk10 : 10≤k := by omega
  have h1 : k-1+1=k := by omega
  have h2 : k-2+2=k := by omega
  have h10 : k-10+10=k := by omega
  zify at *
  nlinarith

theorem pair_factor {k a : ℕ} (ha : a≤k) :
    (k-a)*(k+a+1)+z a=z k := by
  let t:=k-a
  have h : k=t+a := by dsimp [t]; omega
  change t*(k+a+1)+z a=z k
  rw [h,z,z]
  ring

theorem two_dvd_F {k a b F} (h : RootData k a b F) : 2∣F := by
  let U := (k-a)*(k+a+1)
  let V := (k-b)*(k+b+1)
  have hu : U+z a=z k := pair_factor (by have := h.roots; omega)
  have hv : V+z b=z k := pair_factor h.roots.2.le
  have hz4 : z k %4=2 := by rw [z_residue,h.k_mod4]; decide
  have hs := h.sum
  have hk4 := h.k_mod4
  have hk := h.k_gt
  have hU2 : U%2=0 := by have H:=z_even a; have H':=z_even k; omega
  have hV2 : V%2=0 := by have H:=z_even b; have H':=z_even k; omega
  have hmod : U%4=0 ∨ V%4=0 := by omega
  have hd : 8∣U*V := by
    rcases hmod with h0|h1
    · exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero hV2)
    · exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hU2) (Nat.dvd_of_mod_eq_zero h1)
  have HF : 12*F=(k+1)*(U*V) := by simpa [U,V,Nat.mul_assoc] using h.factor
  have hd' : 8∣12*F := by rw [HF]; exact dvd_mul_of_dvd_right hd _
  obtain ⟨w,hw⟩:=hd'
  exact ⟨F/2,by omega⟩

theorem some_root_mod3 {k a b F} (h : RootData k a b F) : a%3=1 ∨ b%3=1 := by
  by_contra! hn
  have ha := z_mod3 a
  have hb := z_mod3 b
  rw [ite_eq_right hn.1] at ha
  rw [ite_eq_right hn.2] at hb
  have hs := h.sum
  have hk := h.k_gt
  omega

theorem rootFactor_dvd {k a b F} (h : RootData k a b F) {c : ℕ} (hc : c=a ∨ c=b) :
    k-c ∣ 12*F := by
  rcases hc with rfl|rfl
  · rw [h.factor]
    refine ⟨(k+1)*(k+c+1)*(k-b)*(k+b+1),?_⟩
    ring
  · rw [h.factor]
    refine ⟨(k+1)*(k-a)*(k+a+1)*(k+c+1),?_⟩
    ring

theorem rootFactor_prime_dvd_F {k a b F} (h : RootData k a b F)
    {c p : ℕ} (hc : c=a ∨ c=b) (hc3 : c%3=1) (hp : p∈(k-c).primeFactors) : p∣F := by
  have H := Nat.mem_primeFactors.mp hp
  by_cases hp2 : p=2
  · simpa [hp2] using two_dvd_F h
  have hc_lt : c<k := by rcases hc with rfl|rfl <;> have := h.roots <;> omega
  have hB3 : ¬3∣k-c := by
    intro H3
    obtain ⟨w,hw⟩:=H3
    have Hk:=h.k_mod3
    omega
  have hp3 : p≠3 := fun he=>hB3 (he ▸ H.2.1)
  have hp12 : ¬p∣12 := by
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0<12) hd
    have hprime := H.1
    interval_cases p <;> norm_num at *
  exact (H.1.dvd_mul.mp (H.2.1.trans (rootFactor_dvd h hc))).resolve_left hp12

theorem no_small_roots {k a b F} (h : RootData k a b F) (hkcut:k<2^1000) : False := by
  let t := k-2
  let x := (z b-z a)/2
  have hk := h.k_gt
  have hsum := h.sum
  have hprod := h.prod
  have hab := h.roots.1
  have hza : z a<z b := by unfold z; nlinarith
  have ha2 := z_even a
  have hb2 := z_even b
  have he : z b=z a+2*x := by dsimp [x]; omega
  have ht : k=t+2 := by dsimp [t]; omega
  have hlo : z a+x=3*t+1 := by omega
  have hhi : z b=3*t+1+x := by omega
  have hz1 : (z a:ℤ)=3*(t:ℤ)+1-x := by omega
  have hz2 : (z b:ℤ)=3*(t:ℤ)+1+x := by exact_mod_cast hhi
  have hp : z a*z b=6*(t+1)*t := by rw [ht] at hprod; simpa [Nat.add_sub_cancel] using hprod
  have hpZ : (z a:ℤ)*(z b:ℤ)=6*((t:ℤ)+1)*t := by exact_mod_cast hp
  rw [hz1,hz2] at hpZ
  have heZ : (x:ℤ)^2=3*(t:ℤ)^2+1 := by nlinarith
  have hpell : x^2=3*t^2+1 := by exact_mod_cast heZ
  have hl : (2*a+1)^2=4*(3*t+1-x)+1 := by
    have hh : 3*t+1-x=z a := by omega
    rw [hh,z]; ring
  have hh : (2*b+1)^2=4*(3*t+1+x)+1 := by rw [←hhi,z]; ring
  apply no_small_pell hpell (by omega) (by rw [←ht]; have := h.k_mod4; omega) (by omega) hl hh

set_option exponentiation.threshold 1100 in
/-- No parameters surviving the literal root, divisibility and localization
conditions exist. The small and large ranges are both kernel-verified. -/
theorem no_roots_localized {k a b F : ℕ} {s : ℕ→ℕ} (h : RootData k a b F)
    (hl : ∀ p : ℕ, p.Prime → p∣F → k<p^s p)
    (hu : ∀ p : ℕ, p.Prime → p∣F → p^s p≤k+b+1) : False := by
  by_cases hk : k<144
  · apply no_small_roots h; norm_num; omega
  have hk' : 144≤k := by omega
  have hm := sqrt_margin hk' (z_b_lt h)
  obtain ⟨hab,hbk⟩ := h.roots
  obtain ⟨c,hc,hc3⟩ : ∃ c, (c=a ∨ c=b) ∧ c%3=1 := by
    rcases some_root_mod3 h with h1|h2
    · exact ⟨a,Or.inl rfl,h1⟩
    · exact ⟨b,Or.inr rfl,h2⟩
  have hc_lt : c<k := by rcases hc with rfl|rfl <;> omega
  have hc_b : c≤b := by rcases hc with rfl|rfl <;> omega
  have hBgt : 1<k-c := by
    have HR := Nat.sqrt_le' k
    have HR' := Nat.le_sqrt'.mpr (show 12^2≤k by norm_num; omega)
    have HH : 12*k.sqrt≤k.sqrt^2 := by simpa [pow_two] using Nat.mul_le_mul_right k.sqrt HR'
    have HH' := HH.trans HR
    omega
  have hBlt : k-c<k := by
    have hcpos : 0<c:=by omega
    omega
  have hB3 : ¬3∣k-c := by intro H; obtain ⟨w,hw⟩:=H; have Hk:=h.k_mod3; omega
  have data : GapData k (k-c) (k+b+1) s := by
    refine ⟨hk',hBgt,hBlt,by omega,by omega,hB3,?_,?_⟩
    · intro p hp
      rcases hp with rfl|hp
      · exact hl 2 Nat.prime_two (two_dvd_F h)
      · exact hl p (Nat.mem_primeFactors.mp hp).1 (rootFactor_prime_dvd_F h hc hc3 hp)
    · intro p hp
      rcases hp with rfl|hp
      · exact hu 2 Nat.prime_two (two_dvd_F h)
      · exact hu p (Nat.mem_primeFactors.mp hp).1 (rootFactor_prime_dvd_F h hc hc3 hp)
  exact no_small_roots h (localized_cutoff data)

#print axioms no_small_roots
#print axioms no_roots_localized
end BalancedBetaThree
