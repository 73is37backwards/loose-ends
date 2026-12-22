module

public import problems.rainbow_ap_supersaturation.lean.QuadraticFourier

@[expose] public section

namespace RainbowAmplification
open Finset
def numerators (d : ℕ) : Finset ℕ := (Icc 1 d).filter fun a => a.Coprime d
noncomputable def primitiveEnergy (A : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ a ∈ numerators d, energy A a d

lemma energy_mul_cancel (A : Finset ℕ) (k a d : ℕ) (hk : 0<k) (hd : 0<d) :
    energy A (k*a) (k*d) = energy A a d := by
  have hh : expSum A (k*a) (k*d)=expSum A a d := by
    unfold expSum
    apply sum_congr rfl
    intro x hx
    apply congrArg Complex.exp
    push_cast
    field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne',show (d:ℂ)≠0 by exact_mod_cast hd.ne']
  simp [energy,hh]

lemma numerator_mem_lt (d a : ℕ) (hd : 1<d) (ha : a∈numerators d) :
    0<a ∧ a<d ∧ a.Coprime d := by
  obtain ⟨h,hc⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  have hn : a≠d := by
    intro he
    subst a
    have : d=1 := by simpa [Nat.Coprime] using hc
    omega
  exact ⟨h1,lt_of_le_of_ne h2 hn,hc⟩

lemma gcd_map (p d a : ℕ) (_hp : 0<p) (hd : d∈p.divisors.erase 1) (ha : a∈numerators d) :
    ((p/d)*a).gcd p=p/d := by
  obtain ⟨hdne,hdmem⟩ := mem_erase.mp hd
  have hdiv := (Nat.mem_divisors.mp hdmem).1
  have hcop := (mem_filter.mp ha).2
  have he := Nat.div_mul_cancel hdiv
  nth_rw 2 [←he]
  rw [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one]

lemma energy_decomposition (A : Finset ℕ) (p : ℕ) (hp : 0<p) :
    ∑ b ∈ (range p).erase 0,energy A b p =
      ∑ d ∈ p.divisors.erase 1, primitiveEnergy A d := by
  classical
  unfold primitiveEnergy
  rw [sum_sigma']
  symm
  let S := (p.divisors.erase 1).sigma numerators
  change ∑ z ∈ S, energy A z.2 z.1 = _
  apply sum_bij (fun z _ => (p/z.1)*z.2)
  · intro z hz
    obtain ⟨hd,ha⟩ := mem_sigma.mp hz
    obtain ⟨hdne,hdmem⟩ := mem_erase.mp hd
    have hdiv := (Nat.mem_divisors.mp hdmem).1
    have hdpos := Nat.pos_of_dvd_of_pos hdiv hp
    have hdl := Nat.le_of_dvd hp hdiv
    have hk := Nat.div_pos hdl hdpos
    obtain ⟨ha0,halt,_⟩ := numerator_mem_lt z.1 z.2 (by omega) ha
    apply mem_erase.mpr
    refine ⟨(Nat.mul_pos hk ha0).ne',mem_range.mpr ?_⟩
    have hh := Nat.mul_lt_mul_of_pos_left halt hk
    simpa [Nat.div_mul_cancel hdiv] using hh
  · intro z hz w hw he
    obtain ⟨hd,ha⟩ := mem_sigma.mp hz
    obtain ⟨hd',ha'⟩ := mem_sigma.mp hw
    have hg : p/z.1=p/w.1 := by rw [←gcd_map p z.1 z.2 hp hd ha,←gcd_map p w.1 w.2 hp hd' ha',he]
    have hzdiv := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    have hwdiv := (Nat.mem_divisors.mp (mem_erase.mp hd').2).1
    have hzp := Nat.pos_of_dvd_of_pos hzdiv hp
    have hk := Nat.div_pos (Nat.le_of_dvd hp hzdiv) hzp
    have hde : z.1=w.1 := by
      apply Nat.eq_of_mul_eq_mul_left hk
      rw [Nat.div_mul_cancel hzdiv,hg,Nat.div_mul_cancel hwdiv]
    have hae : z.2=w.2 := by
      apply Nat.eq_of_mul_eq_mul_left hk
      simpa only [hg] using he
    cases z with | mk d a =>
      cases w with | mk e b =>
        simp at hde hae
        subst e
        subst b
        rfl
  · intro b hb
    obtain ⟨hb0,hbr⟩ := mem_erase.mp hb
    have hbp := mem_range.mp hbr
    let g := b.gcd p
    have hg : 0<g := Nat.gcd_pos_of_pos_right b hp
    let d := p/g
    let a := b/g
    have hgp : g∣p := Nat.gcd_dvd_right b p
    have hgb : g∣b := Nat.gcd_dvd_left b p
    have hda : d*g=p := Nat.div_mul_cancel hgp
    have haa : a*g=b := Nat.div_mul_cancel hgb
    have hdv : d∣p := ⟨g,hda.symm⟩
    have ha0 : 0<a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hgb) hg
    have hal : a<d := by
      apply Nat.lt_of_mul_lt_mul_right (show a*g<d*g by rw [haa,hda]; exact hbp)
    have hc : a.Coprime d := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right b hp)
    have hdm : d∈p.divisors.erase 1 := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨hdv,hp.ne'⟩⟩
    have ham : a∈numerators d := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha0,hal.le⟩,hc⟩
    have hpd : p/d=g := by rw [←hda,Nat.mul_div_cancel_left _ (by omega : 0<d)]
    exact ⟨⟨d,a⟩,mem_sigma.mpr ⟨hdm,ham⟩,by dsimp only; rw [hpd,mul_comm,haa]⟩
  · intro z hz
    obtain ⟨hd,ha⟩ := mem_sigma.mp hz
    have hdiv := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    have hdpos := Nat.pos_of_dvd_of_pos hdiv hp
    have hk := Nat.div_pos (Nat.le_of_dvd hp hdiv) hdpos
    rw [←energy_mul_cancel A (p/z.1) z.2 z.1 hk hdpos,Nat.div_mul_cancel hdiv]

/-- Exactly the weighted Farey-fraction inequality (2.6) of Montgomery--Vaughan,
specialized to the indicator coefficients of a finite subset of [0,N). -/
def weightedFareySieve : Prop :=
  ∀ (A : Finset ℕ) (N Q : ℕ), A⊆range N → 0<N → 0<Q →
    (∑ d ∈ Icc 1 Q,primitiveEnergy A d / ((N:ℝ)+(3:ℝ)/2*d*Q)) ≤ A.card

theorem weightedSieve_of_Farey (H : weightedFareySieve) : weightedSieve := by
  intro A N Q hA hN hQ
  refine ⟨primitiveEnergy A,?_,?_,?_⟩
  · intro d
    unfold primitiveEnergy energy
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  · intro p hp hpQ
    rw [v_eq_energy A p hp,energy_decomposition A p hp]
  · have hh := H A N Q hA hN hQ
    apply le_trans _ hh
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨by omega,h2⟩
    · intro d hd _
      unfold primitiveEnergy energy
      exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
#print axioms weightedSieve_of_Farey
end RainbowAmplification
