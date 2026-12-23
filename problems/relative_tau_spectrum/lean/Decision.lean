module

public import problems.zelinsky_cyclotomic.lean.FixedTau
public import problems.zelinsky_cyclotomic.lean.Necessity

set_option warningAsError true
@[expose] public section
open scoped BigOperators
open Polynomial
namespace TauDecision
open TauConstruction TauCyclotomic

/-- The gcd controlling powers of numbers with a prescribed divisor count. -/
def D (u : ℕ) : ℕ := u.primeFactors.gcd (fun p => p-1)

theorem D_pos {u : ℕ} (hu : 1<u) : 0 < D u := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,(Nat.sub_pos_of_lt hp.one_lt).ne'⟩)

theorem prescribed_power {b u : ℕ} (hb : 0<b) (h : b.divisors.card = u) :
    ∃ a : ℕ, b = a ^ D u := by
  by_cases hu : u=1
  · have hb1 := (Nat.divisors_card_eq_one_iff _).mp (h.trans hu)
    exact ⟨1,by simp [hb1]⟩
  have hu0 : 0<u := by rw [← h]; exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hb.ne'⟩
  apply exists_power_of_tau_prime_congruence b (D u) hb.ne'
  intro p hp hpd
  exact Finset.gcd_dvd (Nat.mem_primeFactors.mpr ⟨hp,h ▸ hpd,hu0.ne'⟩)

theorem prime_residue {t : ℕ} (ht : 0 < t) (u : (ZMod t)ˣ) (B : ℕ) :
    ∃ b > B, b.Prime ∧ (b : ZMod t) = u := by
  let _ : NeZero t := ⟨ht.ne'⟩
  obtain ⟨b,hb,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq B ht.ne' (ZMod.val_coe_unit_coprime u)
  exact ⟨b,hb,hp, ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm).trans (ZMod.natCast_zmod_val _)⟩

/-- Realise an arbitrary unit power modulo t as a positive integer of divisor count U.
The divisor count U need not be t, and the modulus t need not be squarefree. -/
theorem realize_units_bound {t U : ℕ} (ht : 0<t) (hU : 0<U) (u : (ZMod t)ˣ) (B : ℕ) :
    ∃ b : ℕ, 0<b ∧ (1<U → B<b) ∧ b.divisors.card=U ∧ b.Coprime t ∧
        (b:ZMod t) = (u:ZMod t)^D U := by
  classical
  by_cases hU1 : U=1
  · subst U
    exact ⟨1,by simp,by simp,by simp,by simp,by simp [D]⟩
  let S := U.primeFactors
  let e (j : ℕ) := j-1
  obtain ⟨c,hc⟩ := bezout S e
  obtain ⟨k,hk⟩ := U.prod_primeFactors_dvd
  have hkpos : 0<k := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hk
    omega
  obtain ⟨b,hmono,hbB,hb⟩ := increasing_choices
    (fun j b => b.Prime ∧ (b : ZMod t) = ((u ^ c j : (ZMod t)ˣ) : ZMod t))
    (fun j C => prime_residue ht (u ^ c j) C) B
  let v := ∏ j ∈ S, b j ^ e j
  have hv : 0<v := Finset.prod_pos fun i _ => pow_pos (hb i).1.pos _
  have hvB : B<v := by
    obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1<U)
    exact (hbB p).trans_le ((Nat.le_pow (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)).trans
      (Nat.le_of_dvd hv (Finset.dvd_prod_of_mem (fun j => b j ^ e j) hp)))
  have htau : v.divisors.card = ∏ j ∈ S, j := by
    rw [← ArithmeticFunction.sigma_zero_apply]
    change ArithmeticFunction.sigma 0 (∏ j ∈ S, b j ^ e j) = _
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (hb j).1]
      exact Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors hj).one_le
    · intro i _ j _ hij
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hb i).1 (hb j).1).mpr
        (fun hij' => hij (hmono.injective hij')))
  have hres : (v : ZMod t) = (u : ZMod t) ^ D U := by
    change ((∏ j ∈ S, b j ^ e j : ℕ) : ZMod t) = _
    rw [Nat.cast_prod]
    calc
      _ = ∏ j ∈ S, ((u ^ ((e j : ℤ) * c j) : (ZMod t)ˣ) : ZMod t) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [Nat.cast_pow, (hb j).2, zpow_mul', zpow_natCast, Units.val_pow_eq_pow_val]
      _ = ((u ^ ((S.gcd e : ℕ) : ℤ) : (ZMod t)ˣ) : ZMod t) := by
        rw [hc, ← prod_zpowers]
        exact (map_prod (Units.coeHom (ZMod t)) _ _).symm
      _ = _ := by simp [D]; rfl
  obtain ⟨l,hl,hlp,hlr⟩ := prime_residue ht 1 v
  have hcvl : v.Coprime l :=
    (hlp.coprime_iff_not_dvd.mpr fun h => (Nat.not_le.mpr hl) (Nat.le_of_dvd hv h)).symm
  have hkval : (l^(k-1)).divisors.card=k := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hlp]
    omega
  have hcount : (v*l^(k-1)).divisors.card=U := by
    rw [Nat.Coprime.card_divisors_mul (hcvl.pow_right _), htau, hkval]
    exact hk.symm
  have hres' : ((v*l^(k-1):ℕ):ZMod t) = (u:ZMod t)^D U := by
    rw [Nat.cast_mul,Nat.cast_pow,hlr,Units.val_one,one_pow,mul_one,hres]
  refine ⟨v*l^(k-1),Nat.mul_pos hv (pow_pos hlp.pos _),
    fun _ => hvB.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hlp.pos _)),hcount,?_,hres'⟩
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [hres']
  exact u.isUnit.pow _

theorem realize_units {t U : ℕ} (ht : 0<t) (hU : 0<U) (u : (ZMod t)ˣ) :
    ∃ b : ℕ, 0<b ∧ b.divisors.card=U ∧ b.Coprime t ∧ (b:ZMod t)=(u:ZMod t)^D U := by
  obtain ⟨b,hb,_,hcount,hcop,hres⟩ := realize_units_bound ht hU u 0
  exact ⟨b,hb,hcount,hcop,hres⟩

theorem divisor_count_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    (∏ p ∈ S, p^e p).divisors.card = ∏ p ∈ S, (e p+1) := by
  rw [← ArithmeticFunction.sigma_zero_apply]
  rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
  · apply Finset.prod_congr rfl
    intro p hp
    exact ArithmeticFunction.sigma_zero_apply_prime_pow (hS p hp)
  · intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne)

/-- Breaking the finite prime support off n, even when it contains primes missing from n. -/
theorem capture_support {n t : ℕ} (hn : 0<n) (ht : 0<t) :
    ∃ b : ℕ, 0<b ∧ b.Coprime t ∧
      n = (∏ p ∈ t.primeFactors, p^n.factorization p) * b := by
  classical
  let S := t.primeFactors
  let R := n.primeFactors
  let b := ∏ p ∈ R\S, p^n.factorization p
  have heq : ∏ p ∈ R∩S, p^n.factorization p = ∏ p ∈ S, p^n.factorization p := by
    apply Finset.prod_subset Finset.inter_subset_right
    intro p hp hpn
    have hpd : ¬ p∣n := by
      intro h
      exact hpn (Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hn.ne'⟩,hp⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  refine ⟨b,Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _),?_,?_⟩
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    obtain ⟨hpR,hpS⟩ := Finset.mem_sdiff.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpR
    apply Nat.Coprime.pow_left
    exact hprime.coprime_iff_not_dvd.mpr
      fun h => hpS (Nat.mem_primeFactors.mpr ⟨hprime,h,ht.ne'⟩)
  · rw [← heq]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').trans
      (Finset.prod_inter_mul_prod_sdiff R S (fun p => p^n.factorization p)).symm

/-- A product of powers of primes dividing t is coprime to every b coprime to t. -/
theorem support_coprime {b t : ℕ} (hb : b.Coprime t) (e : ℕ → ℕ) :
    (∏ p ∈ t.primeFactors, p^e p).Coprime b := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  exact (hb.symm.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left _

/-- The finite exponent choices at the prime divisors of t. -/
def Choice (t : ℕ) := (↑(t.primeFactors) : Type) → Fin t
instance (t : ℕ) : Fintype (Choice t) := inferInstanceAs (Fintype ((↑(t.primeFactors) : Type) → Fin t))

def exponents {t : ℕ} (e : Choice t) (p : ℕ) : ℕ :=
  if h : p ∈ t.primeFactors then e ⟨p,h⟩ else 0

def A {t : ℕ} (e : Choice t) : ℕ := ∏ p ∈ t.primeFactors, p^exponents e p
def H {t : ℕ} (e : Choice t) : ℕ := ∏ p ∈ t.primeFactors, (exponents e p+1)

theorem A_pos {t : ℕ} (e : Choice t) : 0<A e :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem H_pos {t : ℕ} (e : Choice t) : 0<H e :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem count_A {t : ℕ} (e : Choice t) : (A e).divisors.card=H e :=
  divisor_count_product (fun _ hp => Nat.prime_of_mem_primeFactors hp) (exponents e)

/-- Finite test using one choice of exponent (0,..,t−1) per prime divisor of t,
and one residue (0,..,t−1). The branch U=1 needs no separate test:
D 1=0 so the unit residue disappears. -/
def Pass (Q : ℤ[X]) {t : ℕ} (e : Choice t) (x : Fin t) : Prop :=
  H e ∣ t ∧ (x:ℕ).Coprime t ∧
    (t:ℤ) ∣ Q.eval (((A e)*(x:ℕ)^(D (t/H e)):ℕ):ℤ)

theorem extract_pass (Q : ℤ[X]) {t n : ℕ} (ht : 0<t) (hn : 0<n)
    (htau : n.divisors.card=t) (hd : (t:ℤ)∣Q.eval (n:ℤ)) :
    ∃ (e : Choice t) (x : Fin t) (b : ℕ), Pass Q e x ∧ n=A e*b ∧ b.divisors.card=t/H e ∧ 0<b ∧ b.Coprime t := by
  classical
  have bound (p : ℕ) : n.factorization p < t := by
    by_cases hp : p ∈ n.primeFactors
    · have hdiv : n.factorization p+1 ∣ n.divisors.card := by
        rw [Nat.card_divisors hn.ne']
        exact Finset.dvd_prod_of_mem _ hp
      rw [htau] at hdiv
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_dvd ht hdiv)
    · have hzero := (Nat.factorization_eq_zero_iff n p).mpr (by
        by_cases hprime : p.Prime
        · exact Or.inr (Or.inl (fun h => hp (Nat.mem_primeFactors.mpr ⟨hprime,h,hn.ne'⟩)))
        · exact Or.inl hprime)
      simpa [hzero] using ht
  let e : Choice t := fun p => ⟨n.factorization p,bound p⟩
  have he (p) (hp : p∈t.primeFactors) : exponents e p=n.factorization p := by
    simp [exponents,hp,e]
  obtain ⟨b,hb,hbc,hnb⟩ := capture_support hn ht
  have hA : A e = ∏ p ∈ t.primeFactors, p^n.factorization p := by
    unfold A
    exact Finset.prod_congr rfl (fun p hp => by rw [he p hp])
  rw [← hA] at hnb
  have htau' : t=H e*b.divisors.card := by
    calc
      t = n.divisors.card := htau.symm
      _ = (A e*b).divisors.card := congrArg (fun y : ℕ => y.divisors.card) hnb
      _ = (A e).divisors.card*b.divisors.card := Nat.Coprime.card_divisors_mul (support_coprime hbc (exponents e))
      _ = H e*b.divisors.card := by rw [count_A]
  have hU : t/H e=b.divisors.card := Nat.div_eq_of_eq_mul_right (H_pos e) htau'
  obtain ⟨a,ha⟩ := prescribed_power hb rfl
  let d := D (b.divisors.card)
  have ha' : b=a^d := ha
  let u : (ZMod t)ˣ := if h : 0<d then
    ZMod.unitOfCoprime a ((Nat.coprime_pow_left_iff h _ _).mp (ha' ▸ hbc))
    else 1
  have hres : (b:ZMod t) = (u:ZMod t)^d := by
    by_cases h : 0<d
    · simp [u,h,ZMod.coe_unitOfCoprime,ha']
    · have hz : d=0 := by omega
      simp [ha',hz]
  let _ : NeZero t := ⟨ht.ne'⟩
  let x : Fin t := ⟨(u:ZMod t).val,ZMod.val_lt _⟩
  have hx : (x:ℕ).Coprime t := ZMod.val_coe_unit_coprime u
  refine ⟨e,x,b,⟨⟨b.divisors.card,htau'⟩,hx,?_⟩,hnb,hU.symm,hb,hbc⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have ev (m : ℕ) : ((Q.eval (m:ℤ):ℤ):ZMod t) = Q.eval₂ (Int.castRingHom (ZMod t)) (m:ZMod t) := by simp
  rw [ev,Nat.cast_mul,Nat.cast_pow,hU,show ((x:ℕ):ZMod t)=(u:ZMod t) from ZMod.natCast_zmod_val _,←hres,
    ←Nat.cast_mul,←hnb,←ev]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

theorem realize_pass (Q : ℤ[X]) {t : ℕ} (ht : 0<t) {e : Choice t} {x : Fin t}
    (hpass : Pass Q e x) (B : ℕ) :
    ∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣Q.eval (n:ℤ) ∧ (1<t/H e → B<n) := by
  obtain ⟨hH,hx,hdiv⟩ := hpass
  have hU : 0<t/H e := by
    obtain ⟨k,hk⟩ := hH
    have hk0 : 0<k := by
      by_contra! hk0
      simp [Nat.eq_zero_of_le_zero hk0] at hk
      omega
    rw [Nat.div_eq_of_eq_mul_right (H_pos e) hk]
    exact hk0
  let u := ZMod.unitOfCoprime (x:ℕ) hx
  obtain ⟨b,hb,hbB,hbc,hcop,hres⟩ := realize_units_bound ht hU u B
  let n := A e*b
  have htau : n.divisors.card=t := by
    change (A e*b).divisors.card=t
    have hAC : (A e).Coprime b := support_coprime hcop (exponents e)
    rw [Nat.Coprime.card_divisors_mul hAC,count_A,hbc,mul_comm]
    exact Nat.div_mul_cancel hH
  refine ⟨n,Nat.mul_pos (A_pos e) hb,htau,?_,fun h => (hbB h).trans_le ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have ev (m : ℕ) : ((Q.eval (m:ℤ):ℤ):ZMod t) = Q.eval₂ (Int.castRingHom (ZMod t)) (m:ZMod t) := by simp
    rw [ev,show n=A e*b by rfl,Nat.cast_mul,hres,ZMod.coe_unitOfCoprime,←Nat.cast_pow,←Nat.cast_mul,←ev]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv

  · exact Nat.le_mul_of_pos_left _ (A_pos e)


theorem exact_decision (Q : ℤ[X]) {t : ℕ} (ht : 0<t) :
    (∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣Q.eval (n:ℤ)) ↔
      ∃ (e : Choice t) (x : Fin t), Pass Q e x := by
  constructor
  · rintro ⟨n,hn,htau,hd⟩
    obtain ⟨e,x,b,hp,_,_⟩ := extract_pass Q ht hn htau hd
    exact ⟨e,x,hp⟩
  · rintro ⟨e,x,hp⟩
    obtain ⟨n,hn,hcnt,hd,_⟩ := realize_pass Q ht hp 0
    exact ⟨n,hn,hcnt,hd⟩

/-- If no unit-part template has divisor count greater than one, the solutions
are exactly the valid products supported on the finite prime support of t. -/
theorem finite_solutions_description (Q : ℤ[X]) {t n : ℕ} (ht : 0<t)
    (hno : ¬∃ (e : Choice t) (x : Fin t), Pass Q e x ∧ 1<t/H e) :
    (0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣Q.eval (n:ℤ)) ↔
      ∃ e : Choice t, n=A e ∧ H e=t ∧ (t:ℤ)∣Q.eval (A e:ℤ) := by
  constructor
  · rintro ⟨hn,hc,hd⟩
    obtain ⟨e,x,b,hpass,hnb,hb,_,_⟩ := extract_pass Q ht hn hc hd
    have hu : ¬ 1<t/H e := fun hu => hno ⟨e,x,hpass,hu⟩
    have hprod := Nat.div_mul_cancel hpass.1
    have hU1 : t/H e=1 := by
      by_contra hn1
      have hh : t/H e=0 := by omega
      simp [hh] at hprod
      omega
    have hb1 := (Nat.divisors_card_eq_one_iff _).mp (hb.trans hU1)
    have hnt : n=A e := by simpa [hb1] using hnb
    refine ⟨e,hnt,?_,?_⟩
    · simpa [hU1] using hprod
    · rwa [← hnt]
  · rintro ⟨e,rfl,hc,hd⟩
    exact ⟨A_pos e,(count_A e).trans hc,hd⟩

theorem infinite_solutions_iff (Q : ℤ[X]) {t : ℕ} (ht : 0<t) :
    {n : ℕ | 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣Q.eval (n:ℤ)}.Infinite ↔
      ∃ (e : Choice t) (x : Fin t), Pass Q e x ∧ 1<t/H e := by
  constructor
  · intro hinf
    by_contra hno
    have hfin : (Set.range (A (t:=t))).Finite := Set.finite_range _
    apply hinf
    exact hfin.subset (fun n hn => by
      obtain ⟨e,he,_,_⟩ := (finite_solutions_description Q ht hno).mp hn
      exact ⟨e,he.symm⟩)
  · rintro ⟨e,x,hp,hu⟩
    apply Set.infinite_iff_exists_gt.mpr
    intro B
    obtain ⟨n,hn,hc,hd,hB⟩ := realize_pass Q ht hp B
    exact ⟨n,⟨hn,hc,hd⟩,hB hu⟩

instance (Q : ℤ[X]) {t : ℕ} (e : Choice t) (x : Fin t) : Decidable (Pass Q e x) := by
  unfold Pass
  infer_instance

/-- Executable finite test; the domain t=0 is not a divisor count of positive n. -/
def accepts (Q : ℤ[X]) (t : ℕ) : Bool :=
  decide (∃ (e : Choice t) (x : Fin t), Pass Q e x)

theorem accepts_correct (Q : ℤ[X]) {t : ℕ} (ht : 0<t) :
    accepts Q t = true ↔ ∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣Q.eval (n:ℤ) := by
  rw [accepts,decide_eq_true_eq]
  exact (exact_decision Q ht).symm

/-- Low-to-high coefficient list, evaluated by Horner's rule. -/
def evalList : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a::r, z => a+z*evalList r z

noncomputable def polyList : List ℤ → ℤ[X]
  | [] => 0
  | a::r => C a+X*polyList r

theorem polyList_eval (l : List ℤ) (z : ℤ) : (polyList l).eval z=evalList l z := by
  induction l with
  | nil => simp [polyList,evalList]
  | cons a r ih => simp [polyList,evalList,ih]

def PassList (l : List ℤ) {t : ℕ} (e : Choice t) (x : Fin t) : Prop :=
  H e ∣ t ∧ (x:ℕ).Coprime t ∧
    (t:ℤ) ∣ evalList l (((A e)*(x:ℕ)^(D (t/H e)):ℕ):ℤ)

instance (l : List ℤ) {t : ℕ} (e : Choice t) (x : Fin t) : Decidable (PassList l e x) := by
  unfold PassList
  infer_instance

/-- Directly executable on concrete coefficient lists, including negative coefficients. -/
def acceptsList (l : List ℤ) (t : ℕ) : Bool :=
  decide (∃ (e : Choice t) (x : Fin t), PassList l e x)

theorem acceptsList_correct (l : List ℤ) {t : ℕ} (ht : 0<t) :
    acceptsList l t = true ↔ ∃ n : ℕ, 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣(polyList l).eval (n:ℤ) := by
  rw [acceptsList,decide_eq_true_eq,exact_decision _ ht]
  simp [PassList,Pass,polyList_eval]

def infiniteList (l : List ℤ) (t : ℕ) : Bool :=
  decide (∃ (e : Choice t) (x : Fin t), PassList l e x ∧ 1<t/H e)

theorem infiniteList_correct (l : List ℤ) {t : ℕ} (ht : 0<t) :
    infiniteList l t = true ↔ {n : ℕ | 0<n ∧ n.divisors.card=t ∧ (t:ℤ)∣(polyList l).eval (n:ℤ)}.Infinite := by
  rw [infiniteList,decide_eq_true_eq,infinite_solutions_iff _ ht]
  simp [PassList,Pass,polyList_eval]

end TauDecision
