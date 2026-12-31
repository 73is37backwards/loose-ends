module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic
@[expose] public section

namespace Pomerance
open Finset
open scoped BigOperators

def Witness (A : Finset ℕ) (r : ℕ) : Prop :=
  ∃ B E : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧ E.card ≤ r ∧
    ∀ n ∈ B, n.primeFactors ⊆ E

private theorem trim {A B E : Finset ℕ} {r : ℕ}
    (hBA : B ⊆ A) (hB : r+1 ≤ B.card) (hE : E.card ≤ r)
    (h : ∀ n ∈ B, n.primeFactors ⊆ E) : Witness A r := by
  obtain ⟨C,hCB,hC⟩ := Finset.exists_subset_card_eq hB
  exact ⟨C,E,hCB.trans hBA,hC,hE,fun n hn => h n (hCB hn)⟩

private theorem fiber_count (A : Finset ℕ) (g : ℕ → ℕ) (R : Finset ℕ) :
    (A.filter (fun n => g n ∈ R)).card = ∑ z ∈ R, (A.filter (fun n => g n = z)).card := by
  classical
  have H := Finset.card_eq_sum_card_fiberwise
    (s := A.filter (fun n => g n ∈ R)) (t := R) (f := g)
    (fun n hn => (Finset.mem_filter.mp hn).2)
  rw [H]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  ext n
  simp only [Finset.mem_filter]
  constructor
  · tauto
  · rintro ⟨hn,he⟩
    exact ⟨⟨hn,he ▸ hz⟩,he⟩

private theorem extend_card {X Y : Finset ℕ} {m : ℕ} (hXY : X ⊆ Y)
    (hx : X.card ≤ m) (hy : m ≤ Y.card) :
    ∃ R : Finset ℕ, X ⊆ R ∧ R ⊆ Y ∧ R.card = m := by
  classical
  have H : m-X.card ≤ (Y \ X).card := by
    rw [Finset.card_sdiff_of_subset hXY]
    omega
  obtain ⟨R,hR,hRc⟩ := Finset.exists_subset_card_eq H
  refine ⟨X∪R,Finset.subset_union_left,Finset.union_subset hXY (hR.trans Finset.sdiff_subset),?_⟩
  have hd : Disjoint X R := by
    rw [Finset.disjoint_left]
    intro a ha hr
    exact (Finset.mem_sdiff.mp (hR hr)).2 ha
  rw [Finset.card_union_of_disjoint hd,hRc]
  omega

/-- Abstract grouping argument, with actual prime-factor support hypotheses. -/
theorem grouping (A S T P : Finset ℕ) (g : ℕ → ℕ)
    (_h0 : 0 ∉ P) (hT : T ⊆ S)
    (ht : T.card < S.card)
    (hlabel : ∀ n ∈ A, g n = 0 ∨ g n ∈ P)
    (hsmall : ∀ n ∈ A, g n = 0 → n.primeFactors ⊆ S)
    (hlarge : ∀ n ∈ A, g n ≠ 0 → n.primeFactors ⊆ insert (g n) T)
    (hsize : A.card = S.card+P.card+1)
    (hgrowth : A.card > 2*(S.card+T.card)) :
    Witness A (S.card+T.card) := by
  classical
  let U := (A.image g).erase 0
  let c := fun z => (A.filter (fun n => g n = z)).card
  let V := U.filter (fun z => 2 ≤ c z)
  have hUP : U ⊆ P := by
    intro z hz
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
    rcases hlabel n hn with H|H
    · exact False.elim ((Finset.mem_erase.mp hz).1 (he.symm.trans H))
    · exact he ▸ H
  have hu0 : 0 ∉ U := by simp [U]
  have hcount : ∀ z ∈ U, 1 ≤ c z := by
    intro z hz
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
    exact Finset.card_pos.mpr ⟨n,Finset.mem_filter.mpr ⟨hn,he⟩⟩
  have hmaps : ∀ n ∈ A, g n ∈ insert 0 U := by
    intro n hn
    by_cases h : g n = 0
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,Finset.mem_image_of_mem g hn⟩)
  have hsum : A.card = ∑ z ∈ insert 0 U, c z := Finset.card_eq_sum_card_fiberwise hmaps
  have hV : V ⊆ U := Finset.filter_subset _ _
  have smallcover (R : Finset ℕ) (hR : R ⊆ U) (hcR : R.card ≤ T.card)
      (hBC : S.card+T.card+1 ≤ (A.filter (fun n => g n ∈ insert 0 R)).card) :
      Witness A (S.card+T.card) := by
    apply trim (Finset.filter_subset _ _) hBC (E := S ∪ R)
    · exact (Finset.card_union_le _ _).trans (by omega)
    · intro n hn
      obtain ⟨hnA,hng⟩ := Finset.mem_filter.mp hn
      rcases Finset.mem_insert.mp hng with hg|hg
      · exact (hsmall n hnA hg).trans Finset.subset_union_left
      · have hg0 : g n ≠ 0 := fun h => hu0 (h ▸ hR hg)
        apply (hlarge n hnA hg0).trans
        exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right S hg,hT.trans Finset.subset_union_left⟩
  by_cases hv : V.card ≤ T.card
  · by_cases hu : U.card ≤ T.card
    · have hEq : A.filter (fun n => g n ∈ insert 0 U) = A := Finset.filter_eq_self.mpr hmaps
      apply smallcover U (by rfl) hu
      rw [hEq]
      omega
    · obtain ⟨R,hVR,hRU,hRc⟩ := extend_card hV hv (by omega : T.card ≤ U.card)
      have hd : Disjoint (insert 0 R) (U \ R) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        obtain ⟨hzu,hzr⟩ := Finset.mem_sdiff.mp hz'
        rcases Finset.mem_insert.mp hz with he|hr
        · exact hu0 (he ▸ hzu)
        · exact hzr hr
      have hEq : insert 0 R ∪ (U \ R) = insert 0 U := by
        ext z
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff]
        constructor
        · rintro ((he|hr)|⟨hu',_⟩)
          · exact Or.inl he
          · exact Or.inr (hRU hr)
          · exact Or.inr hu'
        · rintro (he|hu')
          · exact Or.inl (Or.inl he)
          · by_cases hr : z ∈ R
            · exact Or.inl (Or.inr hr)
            · exact Or.inr ⟨hu',hr⟩
      have hsum2 : A.card =
          (∑ z ∈ insert 0 R,c z)+(∑ z ∈ U \ R,c z) := by
        rw [←Finset.sum_union hd,hEq]
        exact hsum
      have hrem : (∑ z ∈ U \ R,c z) ≤ (U \ R).card := by
        calc
          _ ≤ ∑ z ∈ U \ R, (1:ℕ) := by
            apply Finset.sum_le_sum
            intro z hz
            obtain ⟨hzu,hzr⟩ := Finset.mem_sdiff.mp hz
            have hzv : z ∉ V := fun hv => hzr (hVR hv)
            have hlt : ¬2 ≤ c z := fun h => hzv (Finset.mem_filter.mpr ⟨hzu,h⟩)
            omega
          _ = _ := by simp
      rw [Finset.card_sdiff_of_subset hRU,hRc] at hrem
      have hcU := Finset.card_le_card hUP
      apply smallcover R hRU hRc.le
      rw [fiber_count]
      change S.card+T.card+1 ≤ ∑ z ∈ insert 0 R,c z
      omega
  · by_cases hu : S.card ≤ U.card
    · obtain ⟨Q,hQV,hQc⟩ := Finset.exists_subset_card_eq (show T.card+1 ≤ V.card by omega)
      obtain ⟨R,hQR,hRU,hRc⟩ := extend_card (hQV.trans hV) (by omega : Q.card ≤ S.card) hu
      have hsumR : S.card+T.card+1 ≤ ∑ z ∈ R,c z := by
        have hQ : 2*Q.card ≤ ∑ z ∈ Q,c z := by
          calc
            _ = ∑ z ∈ Q, (2:ℕ) := by simp [Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp (hQV hz)).2
        have hR' : (R \ Q).card ≤ ∑ z ∈ R \ Q,c z := by
          calc
            _ = ∑ z ∈ R \ Q,(1:ℕ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun z hz => hcount z (hRU (Finset.mem_sdiff.mp hz).1)
        have hsplit : Q ∪ (R \ Q) = R := Finset.union_sdiff_of_subset hQR
        have hdis : Disjoint Q (R \ Q) := by
          rw [Finset.disjoint_left]
          intro z hz hzr
          exact (Finset.mem_sdiff.mp hzr).2 hz
        have hh : (∑ z ∈ Q,c z)+(∑ z ∈ R \ Q,c z) = ∑ z ∈ R,c z := by rw [←Finset.sum_union hdis,hsplit]
        rw [Finset.card_sdiff_of_subset hQR,hRc] at hR'
        omega
      apply trim (Finset.filter_subset (fun n => g n ∈ R) A) (E := T ∪ R)
      · rw [fiber_count]
        exact hsumR
      · exact (Finset.card_union_le _ _).trans (by omega)
      · intro n hn
        obtain ⟨hnA,hng⟩ := Finset.mem_filter.mp hn
        have hng0 : g n ≠ 0 := fun h => hu0 (h ▸ hRU hng)
        exact (hlarge n hnA hng0).trans (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_union_right T hng,Finset.subset_union_left⟩)
    · let A0 := A.filter (fun n => g n = 0)
      let A1 := A.filter (fun n => g n ∈ U)
      have hd : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]
        intro n hn hn'
        exact hu0 ((Finset.mem_filter.mp hn).2 ▸ (Finset.mem_filter.mp hn').2)
      have hEq : A0 ∪ A1 = A := by
        ext n
        simp only [A0,A1,Finset.mem_union,Finset.mem_filter]
        constructor
        · tauto
        · intro hn
          rcases Finset.mem_insert.mp (hmaps n hn) with h|h
          · exact Or.inl ⟨hn,h⟩
          · exact Or.inr ⟨hn,h⟩
      have hsum' : A.card = A0.card+A1.card := by
        rw [← hEq,Finset.card_union_of_disjoint hd]
      by_cases hA0 : S.card+T.card+1 ≤ A0.card
      · apply trim (Finset.filter_subset _ A) hA0 (E := S)
        · omega
        · intro n hn
          exact hsmall n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
      · have hA1 : S.card+T.card+1 ≤ A1.card := by omega
        apply trim (Finset.filter_subset _ A) hA1 (E := T ∪ U)
        · exact (Finset.card_union_le _ _).trans (by omega)
        · intro n hn
          obtain ⟨hnA,hng⟩ := Finset.mem_filter.mp hn
          have hg0 : g n ≠ 0 := fun h => hu0 (h ▸ hng)
          exact (hlarge n hnA hg0).trans (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_union_right T hng,Finset.subset_union_left⟩)



/-- Prime-factor support in the source interval, including 1 if requested. -/
def Universal (n x r : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a ∧ a ≤ x) → A.card = n → Witness A r

/-- The least universally guaranteed number of distinct prime factors. -/
noncomputable def f (n x : ℕ) : ℕ := sInf {r | Universal n x r}

private theorem cofactor_bound {p q n ℓ d : ℕ}
    (hn : 0 < n) (hnx : n ≤ p*p) (hqℓ : q ≤ ℓ)
    (hℓ : ℓ ∈ n.primeFactors) (hd : d ∈ n.primeFactors) (hne : d ≠ ℓ)
    (hq : 0 < q) :
    d ≤ p*p/q := by
  have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hd)
    (Nat.prime_of_mem_primeFactors hℓ)).mpr hne
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hd)
    (Nat.dvd_of_mem_primeFactors hℓ)
  have hle := (Nat.le_of_dvd hn hdiv).trans hnx
  exact (Nat.le_div_iff_mul_le hq).mpr ((Nat.mul_le_mul_left d hqℓ).trans hle)

theorem square_bound {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hnext : ∀ l, p < l → Nat.Prime l → q ≤ l)
    (hbig : 4*p.primeCounting < (p*p).primeCounting+1) :
    Universal ((p*p).primeCounting+1) (p*p) (p.primeCounting+(p*p/q).primeCounting) := by
  classical
  intro A hA hAc
  let S := p.primesLE
  let T := (p*p/q).primesLE
  let P := (p*p).primesLE \ S
  let g : ℕ → ℕ := fun n =>
    if h : ∃ l ∈ n.primeFactors, p < l then Classical.choose h else 0
  have hp0 : 0 < p := hp.pos
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2 : p ≤ p*p := by nlinarith
  have hq0 : 0 < q := hq.pos
  have hdiv : p*p/q < p :=
    (Nat.div_lt_iff_lt_mul hq0).mpr (by nlinarith)
  have hT : T ⊆ S := by
    intro l hl
    have H := Nat.mem_primesLE.mp hl
    exact Nat.mem_primesLE.mpr ⟨H.1.trans hdiv.le,H.2⟩
  have hpS : p ∈ S := Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩
  have ht : T.card < S.card := by
    have he : T ⊆ S.erase p := by
      intro l hl
      refine Finset.mem_erase.mpr ⟨?_,hT hl⟩
      intro E
      have hh := (Nat.mem_primesLE.mp hl).1
      omega
    have H := Finset.card_le_card he
    rw [Finset.card_erase_of_mem hpS] at H
    have := Finset.card_pos.mpr ⟨p,hpS⟩
    omega
  have hSP : S ⊆ (p*p).primesLE := fun l hl => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hl).1.trans hp2,(Nat.mem_primesLE.mp hl).2⟩
  have hcards : S.card+P.card = (p*p).primeCounting := by
    dsimp [P]
    rw [Finset.card_sdiff_of_subset hSP, ← Nat.primesLE_card_eq_primeCounting]
    have H := Finset.card_le_card hSP
    omega
  have h0 : 0 ∉ P := by
    intro H
    exact Nat.not_prime_zero (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp H).1).2
  have hlabel : ∀ n ∈ A, g n = 0 ∨ g n ∈ P := by
    intro n hn
    by_cases H : ∃ l ∈ n.primeFactors, p < l
    · right
      have Hs := Classical.choose_spec H
      have Hg : g n = Classical.choose H := by simp only [g,dite_eq_left H]
      rw [Hg]
      apply Finset.mem_sdiff.mpr
      refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (hA n hn).1 (Nat.dvd_of_mem_primeFactors Hs.1)).trans
        (hA n hn).2,Nat.prime_of_mem_primeFactors Hs.1⟩,?_⟩
      intro hh
      exact (not_le_of_gt Hs.2) (Nat.mem_primesLE.mp hh).1
    · left
      simp only [g,dite_eq_right H]
  have hsmall : ∀ n ∈ A, g n = 0 → n.primeFactors ⊆ S := by
    intro n hn hng l hl
    refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hl⟩
    by_contra! hh
    have H : ∃ z ∈ n.primeFactors, p < z := ⟨l,hl,hh⟩
    have Hg : g n = Classical.choose H := by simp only [g,dite_eq_left H]
    have Hs := Classical.choose_spec H
    omega
  have hlarge : ∀ n ∈ A, g n ≠ 0 → n.primeFactors ⊆ insert (g n) T := by
    intro n hn hng l hl
    have H : ∃ z ∈ n.primeFactors, p < z := by
      by_contra HH
      exact hng (by simp only [g,dite_eq_right HH])
    have Hg : g n = Classical.choose H := by simp only [g,dite_eq_left H]
    have Hs := Classical.choose_spec H
    by_cases he : l = g n
    · simp [he]
    · apply Finset.mem_insert_of_mem
      have Hq := hnext _ Hs.2 (Nat.prime_of_mem_primeFactors Hs.1)
      refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_of_mem_primeFactors hl⟩
      apply cofactor_bound (hA n hn).1 (hA n hn).2 Hq Hs.1 hl (by omega) hq0
  have hbig' : 2*(S.card+T.card) < A.card := by
    have hS : S.card = p.primeCounting := Nat.primesLE_card_eq_primeCounting _
    omega
  simpa only [S,T,Nat.primesLE_card_eq_primeCounting] using
    grouping A S T P g h0 hT ht hlabel hsmall hlarge (by omega) hbig'

theorem square_f_bound {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hnext : ∀ l, p < l → Nat.Prime l → q ≤ l)
    (hbig : 4*p.primeCounting < (p*p).primeCounting+1) :
    f ((p*p).primeCounting+1) (p*p) ≤ p.primeCounting+(p*p/q).primeCounting := by
  exact Nat.sInf_le (square_bound hp hq hpq hnext hbig)

/-- Fixed consecutive-prime cluster and following gap, a consequence of the
Banks–Freiberg–Turnage-Butterbaugh theorem on strings of consecutive primes.
The published construction gives m primes in a fixed interval of width H,
followed by a gap g>H; the configuration occurs with arbitrarily large penultimate p. -/
def PrimeCluster : Prop :=
  ∀ m : ℕ, ∃ H g : ℕ, H < g ∧
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p+g) ∧
      (∀ l, p < l → Nat.Prime l → p+g ≤ l) ∧
      m ≤ ((p.primesLE).filter (fun l => p-H ≤ l)).card

private theorem cluster_deficit {p H g m : ℕ} (hHg : H < g)
    (hp : H*g+H+1 ≤ p)
    (hm : m ≤ ((p.primesLE).filter (fun l => p-H ≤ l)).card) :
    m+(p*p/(p+g)).primeCounting ≤ p.primeCounting := by
  have hHp : H ≤ p := by omega
  have hsub : p-H+H = p := Nat.sub_add_cancel hHp
  have hdiff : g = H+(g-H) := by omega
  have hpos : 1 ≤ g-H := by omega
  have hmul : p ≤ p*(g-H) := by simpa using Nat.mul_le_mul_left p hpos
  have hmul' : H*g < p*(g-H) := by omega
  have hineq : p*p < (p-H)*(p+g) := by
    calc
      p*p < p*p + p*(g-H)-H*g := by omega
      _ = (p-H)*(p+g) := by
        have h1 : p*p + p*(g-H) = (p-H)*(p+g) + H*g := by
          nlinarith [congrArg (fun z : ℕ => z*p) hsub,
            congrArg (fun z : ℕ => z*g) hsub,congrArg (fun z : ℕ => p*z) hdiff]
        omega
  have hq : 0 < p+g := by omega
  have hd : p*p/(p+g) < p-H := (Nat.div_lt_iff_lt_mul hq).mpr hineq
  let R := (p*p/(p+g)).primesLE
  let C := (p.primesLE).filter (fun l => p-H ≤ l)
  have hRS : R ⊆ p.primesLE := by
    intro l hl
    have h := Nat.mem_primesLE.mp hl
    exact Nat.mem_primesLE.mpr ⟨by omega,h.2⟩
  have hCS : C ⊆ p.primesLE := Finset.filter_subset _ _
  have hdis : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro l hl hr
    have h := (Nat.mem_primesLE.mp hl).1
    have H := (Finset.mem_filter.mp hr).2
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hRS hCS)
  rw [Finset.card_union_of_disjoint hdis,Nat.primesLE_card_eq_primeCounting] at hcard
  have hr : R.card = (p*p/(p+g)).primeCounting := Nat.primesLE_card_eq_primeCounting _
  change m ≤ C.card at hm
  have hpCard : p.primesLE.card = p.primeCounting := Nat.primesLE_card_eq_primeCounting _
  omega

/-- Unboundedness of 2π(√x)-f(π(x)+1,x) already along prime squares. -/
theorem companion (published : PrimeCluster)
    (growth : ∃ N : ℕ, ∀ p ≥ N, 4*p.primeCounting < (p*p).primeCounting+1) :
    ∀ m X : ℕ, ∃ p : ℕ, X ≤ p*p ∧ Nat.Prime p ∧
      m+f ((p*p).primeCounting+1) (p*p) ≤ 2*p.primeCounting := by
  intro m X
  obtain ⟨H,g,hHg,cluster⟩ := published m
  obtain ⟨N,hN⟩ := growth
  obtain ⟨p,hp,hpp,hpq,hnext,hm⟩ := cluster (N+X+H*g+H+1)
  have hpq' : p < p+g := by omega
  have hbig := hN p (by omega)
  have hf := square_f_bound hpp hpq hpq' hnext hbig
  have hdef := cluster_deficit hHg (by omega : H*g+H+1 ≤ p) hm
  refine ⟨p,?_,hpp,by omega⟩
  have hpX : X ≤ p := by omega
  exact hpX.trans (by nlinarith [hpp.pos])

open Filter Asymptotics
open scoped Topology

theorem eventually_primeCounting_square : ∀ᶠ p : ℕ in atTop,
    4 * p.primeCounting < (p*p).primeCounting + 1 := by
  have he := Nat.isEquivalent_primeCounting.isLittleO.bound (c := (1/2 : ℝ)) (by norm_num)
  have hc : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun p : ℕ => ((p*p : ℕ) : ℝ)) atTop atTop := by
    simpa [Function.comp_def, pow_two, Nat.cast_mul] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hc
  filter_upwards [hc.eventually he, hs.eventually he, eventually_gt_atTop (32 : ℕ)] with p hp hpp hp32
  have hpR : (32 : ℝ) < p := by exact_mod_cast hp32
  have hpos : (0 : ℝ) < p := by linarith
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  simp only [Pi.sub_apply, Real.norm_eq_abs, Nat.floor_natCast] at hp hpp
  rw [Nat.cast_mul, Real.log_mul hpos.ne' hpos.ne'] at hpp
  rw [abs_of_nonneg (by positivity : 0 ≤ (p:ℝ) / Real.log (p:ℝ)), abs_le] at hp
  rw [abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)*(p:ℝ)/(Real.log (p:ℝ)+Real.log (p:ℝ))), abs_le] at hpp
  have hup : (p.primeCounting : ℝ) * Real.log (p:ℝ) ≤ (3/2:ℝ)*p := by
    apply (le_div_iff₀ hlog).mp
    calc
      (p.primeCounting : ℝ) ≤ (p:ℝ)/Real.log (p:ℝ) + (1/2:ℝ)*((p:ℝ)/Real.log (p:ℝ)) := by linarith [hp.2]
      _ = ((3/2:ℝ)*p)/Real.log (p:ℝ) := by ring
  have hlo : (p:ℝ)*(p:ℝ)/4 ≤ ((p*p).primeCounting : ℝ) * Real.log (p:ℝ) := by
    apply (div_le_iff₀ hlog).mp
    calc
      (p:ℝ)*(p:ℝ)/4/Real.log (p:ℝ) = (1/2:ℝ)*((p:ℝ)*(p:ℝ)/(Real.log (p:ℝ)+Real.log (p:ℝ))) := by field_simp [hlog.ne']; ring
      _ ≤ ((p*p).primeCounting : ℝ) := by linarith [hpp.1]
  have hstrict : (4*(p.primeCounting:ℝ))*Real.log (p:ℝ) < ((p*p).primeCounting:ℝ)*Real.log (p:ℝ) := by
    nlinarith [mul_pos (show (0:ℝ)<p by linarith) (show (0:ℝ)<p-24 by linarith)]
  have hreal := lt_of_mul_lt_mul_right hstrict hlog.le
  have hnat : 4*p.primeCounting < (p*p).primeCounting := by exact_mod_cast hreal
  omega


/-- The witness is literally a set of r+1 members whose collective prime
factors are at most r, with no restriction on auxiliary primes needed. -/
theorem witness_iff_union (A : Finset ℕ) (r : ℕ) :
    Witness A r ↔ ∃ B : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧
      (B.biUnion Nat.primeFactors).card ≤ r := by
  constructor
  · rintro ⟨B,E,hB,hBc,hE,h⟩
    refine ⟨B,hB,hBc,?_⟩
    exact (Finset.card_le_card (show B.biUnion Nat.primeFactors ⊆ E by
      intro l hl
      obtain ⟨n,hn,hl'⟩ := Finset.mem_biUnion.mp hl
      exact h n hn hl')).trans hE
  · rintro ⟨B,hB,hBc,hE⟩
    exact ⟨B,B.biUnion Nat.primeFactors,hB,hBc,hE,fun n hn l hl =>
      Finset.mem_biUnion.mpr ⟨n,hn,hl⟩⟩

theorem witness_iff_prime_cover (A : Finset ℕ) (r : ℕ) :
    Witness A r ↔ ∃ B E : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧ E.card ≤ r ∧
      (∀ l ∈ E, Nat.Prime l) ∧ (∀ n ∈ B, n.primeFactors ⊆ E) := by
  constructor
  · rintro ⟨B,E,hB,hBc,hE,h⟩
    refine ⟨B,E.filter Nat.Prime,hB,hBc,(Finset.card_filter_le _ _).trans hE,?_,?_⟩
    · exact fun l hl => (Finset.mem_filter.mp hl).2
    · intro n hn l hl
      exact Finset.mem_filter.mpr ⟨h n hn hl,Nat.prime_of_mem_primeFactors hl⟩
  · rintro ⟨B,E,hB,hBc,hE,_,h⟩
    exact ⟨B,E,hB,hBc,hE,h⟩

/-- At the specific source cardinality, the least universal r exists. -/
theorem universal_at_prime_count (x : ℕ) :
    Universal (x.primeCounting+1) x x.primeCounting := by
  intro A hA hAc
  refine ⟨A,x.primesLE,Finset.Subset.rfl,hAc,by simp [Nat.primesLE_card_eq_primeCounting],?_⟩
  intro n hn l hl
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (hA n hn).1 (Nat.dvd_of_mem_primeFactors hl)).trans
    (hA n hn).2,Nat.prime_of_mem_primeFactors hl⟩

theorem f_attains (x : ℕ) :
    Universal (x.primeCounting+1) x (f (x.primeCounting+1) x) :=
  Nat.sInf_mem (s := {r | Universal (x.primeCounting+1) x r})
    ⟨x.primeCounting,universal_at_prime_count x⟩

/-- Pomerance's original formulation excludes 1. -/
def OriginalUniversal (n x r : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ a ∈ A, 1 < a ∧ a ≤ x) → A.card = n →
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = r+1 ∧ (B.biUnion Nat.primeFactors).card ≤ r

noncomputable def originalF (n x : ℕ) : ℕ := sInf {r | OriginalUniversal n x r}

theorem original_of_universal {n x r : ℕ} (h : Universal n x r) :
    OriginalUniversal n x r := by
  intro A hA hAc
  exact (witness_iff_union A r).mp (h A (fun a ha => ⟨by have := (hA a ha).1; omega,(hA a ha).2⟩) hAc)

theorem originalF_attains (x : ℕ) :
    OriginalUniversal (x.primeCounting+1) x (originalF (x.primeCounting+1) x) :=
  Nat.sInf_mem (s := {r | OriginalUniversal (x.primeCounting+1) x r})
    ⟨x.primeCounting,original_of_universal (universal_at_prime_count x)⟩

theorem originalF_le_f (x : ℕ) :
    originalF (x.primeCounting+1) x ≤ f (x.primeCounting+1) x :=
  Nat.sInf_le (original_of_universal (f_attains x))

/-- The actual prime-counting conjecture, with square-root cutoff, for
Pomerance's original f on integers strictly greater than 1. The sole
external premise is the explicitly stated published prime-cluster theorem. -/
theorem original_companion (published : PrimeCluster) :
    ∀ m X : ℕ, ∃ x : ℕ, X ≤ x ∧
      m+originalF (x.primeCounting+1) x ≤ 2*x.sqrt.primeCounting := by
  intro m X
  obtain ⟨p,hp,_,hdef⟩ := companion published (Filter.eventually_atTop.mp eventually_primeCounting_square) m X
  refine ⟨p*p,hp,?_⟩
  have H := originalF_le_f (p*p)
  rw [Nat.sqrt_eq]
  omega

end Pomerance
