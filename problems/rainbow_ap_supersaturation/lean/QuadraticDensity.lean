module

public import problems.rainbow_ap_supersaturation.lean.QuadraticSieve
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

namespace RainbowAmplification
open Finset
def smallPrimes (m : ℕ) : Finset ℕ := (range (2*m+2)).filter Nat.Prime
def roughPeriod (m : ℕ) : ℕ := ∏ p ∈ smallPrimes m, p
lemma smallPrimes_mem (m p : ℕ) : p∈smallPrimes m ↔ p<2*m+2 ∧ p.Prime := by
  simp [smallPrimes]
lemma roughPeriod_pos (m : ℕ) : 0<roughPeriod m :=
  prod_pos fun p hp => (smallPrimes_mem m p |>.mp hp).2.pos
lemma roughPeriod_rough (m p : ℕ) (h : (roughPeriod m).Coprime p) :
    rough (2*m+2) p := by
  intro d hdp hd
  by_contra! hlt
  have hp := Nat.minFac_prime (show d≠1 by omega)
  have hdvd := Nat.minFac_dvd d
  have hle := Nat.minFac_le_of_dvd (show 2≤d by omega) (dvd_refl d)
  have hmem : d.minFac∈smallPrimes m :=
    (smallPrimes_mem m d.minFac).mpr ⟨by omega,hp⟩
  have hdiv : d.minFac∣roughPeriod m := dvd_prod_of_mem id hmem
  have hdiv' := hdvd.trans hdp
  have hh : d.minFac∣Nat.gcd (roughPeriod m) p := Nat.dvd_gcd hdiv hdiv'
  rw [h] at hh
  exact hp.not_dvd_one hh

noncomputable def f (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
lemma f_nonneg (p : ℕ) (hp : 0<p) : 0≤f p := by
  unfold f
  have hh : (1:ℝ)≤p := by exact_mod_cast hp
  have h := inv_le_one_of_one_le₀ hh
  linarith
lemma f_le_one (p : ℕ) : f p≤1 := by
  unfold f
  have : 0≤(p:ℝ)⁻¹ := by positivity
  linarith

lemma odd_prod_lower (m : ℕ) :
    (1:ℝ)/(2*(m:ℝ)+1) ≤ (∏ k ∈ range m, f (2*k+3))^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,mul_pow]
    push_cast
    have hm : 0≤(m:ℝ) := by positivity
    have hf : (2*(m:ℝ)+1)/(2*(m:ℝ)+3) ≤ f (2*m+3)^2 := by
      unfold f
      push_cast
      field_simp
      nlinarith
    calc
      _ = (1/(2*(m:ℝ)+1))*((2*(m:ℝ)+1)/(2*(m:ℝ)+3)) := by field_simp; ring
      _ ≤ _ := mul_le_mul ih hf (by positivity) (by positivity)

lemma prime_prod_lower (m : ℕ) :
    (1:ℝ)/(4*(2*(m:ℝ)+1)) ≤ (∏ p ∈ smallPrimes m, f p)^2 := by
  let S := (range m).image fun k => 2*k+3
  have hS (p : ℕ) (hp : p∈S) : 0<p ∧ p≠2 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    omega
  have hsubset : smallPrimes m⊆insert 2 S := by
    intro p hp
    obtain ⟨hlt,hp'⟩ := (smallPrimes_mem m p).mp hp
    rcases hp'.eq_two_or_odd with rfl| hodd
    · simp
    · apply mem_insert_of_mem
      have hp2 := hp'.two_le
      exact mem_image.mpr ⟨(p-3)/2,mem_range.mpr (by omega),by omega⟩
  have hprod : ∏ p ∈ insert 2 S,f p ≤ ∏ p ∈ smallPrimes m,f p := by
    apply prod_le_prod_of_subset_of_le_one₀ hsubset
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact f_nonneg 2 (by decide)
      · exact f_nonneg p (hS p hp).1
    · intro p hp _
      exact f_le_one p
  have h2 : (2:ℕ)∉S := fun h => (hS 2 h).2 rfl
  rw [prod_insert h2,prod_image (by intro a ha b hb he; dsimp at he; omega)] at hprod
  have hpow := pow_le_pow_left₀ (show 0≤f 2*(∏ k ∈ range m,f (2*k+3)) by
    exact mul_nonneg (f_nonneg 2 (by decide)) (prod_nonneg fun k _ => f_nonneg _ (by omega))) hprod 2
  rw [mul_pow] at hpow
  have hf : f 2^2 = (1:ℝ)/4 := by norm_num [f]
  rw [hf] at hpow
  calc
    _ = (1/4)*(1/(2*(m:ℝ)+1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (odd_prod_lower m) (by positivity) |>.trans hpow

lemma density_lower_sq (m : ℕ) :
    (1:ℝ)/(4*(2*(m:ℝ)+1)) ≤ ((Nat.totient (roughPeriod m):ℝ)/roughPeriod m)^2 := by
  have he := Nat.totient_eq_mul_prod_factors (roughPeriod m)
  have hpf : (roughPeriod m).primeFactors=smallPrimes m :=
    Nat.primeFactors_prod fun p hp => (smallPrimes_mem m p |>.mp hp).2
  rw [hpf] at he
  have her : (Nat.totient (roughPeriod m):ℝ)= (roughPeriod m:ℝ)*∏ p ∈ smallPrimes m, f p := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) he
    push_cast at hh
    simpa [f] using hh
  rw [her,mul_div_cancel_left₀ _ (show (roughPeriod m:ℝ)≠0 by exact_mod_cast (roughPeriod_pos m).ne')]
  exact prime_prod_lower m

def roughModuli (m k : ℕ) : Finset ℕ :=
  let T:=roughPeriod m
  ((range k)×ˢ((range T).filter T.Coprime)).image fun z => k*T+z.1*T+z.2
lemma roughModuli_mem (m k p : ℕ) (hp : p∈roughModuli m k) :
    k*roughPeriod m≤p ∧ p<2*(k*roughPeriod m) ∧ rough (2*m+2) p := by
  let T:=roughPeriod m
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hbt,hc⟩ := mem_filter.mp hb
  have halt := mem_range.mp ha
  have hblt := mem_range.mp hbt
  have hmul := Nat.mul_le_mul_right T (show a+1≤k by omega)
  rw [Nat.add_mul,one_mul] at hmul
  change k*T≤k*T+a*T+b ∧ k*T+a*T+b<2*(k*T) ∧ _
  refine ⟨by omega,by omega,roughPeriod_rough m _ ?_⟩
  change T.Coprime (k*T+a*T+b)
  rw [show k*T+a*T+b=b+(k+a)*T by ring,Nat.coprime_add_mul_right_right]
  exact hc
lemma roughModuli_card (m k : ℕ) : (roughModuli m k).card=k*Nat.totient (roughPeriod m) := by
  unfold roughModuli
  dsimp only
  rw [card_image_of_injOn]
  · simp [Nat.totient_eq_card_coprime]
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have hb := mem_range.mp (mem_filter.mp (mem_product.mp hab).2).1
    have hd := mem_range.mp (mem_filter.mp (mem_product.mp hcd).2).1
    have hT := roughPeriod_pos m
    dsimp at he
    have he' : b+(k+a)*roughPeriod m = d+(k+c)*roughPeriod m := by
      convert he using 1 <;> ring
    have hmod := congrArg (· % roughPeriod m) he'
    simp [Nat.add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at hmod
    have hmul : (k+a)*roughPeriod m=(k+c)*roughPeriod m := by omega
    have hidx := Nat.eq_of_mul_eq_mul_right hT hmul
    exact Prod.ext (by omega) hmod
end RainbowAmplification
