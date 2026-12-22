module

public import problems.rainbow_ap_supersaturation.lean.Slice

@[expose] public section

open Finset
namespace RainbowAmplification
def isRainbow (c : ℕ → Fin 3) (a d : ℕ) : Prop :=
  c a ≠ c (a+d) ∧ c a ≠ c (a+2*d) ∧ c (a+d) ≠ c (a+2*d)

def finiteRainbowTheorem : Prop :=
  ∀ (n : ℕ) (c : ℕ → Fin 3),
    (∀ col : Fin 3, n+4 < 6*((range n).filter fun i => c i=col).card) →
    ∃ a d : ℕ, 0<d ∧ a+2*d<n ∧ isRainbow c a d

instance (c : ℕ → Fin 3) (a d : ℕ) : Decidable (isRainbow c a d) := by
  unfold isRainbow
  infer_instance

def rainbows (t M : ℕ) (c : ℕ → Fin 3) : Finset (ℕ×ℕ) :=
  ((Ico t M)×ˢ(range (M-t))).filter fun z =>
    0<z.2 ∧ z.1+2*z.2<M ∧ isRainbow c z.1 z.2

def colorSet (t M : ℕ) (c : ℕ → Fin 3) (i : Fin 3) : Finset ℕ :=
  (Ico t M).filter fun x => c x=i

def good (t M n p : ℕ) (c : ℕ → Fin 3) : Finset ℕ :=
  (range p).filter fun r => ∀ i : Fin 3, 3*n ≤ 4*p*cnt (colorSet t M c i) p r

def bad (t M n p : ℕ) (c : ℕ → Fin 3) (i : Fin 3) : Finset ℕ :=
  (range p).filter fun r => 4*p*cnt (colorSet t M c i) p r < 3*n

lemma rainbow_from_good (H : finiteRainbowTheorem) (t M n p r : ℕ)
    (c : ℕ → Fin 3) (hM : M=t+3*n) (hp : 0<p)
    (hpN : 10*p<3*n) (hr : r∈good t M n p c) :
    ∃ z ∈ rainbows t M c, p∣z.2 ∧ z.1%p=r := by
  obtain ⟨hr',hg⟩ := mem_filter.mp hr
  have hrp := mem_range.mp hr'
  have htM : t+p≤M := by omega
  let c' := fun i => c (origin t p r+p*i)
  have hc' : ∀ col, sliceLen t M p r + 4 <
      6*((range (sliceLen t M p r)).filter fun i => c' i=col).card := by
    intro col
    have hh := slice_count t M p r hp hrp htM c col
    change cnt (colorSet t M c col) p r = _ at hh
    rw [←hh]
    have hlen := sliceLen_bound t M p r hp hrp htM
    rw [show M-t=3*n by omega] at hlen
    have hhg := hg col
    rw [Nat.mul_assoc] at hhg
    have hp' : p*(sliceLen t M p r+4) < p*(6*cnt (colorSet t M c col) p r) := by
      rw [Nat.mul_add,←Nat.mul_assoc]
      have h1 : p*6*cnt (colorSet t M c col) p r=6*(p*cnt (colorSet t M c col) p r) := by ring
      rw [h1]
      omega
    exact Nat.lt_of_mul_lt_mul_left hp'
  obtain ⟨a,d,hd,had,hrain⟩ := H (sliceLen t M p r) c' hc'
  have ha := origin_mem t M p r hp hrp htM a (by omega)
  have ha2 := origin_mem t M p r hp hrp htM (a+2*d) had
  let z : ℕ×ℕ := (origin t p r+p*a,p*d)
  have he : z.1+2*z.2=origin t p r+p*(a+2*d) := by dsimp [z]; ring
  have he' : z.1+z.2=origin t p r+p*(a+d) := by dsimp [z]; ring
  have hzlo : t≤z.1 := (mem_Ico.mp ha).1
  have hzhi : z.1+2*z.2<M := by rw [he]; exact (mem_Ico.mp ha2).2
  have hzpos : 0<z.2 := Nat.mul_pos hp hd
  refine ⟨z,?_,⟨d,rfl⟩,origin_mod t p r hp hrp a⟩
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩,hzpos,hzhi,?_⟩
  unfold isRainbow at hrain ⊢
  rw [he,he']
  exact hrain

lemma good_inject_rainbows (H : finiteRainbowTheorem) (s : Finset ℕ) (t M n : ℕ)
    (c : ℕ → Fin 3) (hM : M=t+3*n)
    (hs : ∀ p∈s, p.Prime ∧ 10*p<3*n)
    (hpq : ∀ p∈s, ∀ q∈s, p≠q → 3*n<p*q) :
    ∑ p ∈ s, (good t M n p c).card ≤ (rainbows t M c).card := by
  classical
  let S := s.sigma (fun p => good t M n p c)
  have hex (z : Σ p : ℕ, ℕ) (hz : z∈S) :
      ∃ w ∈ rainbows t M c, z.1∣w.2 ∧ w.1%z.1=z.2 := by
    obtain ⟨hp,hr⟩ := mem_sigma.mp hz
    exact rainbow_from_good H t M n z.1 z.2 c hM (hs z.1 hp).1.pos (hs z.1 hp).2 hr
  let F := fun (z : S) => Classical.choose (hex z.val z.property)
  have hF (z : S) : F z∈rainbows t M c ∧ z.val.1∣(F z).2 ∧ (F z).1%z.val.1=z.val.2 :=
    Classical.choose_spec (hex z.val z.property)
  have hinj : Function.Injective F := by
    intro z w he
    have h1 := hF z
    have h2 := hF w
    have zp := (mem_sigma.mp z.property).1
    have wp := (mem_sigma.mp w.property).1
    have hmod : z.val.1=w.val.1 := by
      by_contra hn
      have hcop : z.val.1.Coprime w.val.1 := (hs z.val.1 zp).1.coprime_iff_not_dvd.mpr
        (fun hh => hn ((Nat.dvd_prime_two_le (hs w.val.1 wp).1 (hs z.val.1 zp).1.two_le).mp hh))
      have hdiv : z.val.1*w.val.1∣(F z).2 := hcop.mul_dvd_of_dvd_of_dvd
        h1.2.1 (by simpa only [he] using h2.2.1)
      have hd := (mem_filter.mp h1.1).2
      have hle := Nat.le_of_dvd hd.1 hdiv
      have hlt := hpq z.val.1 zp w.val.1 wp hn
      have ha := (mem_product.mp (mem_filter.mp h1.1).1).1
      have ha' := (mem_Ico.mp ha).1
      omega
    have hres : z.val.2=w.val.2 := by rw [←h1.2.2,←h2.2.2,he,hmod]
    apply Subtype.ext
    cases z with | mk za hz =>
      cases w with | mk wb hw =>
        cases za with | mk p r =>
          cases wb with | mk q s =>
            simp at hmod hres
            subst q
            subst s
            rfl
  have hh : Fintype.card S ≤ Fintype.card (rainbows t M c) :=
    Fintype.card_le_of_injective (fun z : S => (⟨F z,(hF z).1⟩ : rainbows t M c))
      (fun z w hh => hinj (congrArg Subtype.val hh))
  simpa [S,card_sigma] using hh

lemma good_bad_card (t M n p : ℕ) (c : ℕ → Fin 3) :
    p≤(good t M n p c).card+∑ i : Fin 3, (bad t M n p c i).card := by
  classical
  let b := (range p).filter fun r => ¬(∀ i : Fin 3, 3*n≤4*p*cnt (colorSet t M c i) p r)
  have he : (good t M n p c).card+b.card=p := by
    simpa [good,b] using (card_filter_add_card_filter_not (s:=range p)
      (fun r => ∀ i : Fin 3, 3*n≤4*p*cnt (colorSet t M c i) p r))
  have hs : b⊆univ.biUnion (bad t M n p c) := by
    intro r hr
    obtain ⟨hrp,hh⟩ := mem_filter.mp hr
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hrp,hi⟩⟩
  have hbc : b.card≤∑ i : Fin 3,(bad t M n p c i).card :=
    (card_le_card hs).trans card_biUnion_le
  omega

end RainbowAmplification
