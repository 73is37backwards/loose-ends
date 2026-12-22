module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SerradillaLower

def gaps (h m : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((Finset.Icc 1 h).erase m) ∪ insert (2*h) (insert (2*h-m) B)

def valid (h m : ℕ) (B : Finset ℕ) : Prop :=
  0 < m ∧ 3*h < 4*m ∧ m < h ∧ ∀ b ∈ B, 13*h < 10*b ∧ 10*b < 14*h

theorem mem_gaps {h m n : ℕ} {B : Finset ℕ} :
  n ∈ gaps h m B ↔ (n ≠ m ∧ 1 ≤ n ∧ n ≤ h) ∨ n = 2*h ∨ n = 2*h-m ∨ n ∈ B := by
  simp only [gaps, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]

theorem zero_not_gap {h m : ℕ} {B : Finset ℕ} (H : valid h m B) :
    0 ∉ gaps h m B := by
  rcases H with ⟨hm, hm1, hm2, hB⟩
  rw [mem_gaps]
  intro hc
  rcases hc with hc|hc|hc|hc
  · omega
  · omega
  · omega
  · have := hB 0 hc; omega

theorem additive_complement {h m : ℕ} {B : Finset ℕ} (H : valid h m B)
    {x y : ℕ} (hx : x ∉ gaps h m B) (hy : y ∉ gaps h m B) :
    x+y ∉ gaps h m B := by
  rcases H with ⟨hm, hm1, hm2, hB⟩
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  rw [mem_gaps] at hx hy ⊢
  have hx' : x=m ∨ h<x := by by_contra hn; exact hx (Or.inl (by omega))
  have hy' : y=m ∨ h<y := by by_contra hn; exact hy (Or.inl (by omega))
  intro hs
  have hxy : x+y ≤ 2*h := by
    rcases hs with hs | hs | hs | hs
    · omega
    · omega
    · omega
    · have := hB _ hs; omega
  have hxyneq : x+y ≠ 2*h := by
    rcases hx' with hxm | hxlt <;> rcases hy' with hym | hylt
    · omega
    · intro he; exact hy (Or.inr (Or.inr (Or.inl (by omega))))
    · intro he; exact hx (Or.inr (Or.inr (Or.inl (by omega))))
    · omega
  have hsum : 3*h < 2*(x+y) := by rcases hx' with hxm | hxlt <;> rcases hy' with hym | hylt <;> omega
  rcases hs with hs | hs | hs | hs
  · omega
  · exact hxyneq hs
  · omega
  · have := hB _ hs; omega

theorem high_card {h m : ℕ} {B : Finset ℕ} (H : valid h m B) :
    (insert (2*h) (insert (2*h-m) B)).card = B.card+2 := by
  rcases H with ⟨hm, hm1, hm2, hB⟩
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · intro hc; have := hB _ hc; omega
  · simp only [Finset.mem_insert]; intro hc; rcases hc with hc|hc
    · omega
    · have := hB _ hc; omega

theorem genus {h m : ℕ} {B : Finset ℕ} (H : valid h m B) :
    (gaps h m B).card = h-1 + (B.card+2) := by
  have hh := high_card H
  rcases H with ⟨hm, hm1, hm2, hB⟩
  rw [gaps, Finset.card_union_of_disjoint, hh, Finset.card_erase_of_mem]
  · rw [Nat.card_Icc]; omega
  · simp [Finset.mem_Icc]; omega
  · refine Finset.disjoint_left.mpr ?_
    intro n hn hhigh
    simp only [Finset.mem_erase, Finset.mem_Icc] at hn
    simp only [Finset.mem_insert] at hhigh
    rcases hhigh with he|he|he
    · omega
    · omega
    · have := hB _ he; omega

theorem recover_m {h m : ℕ} {B : Finset ℕ} (H : valid h m B) {n : ℕ} (hn : 1 ≤ n ∧ n ≤ h) :
    n ∉ gaps h m B ↔ n=m := by
  rcases H with ⟨hm, hm1, hm2, hB⟩
  rw [mem_gaps]
  constructor
  · intro hnot; by_contra hc; exact hnot (Or.inl ⟨hc, hn⟩)
  · intro he hc; rcases hc with hc|hc|hc|hc
    · omega
    · omega
    · omega
    · have := hB _ hc; omega

theorem recover_B {h m : ℕ} {B : Finset ℕ} (H : valid h m B) {n : ℕ}
    (hn : 13*h < 10*n ∧ 10*n < 14*h) : n ∈ gaps h m B ↔ n ∈ B := by
  rcases H with ⟨hm,hm1,hm2,hB⟩
  rw [mem_gaps]
  constructor
  · intro hc; rcases hc with hc|hc|hc|hc
    · omega
    · omega
    · omega
    · exact hc
  · exact fun hb => Or.inr (Or.inr (Or.inr hb))

theorem family_injective {h m m' : ℕ} {B B' : Finset ℕ} (H : valid h m B)
    (H' : valid h m' B') (heq : gaps h m B = gaps h m' B') : m=m' ∧ B=B' := by
  have hm := (recover_m H (n:=m) (by obtain ⟨hm,_,hm',_⟩ := H; omega)).mpr rfl
  rw [heq] at hm
  have hmm' := (recover_m H' (n:=m) (by obtain ⟨hm,_,hm',_⟩ := H; omega)).mp hm
  refine ⟨hmm', Finset.ext fun n => ?_⟩
  constructor
  · intro hn; have hband := H.2.2.2 n hn
    have := (recover_B H hband).mpr hn
    rw [heq] at this
    exact (recover_B H' hband).mp this
  · intro hn; have hband := H'.2.2.2 n hn
    have := (recover_B H' hband).mpr hn
    rw [← heq] at this
    exact (recover_B H hband).mp this

theorem typeA {h m : ℕ} {B : Finset ℕ} (H : valid h m B) :
    h ∈ gaps h m B ∧ 2*h ∈ gaps h m B ∧
    ((gaps h m B).filter (h < ·)).card = B.card+2 ∧
    ∀ x ∈ gaps h m B, x ≤ 2*h := by
  have hh := high_card H
  rcases H with ⟨hm,hm1,hm2,hB⟩
  refine ⟨mem_gaps.mpr (Or.inl (by omega)), mem_gaps.mpr (Or.inr (Or.inl rfl)), ?_, ?_⟩
  · rw [show (gaps h m B).filter (h < ·) = insert (2*h) (insert (2*h-m) B) by
      ext x
      simp only [Finset.mem_filter, mem_gaps, Finset.mem_insert]
      constructor
      · rintro ⟨hc,hx⟩
        rcases hc with hc|hc|hc|hc
        · omega
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
      · intro hc; rcases hc with hc|hc|hc
        · exact ⟨Or.inr (Or.inl hc), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inl hc)), by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hc)), by have := hB _ hc; omega⟩]
    exact hh
  · intro x hx; rw [mem_gaps] at hx; rcases hx with hx|hx|hx|hx <;> first | omega | (have := hB _ hx; omega)

def multiplicities (h : ℕ) : Finset ℕ := Finset.Icc (3*h/4+1) (h-1)
def band (h : ℕ) : Finset ℕ := Finset.Icc (13*h/10+1) ((14*h-1)/10)
def parameters (h d : ℕ) : Finset (ℕ × Finset ℕ) := (multiplicities h) ×ˢ ((band h).powersetCard d)
def family (h d : ℕ) : Finset (Finset ℕ) := (parameters h d).image (fun p => gaps h p.1 p.2)

theorem param_valid {h d : ℕ} {p : ℕ × Finset ℕ} (hp : p ∈ parameters h d) :
    valid h p.1 p.2 ∧ p.2.card = d := by
  simp only [parameters, Finset.mem_product, Finset.mem_powersetCard, multiplicities,
    Finset.mem_Icc] at hp
  rcases hp with ⟨⟨hm1,hm2⟩,hB,hcard⟩
  have hh : 0 < h := by omega
  refine ⟨⟨by omega, by omega, by omega, ?_⟩, hcard⟩
  intro b hb
  have hband := hB hb
  simp only [band, Finset.mem_Icc] at hband
  omega

theorem family_card (h d : ℕ) : (family h d).card =
    (multiplicities h).card * (band h).card.choose d := by
  rw [family, Finset.card_image_of_injOn, parameters, Finset.card_product, Finset.card_powersetCard]
  intro p hp q hq heq
  have H := (param_valid hp).1
  have H' := (param_valid hq).1
  exact Prod.ext (family_injective H H' heq).1 (family_injective H H' heq).2

theorem family_good {h d : ℕ} (G : Finset ℕ) (hG : G ∈ family h d) :
    0 ∉ G ∧ (∀ x y, x ∉ G → y ∉ G → x+y ∉ G) ∧
    G.card = h+d+1 ∧ h ∈ G ∧ 2*h ∈ G ∧ (G.filter (h < ·)).card = d+2 ∧
    (∀ x ∈ G, x ≤ 2*h) ∧ (∃ m, 0 < m ∧ m < h ∧ m ∉ G ∧ ∀ x, 0<x → x<m → x∈G) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hG
  obtain ⟨H,hd⟩ := param_valid hp
  obtain ⟨hh,hF,hhigh,hmax⟩ := typeA H
  have hgenus := genus H
  rcases H with ⟨hm,hm1,hm2,hB⟩
  have H : valid h p.1 p.2 := ⟨hm,hm1,hm2,hB⟩
  refine ⟨zero_not_gap H, fun x y hx hy => additive_complement H hx hy, by omega, hh,hF, by omega,hmax, p.1, hm, hm2, ?_, ?_⟩
  · exact (recover_m H (by omega)).2 rfl
  · intro x hx hxm; exact mem_gaps.mpr (Or.inl (by omega))

theorem family_growth (h d : ℕ) (hh : 40*(d+1) ≤ h) :
    (h : ℝ)^(d+1) / (8 * 20^d * d.factorial) ≤ ((family h d).card : ℝ) := by
  rw [family_card, Nat.cast_mul]
  have hm : h ≤ 8*(multiplicities h).card := by simp [multiplicities]; omega
  have hb : h ≤ 20*((band h).card + 1 - d) := by simp [band]; omega
  have hm' : (h : ℝ)/8 ≤ ((multiplicities h).card : ℝ) := by
    have H : (h : ℝ) ≤ 8 * ((multiplicities h).card : ℝ) := by exact_mod_cast hm
    linarith
  have hb' : (h : ℝ)/20 ≤ ((↑((band h).card + 1 - d)) : ℝ) := by
    have H : (h : ℝ) ≤ 20 * ((↑((band h).card + 1 - d)) : ℝ) := by exact_mod_cast hb
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (h : ℝ)/20) hb' d
  have hc : ((h : ℝ)/20)^d / d.factorial ≤ (((band h).card.choose d) : ℝ) :=
    (div_le_div_of_nonneg_right hpow (by positivity)).trans (Nat.pow_le_choose d (band h).card)
  calc
    (h : ℝ)^(d+1) / (8 * 20^d * d.factorial) = (h / 8 : ℝ) * ((h / 20 : ℝ)^d / d.factorial) := by
      rw [pow_succ, div_pow]; ring
    _ ≤ _ := mul_le_mul hm' hc (by positivity) (by positivity)

end SerradillaLower
