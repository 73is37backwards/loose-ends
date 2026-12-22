module

public import problems.zelinsky_anti_tau.lean.ZelinskyAnti
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic

@[expose] public section

namespace Zelinsky

open Finset
open scoped BigOperators

def oddSet (n : ℕ) := ((Icc 1 n).filter (fun k => k%2=1))
def badSet (n i : ℕ) := (oddSet n).filter (fun k => (2*i+3)^2 ∣ k)

theorem oddCount (n : ℕ) : (oddSet n).card=(n+1)/2 := by
  let f : ℕ → ℕ := fun i=>2*i+1
  have he : oddSet n=(range ((n+1)/2)).image f := by
    ext k
    simp only [oddSet,mem_filter,mem_Icc,mem_image,mem_range,f]
    constructor
    · rintro ⟨⟨h0,h1⟩,h2⟩
      exact ⟨k/2,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,card_image_of_injective _ (fun x y h => by dsimp [f] at h; omega),card_range]

theorem odd_bad_cover (n : ℕ) :
    oddSet n ⊆ ((Icc 1 n).filter (fun k => k.Coprime (tau k))) ∪
      (range n.sqrt).biUnion (badSet n) := by
  intro k hk
  simp only [oddSet,mem_filter,mem_Icc] at hk
  rcases hk with ⟨⟨hk0,hkn⟩,hodd⟩
  apply mem_union.mpr
  by_cases hs : Squarefree k
  · left
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0,hkn⟩,odd_squarefree_anti _ (by omega)
      ⟨k/2,by omega⟩ hs⟩
  · right
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hpd⟩ := hs
    have hpn : p≤n.sqrt := Nat.le_sqrt.mpr (le_trans (Nat.le_of_dvd (by omega) hpd) hkn)
    have hpo : p%2=1 := by
      by_contra! h
      have hh : 2∣p := by omega
      have hd : 2∣k := dvd_trans hh (dvd_trans (dvd_mul_left _ _) hpd)
      omega
    let i := p/2-1
    have hpi : p=2*i+3 := by have := hp.two_le; dsimp [i]; omega
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),
      mem_filter.mpr ⟨by simp [oddSet,hk0,hkn,hodd],by rw [←hpi,pow_two]; exact hpd⟩⟩

theorem bad_card_nat (n i : ℕ) :
    (badSet n i).card ≤ (n/((2*i+3)^2)+1)/2 := by
  let d := (2*i+3)^2
  have hd : 0<d := by dsimp [d]; positivity
  have hdo : d%2=1 := by simp [d,pow_two,Nat.mul_mod]
  rw [←oddCount (n/d)]
  apply card_le_card_of_injOn (fun k : ℕ => k/d)
  · intro k hk
    change k ∈ badSet n i at hk
    change k/d ∈ oddSet (n/d)
    simp only [badSet,oddSet,mem_filter,mem_Icc] at hk ⊢
    obtain ⟨⟨⟨hk0,hkn⟩,hodd⟩,hdiv⟩ := hk
    have hdiv' : d∣k := hdiv
    have hmul := Nat.mul_div_cancel' hdiv'
    refine ⟨⟨?_,Nat.div_le_div_right hkn⟩,?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hk0 hdiv') hd
    · have hmod := congrArg (·%2) hmul
      rw [Nat.mul_mod,hdo,one_mul,Nat.mod_mod,hodd] at hmod
      exact hmod
  · intro k hk l hl hkl
    have hkd : d∣k := (mem_filter.mp hk).2
    have hld : d∣l := (mem_filter.mp hl).2
    calc
      k=d*(k/d) := (Nat.mul_div_cancel' hkd).symm
      _=d*(l/d) := congrArg (d*·) hkl
      _=l := Nat.mul_div_cancel' hld

end Zelinsky
