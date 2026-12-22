module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section


open Finset
open scoped BigOperators
namespace NathansonComparison

def linFun {h : ℕ} {R : Type*} [Ring R] (u : Fin h → ℤ) (x : Fin h → R) : R :=
  ∑ i,(u i : R)*x i

noncomputable def linImage {h : ℕ} {R : Type*} [Ring R] (u : Fin h → ℤ)
    (A : Finset R) : Finset R := by
  classical
  exact (Fintype.piFinset (fun _ : Fin h => A)).image (linFun u)

@[simp] theorem mem_linImage {h : ℕ} {R : Type*} [Ring R] (u : Fin h → ℤ)
    (A : Finset R) (z : R) :
    z ∈ linImage u A ↔ ∃ x : Fin h → R, (∀ i,x i∈A) ∧ linFun u x=z := by
  classical
  simp [linImage,Fintype.mem_piFinset]

theorem linFun_map {h : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (u : Fin h→ℤ) (x : Fin h→R) :
    φ (linFun u x) = linFun u (fun i => φ (x i)) := by
  simp only [linFun,map_sum,map_mul,map_intCast]

theorem linImage_image {h : ℕ} {R S : Type*} [Ring R] [Ring S] [DecidableEq S]
    (φ : R →+* S) (u : Fin h→ℤ) (A : Finset R) :
    linImage u (A.image φ) = (linImage u A).image φ := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hxz⟩:= (mem_linImage _ _ _).mp hz
    have hi : ∀ i, ∃ a : R, a∈A ∧ φ a=x i := fun i=>mem_image.mp (hx i)
    choose y hyA hyx using hi
    apply mem_image.mpr
    refine ⟨linFun u y,(mem_linImage _ _ _).mpr ⟨y,hyA,rfl⟩,?_⟩
    rw [linFun_map]
    simp_rw [hyx]
    exact hxz
  · intro hz
    obtain ⟨y,hy,hyz⟩:=mem_image.mp hz
    obtain ⟨x,hx,hxy⟩:=(mem_linImage _ _ _).mp hy
    refine (mem_linImage _ _ _).mpr ⟨fun i=>φ (x i),fun i=>mem_image.mpr ⟨x i,hx i,rfl⟩,?_⟩
    rw [←linFun_map,hxy,hyz]

theorem linImage_map_equiv {h : ℕ} {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (u : Fin h→ℤ) (A : Finset R) :
    linImage u (A.map e.toEquiv.toEmbedding) = (linImage u A).map e.toEquiv.toEmbedding := by
  classical
  simp only [map_eq_image]
  exact linImage_image e.toRingHom u A

theorem linFun_prod {h : ℕ} {R S : Type*} [Ring R] [Ring S]
    (u : Fin h→ℤ) (x : Fin h→R×S) :
    linFun u x = (linFun u (fun i=>(x i).1),linFun u (fun i=>(x i).2)) := by
  apply Prod.ext
  · exact linFun_map (RingHom.fst R S) u x
  · exact linFun_map (RingHom.snd R S) u x

theorem linImage_product {h : ℕ} {R S : Type*} [Ring R] [Ring S]
    (u : Fin h→ℤ) (A : Finset R) (B : Finset S) :
    linImage u (A ×ˢ B) = (linImage u A) ×ˢ (linImage u B) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,hxz⟩:= (mem_linImage _ _ _).mp hz
    rw [linFun_prod] at hxz
    apply mem_product.mpr
    constructor
    · exact (mem_linImage _ _ _).mpr ⟨fun i=>(x i).1,
          fun i=>(mem_product.mp (hx i)).1,congrArg Prod.fst hxz⟩
    · exact (mem_linImage _ _ _).mpr ⟨fun i=>(x i).2,
          fun i=>(mem_product.mp (hx i)).2,congrArg Prod.snd hxz⟩
  · intro hz
    obtain ⟨h1,h2⟩:=mem_product.mp hz
    obtain ⟨x,hx,hxz⟩:=(mem_linImage _ _ _).mp h1
    obtain ⟨y,hy,hyz⟩:=(mem_linImage _ _ _).mp h2
    refine (mem_linImage _ _ _).mpr ⟨fun i=>(x i,y i),fun i=>mem_product.mpr ⟨hx i,hy i⟩,?_⟩
    rw [linFun_prod]
    exact Prod.ext hxz hyz

theorem crt_two {h m n : ℕ} (u w : Fin h→ℤ) (hmn : m.Coprime n)
    (A : Finset (ZMod m)) (B : Finset (ZMod n))
    (hA : ∀ y, y∈linImage u A) (hB : ∀ y, y∈linImage u B) :
    ∃ C : Finset (ZMod (m*n)),
      (∀ y,y∈linImage u C) ∧ (linImage w C).card=(linImage w A).card*(linImage w B).card := by
  classical
  let e := (ZMod.chineseRemainder hmn).symm
  let C := (A ×ˢ B).map e.toEquiv.toEmbedding
  refine ⟨C,?_,?_⟩
  · intro y
    change y∈linImage u ((A ×ˢ B).map e.toEquiv.toEmbedding)
    rw [linImage_map_equiv,linImage_product]
    apply mem_map.mpr
    exact ⟨e.symm y, mem_product.mpr ⟨hA _,hB _⟩,e.apply_symm_apply y⟩
  · change (linImage w ((A ×ˢ B).map e.toEquiv.toEmbedding)).card=_
    rw [linImage_map_equiv,linImage_product,card_map,card_product]

theorem combine_prime_witnesses {h : ℕ} (u w : Fin h→ℤ) (S : Finset ℕ)
    (hpr : ∀ p∈S,p.Prime)
    (hwitness : ∀ p∈S,∃ B : Finset (ZMod p),
       (∀ y,y∈linImage u B) ∧ (1 : ZMod p)∉linImage w B) :
    ∃ B : Finset (ZMod (∏ p∈S,p)),
      (∀ y,y∈linImage u B) ∧ (linImage w B).card ≤ ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    refine ⟨{0},?_,?_⟩
    · intro y
      apply (mem_linImage _ _ _).mpr
      exact ⟨fun _=>0,fun _=>mem_singleton_self _,Subsingleton.elim _ _⟩
    · exact Finset.card_le_one_of_subsingleton _
  | @insert p S hp ih =>
    have hpP := hpr p (mem_insert_self _ _)
    have hS : ∀ q∈S,q.Prime := fun q hq=>hpr q (mem_insert_of_mem hq)
    obtain ⟨A,hAu,hAw⟩:=ih hS (fun q hq=>hwitness q (mem_insert_of_mem hq))
    obtain ⟨B,hBu,hBw⟩:=hwitness p (mem_insert_self _ _)
    have hp0 : NeZero p := ⟨hpP.ne_zero⟩
    have hBcard : (linImage w B).card≤p-1 := by
      have hsub : linImage w B ⊆ (univ : Finset (ZMod p)).erase 1 := by
        intro z hz
        exact mem_erase.mpr ⟨fun hz1 => hBw (hz1 ▸ hz),mem_univ _⟩
      have hh := card_le_card hsub
      simpa [card_erase_of_mem (mem_univ (1:ZMod p)),ZMod.card] using hh
    have hcop : p.Coprime (∏ q∈S,q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpP (hS q hq)).mpr (by intro he;exact hp (he ▸ hq))
    obtain ⟨C,hCu,hCw⟩:=crt_two u w hcop B A hBu hAu
    rw [show (∏ q∈insert p S,q) = p*(∏ q∈S,q) from prod_insert hp,prod_insert hp]
    refine ⟨C,hCu,?_⟩
    rw [hCw]
    exact Nat.mul_le_mul hBcard hAw

#print axioms crt_two
#print axioms combine_prime_witnesses
end NathansonComparison
