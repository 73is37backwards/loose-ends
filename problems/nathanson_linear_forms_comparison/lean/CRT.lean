module

public import problems.nathanson_linear_forms_comparison.lean.CRTCore
public import problems.nathanson_linear_forms_comparison.lean.CRTPrime
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section


open Finset
open scoped BigOperators
namespace NathansonComparison

noncomputable def positiveLifts (N : ℕ) (B : Finset (ZMod N)) : Finset ℤ := by
  classical
  exact (Icc 1 (N:ℤ)).filter (fun z=> (z:ZMod N)∈B)

theorem positiveLifts_range (N : ℕ) (B : Finset (ZMod N)) (z : ℤ)
    (hz : z∈positiveLifts N B) : 1≤z ∧ z≤N := by
  unfold positiveLifts at hz
  exact mem_Icc.mp (mem_filter.mp hz).1

theorem positiveLifts_image (N : ℕ) [NeZero N] (B : Finset (ZMod N)) :
    (positiveLifts N B).image (fun z : ℤ => (z:ZMod N))=B := by
  classical
  ext b
  constructor
  · intro hb
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hb
    exact (mem_filter.mp hz).2
  · intro hb
    have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
    by_cases hz : b.val=0
    · have hzero : b=0 := (ZMod.val_eq_zero b).mp hz
      have ht : ((N:ℤ):ZMod N)=b := by simp [hzero]
      refine mem_image.mpr ⟨(N:ℤ),?_,ht⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hN,le_rfl⟩,by rw [ht]; exact hb⟩
    · have hval : 0<b.val := Nat.pos_of_ne_zero hz
      have hlt : b.val<N := ZMod.val_lt b
      have ht : ((b.val:ℤ):ZMod N)=b := by simp
      refine mem_image.mpr ⟨(b.val:ℤ),?_,ht⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hval,by exact_mod_cast hlt.le⟩,by rw [ht]; exact hb⟩

/-- The diameter of a linear image on [1,N] is at most (N−1) times the
sum of the absolute values of its integer coefficients. -/
theorem linImage_diameter {h N : ℕ} (u : Fin h→ℤ) (A : Finset ℤ)
    (hA : ∀ z∈A,1≤z ∧ z≤N) {a b : ℤ}
    (ha : a∈linImage u A) (hb : b∈linImage u A) :
    |a-b| ≤ ((N:ℤ)-1)*((∑ i,(u i).natAbs:ℕ):ℤ) := by
  obtain ⟨x,hx,rfl⟩:=(mem_linImage _ _ _).mp ha
  obtain ⟨y,hy,rfl⟩:=(mem_linImage _ _ _).mp hb
  have he : linFun u x-linFun u y=∑ i,u i*(x i-y i) := by
    simp [linFun,mul_sub,sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ i,|u i*(x i-y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|u i| * ((N:ℤ)-1) := by
      apply sum_le_sum
      intro i _
      have hxi := hA (x i) (hx i)
      have hyi := hA (y i) (hy i)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by omega,by omega⟩
    _ = _ := by
      rw [←sum_mul]
      push_cast
      simp [mul_comm]

/-- At most G+1 integer lifts occur in each residue class for a set of
diameter at most (N−1)G. The injection records the residue and quotient
after subtracting its least member. -/
theorem card_residue_bound (N G : ℕ) [NeZero N] (T : Finset ℤ)
    (hdiam : ∀ a∈T,∀ b∈T,|a-b|≤((N:ℤ)-1)*G) :
    T.card ≤ (T.image (fun z : ℤ => (z:ZMod N))).card*(G+1) := by
  classical
  by_cases hT : T.Nonempty
  · let z0 := T.min' hT
    have hz0 : z0∈T := min'_mem T hT
    let f : ℤ→ZMod N × ℤ := fun z=>((z:ZMod N),(z-z0)/(N:ℤ))
    have hNpos : (0:ℤ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hmap : Set.MapsTo f (↑T : Set ℤ)
        (↑((T.image fun z : ℤ => (z:ZMod N)) ×ˢ Icc (0:ℤ) (G:ℤ)) : Set (ZMod N×ℤ)) := by
      intro z hz
      change z∈T at hz
      have hdiff : 0≤z-z0 := sub_nonneg.mpr (min'_le T z hz)
      have hlen : z-z0≤((N:ℤ)-1)*G := by simpa [abs_of_nonneg hdiff] using hdiam z hz z0 hz0
      have hmul : z-z0≤(G:ℤ)*(N:ℤ) := by
        calc
          _ ≤ ((N:ℤ)-1)*G := hlen
          _ ≤ (N:ℤ)*G := mul_le_mul_of_nonneg_right (by omega) (by positivity)
          _ = _ := mul_comm _ _
      apply mem_product.mpr
      refine ⟨mem_image.mpr ⟨z,hz,rfl⟩,mem_Icc.mpr ?_⟩
      exact ⟨Int.ediv_nonneg hdiff hNpos.le,Int.ediv_le_of_le_mul hNpos hmul⟩
    have hinj : Set.InjOn f (↑T : Set ℤ) := by
      intro a ha b hb he
      have hc : (a:ZMod N)=(b:ZMod N) := congrArg Prod.fst he
      have hq : (a-z0)/(N:ℤ)=(b-z0)/(N:ℤ) := congrArg Prod.snd he
      have hshift : ((a-z0:ℤ):ZMod N)=((b-z0:ℤ):ZMod N) := by
        simp [Int.cast_sub,hc]
      have hr := (ZMod.intCast_eq_intCast_iff' (a-z0) (b-z0) N).mp hshift
      have hs : a-z0=b-z0 := by
        calc
          _ = (a-z0)%(N:ℤ)+(N:ℤ)*((a-z0)/(N:ℤ)) := (Int.emod_add_mul_ediv _ _).symm
          _ = (b-z0)%(N:ℤ)+(N:ℤ)*((b-z0)/(N:ℤ)) := by rw [hr,hq]
          _ = _ := Int.emod_add_mul_ediv _ _
      omega
    have hc := Finset.card_le_card_of_injOn f hmap hinj
    rw [card_product,Int.card_Icc] at hc
    simpa using hc
  · rw [not_nonempty_iff_eq_empty] at hT
    simp [hT]

/-- One-sided strict comparison from local prime witnesses. This lemma has
no support or independence assumption: all such hypotheses are needed only
for obtaining the local witnesses. -/
theorem strict_comparison_from_prime_witnesses {h : ℕ} (u w : Fin h→ℤ) (P0 : ℕ)
    (hlocal : ∀ p : ℕ,p.Prime → P0≤p → ∃ B : Finset (ZMod p),
       (∀ y,y∈linImage u B) ∧ (1 : ZMod p)∉linImage w B) :
    ∃ A : Finset ℤ,(∀ z∈A,0<z) ∧ (linImage w A).card < (linImage u A).card := by
  classical
  let G := ∑ i,(w i).natAbs
  obtain ⟨S,hS,hsmall⟩:=exists_prime_product_small P0 (G+1)
  let N := ∏ p∈S,p
  have hN : 0<N := by
    unfold N
    exact prod_pos (fun p hp=>(hS p hp).1.pos)
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨B,hBu,hBw⟩:=combine_prime_witnesses u w S
    (fun p hp=>(hS p hp).1) (fun p hp=>hlocal p (hS p hp).1 (hS p hp).2)
  change Finset (ZMod N) at B
  let A := positiveLifts N B
  have hA := positiveLifts_range N B
  have hAB : A.image (fun z : ℤ => (z:ZMod N))=B := positiveLifts_image N B
  have hIm (v : Fin h→ℤ) : (linImage v A).image (fun z : ℤ => (z:ZMod N))=linImage v B := by
    have H := linImage_image (Int.castRingHom (ZMod N)) v A
    change linImage v (A.image (fun z : ℤ => (z:ZMod N))) =
      (linImage v A).image (fun z : ℤ => (z:ZMod N)) at H
    rw [hAB] at H
    exact H.symm
  have hFull : linImage u B = univ := eq_univ_iff_forall.mpr hBu
  have hlarge : N≤(linImage u A).card := by
    have H := Finset.card_image_le (s:=linImage u A) (f:=fun z : ℤ => (z:ZMod N))
    rw [hIm u,hFull,card_univ,ZMod.card] at H
    exact H
  have hupper := card_residue_bound N G (linImage w A)
    (fun a ha b hb => linImage_diameter w A (fun z hz=>hA z hz) ha hb)
  rw [hIm w] at hupper
  have hupper' : (linImage w A).card≤(G+1)*(linImage w B).card := by simpa [mul_comm] using hupper
  have hmul := Nat.mul_le_mul_left (G+1) hBw
  refine ⟨A,fun z hz=>by have := (hA z hz).1;omega,?_⟩
  exact lt_of_le_of_lt hupper' (lt_of_le_of_lt hmul (hsmall.trans_le hlarge))

#print axioms strict_comparison_from_prime_witnesses
end NathansonComparison
