module
public import problems.erdos_0983.lean.growth.UnionPartition
public import problems.erdos_0983.lean.growth.UnionClass
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

def unionBandCode (x:ℕ) : ℕ := if x=0 then 0 else Nat.log 2 x+1

theorem unionBand_spec (x:ℕ) :
    let P := highBand (unionBandCode x)
    (P=0 ∧ x=0) ∨ (0<P ∧ P≤x ∧ x<2*P) := by
  dsimp
  by_cases hx:x=0
  · simp [hx,unionBandCode,highBand]
  · simp only [unionBandCode,highBand,hx,ite_false,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
    exact Or.inr ⟨by positivity,Nat.pow_log_le_self _ hx,
      by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) x⟩

theorem unionBand_mono {x z : ℕ} (h : x≤z) : highBand (unionBandCode x)≤highBand (unionBandCode z) := by
  by_cases h0:x=0
  · simp [h0,unionBandCode,highBand]
  have hz : z≠0 := by omega
  simp only [unionBandCode,highBand,h0,hz,ite_false,Nat.add_eq_zero_iff,one_ne_zero,and_false,Nat.add_sub_cancel]
  exact Nat.pow_le_pow_right (by decide) (Nat.log_mono_right h)

theorem union_high_witness {A C:Finset ℕ}
    {n B y u R m D l:ℕ} {K:ℝ}
    (hA:A⊆Icc 1 n) (hCA:C⊆A)
    (hc:∀ a∈C,B<a.maxPrimeFac ∧ a.primeFactors.card≤u)
    (hB:0<B) (hyN:y≤n) (hy:6≤y) (hm:0<m)
    (hsize:(C.image Nat.maxPrimeFac).card+2*m*(Nat.log 2 n+2)^2*(2*u+1)≤C.card)
    (hmP:4*(n/B+1)≤m) (hmSmall:2*(R+1)+(n/B+1)≤m)
    (hK:1≤K) (hKy:K≤y) (hcap:8*u≤y/2)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hpaths:4*(n/B)<(D/2)^l)
    (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y) (hrn:4*R≤n.primeCounting)
    (hmargin:∀ P Q d:ℕ, 0<P→0<Q→Q≤P→P≤n/B→y<2*Q→d≤2*u→
      ((2*(2*D*(2*Q)+R+(4*l+2)):ℕ):ℝ)<
      (((m-2*P:ℕ):ℝ)*unionPairWeight n B P Q d K)^2/(8*((2*P:ℕ):ℝ)+8*(m:ℝ)*unionPairWeight n B P Q d K)) :
    Witness A (4*R) := by
  classical
  obtain ⟨E,hEp,hfst,hsnd,hd,hcount⟩ := exists_fiber_pairs C Nat.maxPrimeFac
  have hE : ∀ e∈E,e.1∈A ∧ e.2∈A ∧ e.1.maxPrimeFac=e.2.maxPrimeFac ∧ B<e.1.maxPrimeFac ∧ B<e.2.maxPrimeFac := by
    intro e he
    obtain ⟨h₁,h₂,heq,hne⟩ := hEp e he
    exact ⟨hCA h₁,hCA h₂,heq,(hc _ h₁).1,(hc _ h₂).1⟩
  have hfirst : ∀ e∈E,unionFirst y e≤n/B := by
    intro e he
    obtain ⟨h₁,h₂,heq,hp,hq⟩ := hE e he
    exact unionFirst_le_bound (hA h₁) (hA h₂) hB hp hq
  have hsecond : ∀ e∈E,unionSecond y e≤n/B := fun e he=>(unionSecond_le_first y e).trans (hfirst e he)
  have hdiv : n/B≤n := Nat.div_le_self _ _
  have hcode : ∀ x≤n,unionBandCode x<Nat.log 2 n+2 := by
    intro x hx
    unfold unionBandCode
    split
    · omega
    · have H := Nat.log_mono_right (b:=2) hx
      omega
  have hcs : ∀ e∈E,unionBandCode (unionFirst y e)<Nat.log 2 n+2 ∧
      unionBandCode (unionSecond y e)<Nat.log 2 n+2 ∧ (unionRest y e).card≤2*u := by
    intro e he
    exact ⟨hcode _ ((hfirst e he).trans hdiv),hcode _ ((hsecond e he).trans hdiv),
      unionRest_card (hc _ (hEp e he).1).2 (hc _ (hEp e he).2.1).2⟩
  have hcount' : m*(Nat.log 2 n+2)^2*(2*u+1)≤E.card := by
    have H := hsize.trans hcount
    have J : 2*m*(Nat.log 2 n+2)^2*(2*u+1)=2*(m*(Nat.log 2 n+2)^2*(2*u+1)) := by ring
    rw [J] at H
    omega
  obtain ⟨i,j,d,hi,hj,hd',F,hFE,hFc,hFband⟩ := union_pair_cell hm hcs hcount'
  let P := highBand i
  let Q := highBand j
  have hPspec : ∀ e∈F,(P=0 ∧ unionFirst y e=0) ∨ (0<P ∧ P≤unionFirst y e ∧ unionFirst y e<2*P) := by
    intro e he
    have H := unionBand_spec (unionFirst y e)
    dsimp at H
    rw [(hFband e he).1] at H
    exact H
  have hQspec : ∀ e∈F,(Q=0 ∧ unionSecond y e=0) ∨ (0<Q ∧ Q≤unionSecond y e ∧ unionSecond y e<2*Q) := by
    intro e he
    have H := unionBand_spec (unionSecond y e)
    dsimp at H
    rw [(hFband e he).2.1] at H
    exact H
  by_cases hQ0:Q=0
  · apply one_union_label_witness (E:=F) (W:=y.primesLE) (p:=fun e=>e.1.maxPrimeFac) (q:=unionFirst y)
      hA (fun e he=>⟨(hE e (hFE he)).1,(hE e (hFE he)).2.1⟩)
      (hfst.mono hFE) (hsnd.mono hFE) (hd.mono (image_mono Prod.fst hFE) (image_mono Prod.snd hFE))
      ?_ ?_ ?_ hrn
    · intro e he
      have hx : unionSecond y e=0 := by rcases hQspec e he with h|h <;> omega
      have H := unionRough_subset_first_of_second_zero hx
      have H1 := support_insert_low (subset_union_left.trans H : lowSupport y e.1⊆{unionFirst y e})
      have H2 := support_insert_low (subset_union_right.trans H : lowSupport y e.2⊆{unionFirst y e})
      have heq := (hE e (hFE he)).2.2.1
      rw [←heq] at H2
      constructor <;> intro p hp
      · have J := H1 hp
        simp only [mem_insert,mem_union,mem_singleton] at J ⊢
        tauto
      · have J := H2 hp
        simp only [mem_insert,mem_union,mem_singleton] at J ⊢
        tauto
    · have H : F.image (unionFirst y)⊆range (n/B+1) := by
        intro q hq
        obtain ⟨e,he,rfl⟩ := mem_image.mp hq
        exact mem_range.mpr (Nat.lt_succ_of_le (hfirst e (hFE he)))
      have J := card_le_card H
      rw [card_range] at J
      omega
    · have H := primesLE_card_le y
      have hR : 16*y≤R := by
        have J : 16*y≤8*(4*l+2)*y := Nat.mul_le_mul_right _ (by omega)
        exact J.trans hpay
      omega
  · obtain ⟨e,he⟩ := card_pos.mp (hm.trans_le hFc)
    have hQp : 0<Q := Nat.pos_of_ne_zero hQ0
    have hQP : Q≤P := by
      have H := unionBand_mono (unionSecond_le_first y e)
      rw [(hFband e he).2.1,(hFband e he).1] at H
      exact H
    have hPp : 0<P := hQp.trans_le hQP
    have hPbound : P≤n/B := by
      rcases hPspec e he with H|H
      · omega
      · exact H.2.1.trans (hfirst e (hFE he))
    have hyQ : y<2*Q := by
      rcases hQspec e he with H|H
      · omega
      · have hp := unionSecond_mem (hQp.trans_le H.2.1)
        exact (unionRough_prime (mem_erase.mp hp).2).2.trans H.2.2
    have hband : ∀ e∈F,P≤unionFirst y e ∧ unionFirst y e<2*P ∧
        Q≤unionSecond y e ∧ unionSecond y e<2*Q ∧ (unionRest y e).card=d := by
      intro e he
      rcases hPspec e he with H|H
      · omega
      · rcases hQspec e he with J|J
        · omega
        · exact ⟨H.2.1,H.2.2,J.2.1,J.2.2,(hFband e he).2.2⟩
    exact union_two_label_witness hA (fun e he=>hE e (hFE he)) (hfst.mono hFE) (hsnd.mono hFE)
      (hd.mono (image_mono Prod.fst hFE) (image_mono Prod.snd hFE)) hPp hQp hB hyN
      (by have H := Nat.mul_le_mul_left 4 hPbound; omega) hFc hband hy hK hKy
      (by have H := Nat.mul_le_mul_left 4 hd'; omega) hsmall
      ((Nat.mul_le_mul_left 4 (hQP.trans hPbound)).trans_lt hpaths) hpay hyM hrn
      (hmargin _ _ _ hPp hQp hQP hPbound hyQ hd')

#print axioms union_high_witness
end Erdos983Intermediate.Growth
