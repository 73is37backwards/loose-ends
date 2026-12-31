module
public import problems.erdos_0983.lean.growth.Stretch4Products
@[expose] public section
namespace Erdos983Intermediate.Stretch4
open Finset
open scoped BigOperators
variable {ι:Type*} {L:ℕ}

theorem pathSupport_subset_primes {P:Finset ℕ}{a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    {n:ℕ}(hP:P⊆n.primesLE)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hp:∀x,h x∈n.primesLE)(e:ι)(j:Fin (L+1)) :
    pathSupport a b c d h e j⊆n.primesLE := by
  intro p hmem
  rcases mem_union.mp hmem with H|H
  · exact hP (pathLow_subset ha hb hc hd e j H)
  · obtain ⟨i,hi,rfl⟩:=mem_image.mp H
    exact hp (e,i)

theorem pathProduct_le {P:Finset ℕ}(hL:2≤L){a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    {n A B C:ℕ}
    (ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hab:∀e,a e≠b e)(hcd:∀e,c e≠d e)(hh:Function.Injective h)(hdis:∀x,h x∉P)
    (haA:∀e,a e≤A)(hbA:∀e,b e≤A)(hcA:∀e,c e≤A)(hdA:∀e,d e≤A)
    (hhB:∀e,h (e,⟨0,by omega⟩)≤B)(hhB':∀e,h (e,⟨L-1,by omega⟩)≤B)(hhC:∀x,h x≤C)
    (hAB:A^2*B≤n)(hCC:C^2≤n)
    (e:ι)(j:Fin (L+1)) : pathProduct a b c d h e j≤n := by
  classical
  have terminal (a' b':ℕ)(i:Fin L)(hab':a'≠b') (ha':a'∈P)(hb':b'∈P)
      (haA':a'≤A)(hbA':b'≤A)(hB':h (e,i)≤B) :
      ∏ p∈({a',b',h (e,i)}:Finset ℕ),p≤n := by
    have h₁:a'∉({b',h (e,i)}:Finset ℕ) := by
      intro hx
      rcases mem_insert.mp hx with H|H
      · exact hab' H
      · exact hdis (e,i) ((mem_singleton.mp H) ▸ ha')
    have h₂:b'∉({h (e,i)}:Finset ℕ) := by
      intro hx
      exact hdis (e,i) ((mem_singleton.mp hx) ▸ hb')
    rw [prod_insert h₁,prod_insert h₂,prod_singleton]
    calc
      _≤A*(A*B) := Nat.mul_le_mul haA' (Nat.mul_le_mul hbA' hB')
      _=A^2*B := by ring
      _≤n := hAB
  unfold pathProduct
  by_cases hj:j.val=0
  · have H:j=⟨0,by omega⟩:=Fin.ext hj
    rw [H,pathSupport_first (by omega : 0<L)]
    exact terminal _ _ _ (hab e) (ha e) (hb e) (haA e) (hbA e) (hhB e)
  by_cases hjL:j.val=L
  · have H:j=⟨L,by omega⟩:=Fin.ext hjL
    rw [H,pathSupport_last (by omega : 0<L)]
    exact terminal _ _ _ (hcd e) (hc e) (hd e) (hcA e) (hdA e) (hhB' e)
  rw [pathSupport_middle a b c d h e j hj hjL]
  have hn : h (e,⟨j.val-1,by omega⟩)∉({h (e,⟨j.val,by omega⟩)}:Finset ℕ) := by
    intro hx
    have H:=congrArg (fun z:ι×Fin L=>z.2.val) (hh (mem_singleton.mp hx))
    simp at H
    omega
  rw [prod_insert hn,prod_singleton]
  calc
    _≤C*C := Nat.mul_le_mul (hhC _) (hhC _)
    _=C^2 := by ring
    _≤n := hCC

theorem pathProduct_mem_Icc {P:Finset ℕ}{a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    {n:ℕ}(hP:∀p∈P,p.Prime)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hp:∀x,(h x).Prime)(e:ι)(j:Fin (L+1))(hbound:pathProduct a b c d h e j≤n) :
    pathProduct a b c d h e j∈Icc 1 n := by
  refine mem_Icc.mpr ⟨?_,hbound⟩
  have H:=prod_pos (fun p hp'=>(pathSupport_primes hP ha hb hc hd hp e j p hp').pos)
  exact H

theorem pathProduct_not_prime {P:Finset ℕ}(hL:2≤L){a b c d:ι→ℕ}{h:ι×Fin L→ℕ}
    (hP:∀p∈P,p.Prime)(ha:∀e,a e∈P)(hb:∀e,b e∈P)(hc:∀e,c e∈P)(hd:∀e,d e∈P)
    (hab:∀e,a e≠b e)(hcd:∀e,c e≠d e)(hh:Function.Injective h)(hdis:∀x,h x∉P)
    (hp:∀x,(h x).Prime)(e:ι)(j:Fin (L+1)) : ¬(pathProduct a b c d h e j).Prime := by
  intro H
  have hcard:=pathSupport_card_ge_two hL ha hb hc hd hab hcd hh hdis e j
  rw [←pathProduct_primeFactors hP ha hb hc hd hp e j,H.primeFactors,card_singleton] at hcard
  omega
#print axioms pathProduct_le
#print axioms pathProduct_not_prime
end Erdos983Intermediate.Stretch4
