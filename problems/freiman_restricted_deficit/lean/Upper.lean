module

public import problems.freiman_restricted_deficit.lean.UpperAssembly
public import problems.freiman_restricted_deficit.lean.ParityRelations

@[expose] public section


namespace FreimanRestricted
open Finset
open scoped BigOperators

theorem upper_with_many_shifts (A S : Finset ℤ) (hn : 0<A.card) (hm : 2≤S.card)
    (d : ℕ) (hd : 0<d)
    (shiftBox : ∀ (r : ℕ) (g : Fin r → ℤ) (L : ℕ), r+1=S.card →
      Function.Injective (fun o : Option (Fin r) => (relSpan g L).mkQ (center o)) →
      ∃ idx : Fin d→Fin r, Function.Injective idx ∧
        Function.Injective (fun t : Fin d→Fin (L+1) => ∑ j,(t j : ℤ)*g (idx j))) :
    A.card^(d-1)<2*(16*S.card*S.card*totalDefect A S)^d := by
  obtain ⟨s,hs,hS⟩:=center_enumeration S hm
  let r:=S.card-1
  let g : Fin r→ℤ := fun i=>s (some i)-s none
  have hr : 0<r := by dsimp [r]; omega
  have hrm : r+1=S.card := by dsimp [r]; omega
  have hcv (i : Option (Fin r)) : centerValue g i=s i-s none := by
    cases i <;> simp [centerValue,g]
  have H := upper_from_parity A s hs hn hr hd
  rw [hS] at H
  apply H
  intro L
  refine ⟨Q g L,fun o=>(relSpan g L).mkQ (center o),?_,?_,?_⟩
  · intro h
    subst L
    exact centers_injective_zero g
  · intro i j h
    obtain ⟨c,hc,hca⟩:=parity_collision g L h
    rw [hcv,hcv] at hc
    exact ⟨c,by simpa only [dot,g,sub_sub_sub_cancel_right] using hc,hca⟩
  · intro hinj
    exact shiftBox r g L hrm hinj

theorem original_upper_from_full (A : Finset ℤ) (G : Finset (ℤ×ℤ))
    (hG:G⊆A×ˢA) (d : ℕ)
    (H : A.card^(d-1)<2*(16*(sumSet G).card*(sumSet G).card*
      totalDefect A (sumSet G))^d) :
    A.card^(d-1)<2*(16*(sumSet G).card*(sumSet G).card*
      (A.card*(sumSet G).card-(diffSet G).card))^d := by
  apply H.trans_le
  gcongr
  exact original_defect_ge hG

end FreimanRestricted
