module
public import problems.erdos_sarkozy_divisor_constant.lean.NegShellLate
@[expose] public section
namespace ErdosSarkozySharp
open Finset Filter Real
open scoped Topology BigOperators Classical

/-- Finite deterministic bound for the one-local-prime shell construction. -/
theorem neg_family_divisor_bound {X:ℕ}{C:ℝ}{B:ℕ}(hC:1<C)
    (J:Finset ℕ):
    D (↑(negFamily X C B J):Set ℕ) X ≤
      1+B*(negBin C X+1)*(2*B+1)+⌈log C/log 2⌉₊*(⌈C⌉₊+1+2*B) := by
  classical
  let A:Finset ℕ:=negFamily X C B J
  unfold D
  apply Finset.sup_le
  intro n hn
  obtain ⟨hn1,hnX⟩:=mem_Icc.mp hn
  have hn0:0<n:=by omega
  let T:=n.divisors.filter (fun a=>a∈A)
  have hT:∀a∈T,0<a∧a∣n∧∃j∈J,NegBand X C B j a:=by
    intro a ha
    obtain ⟨haD,haA⟩:=mem_filter.mp ha
    obtain ⟨hI,hband⟩:=mem_filter.mp haA
    exact ⟨by have := (mem_Icc.mp hI).1;omega,(Nat.mem_divisors.mp haD).1,hband⟩
  have hdeq:d (↑A:Set ℕ) n=T.card:=by
    unfold d
    congr 1
    ext a
    simp [T]
  rw [hdeq]
  by_cases hTne:T.Nonempty
  · let J':=J.filter (fun j=>∃a∈T,NegBand X C B j a)
    have hJ':J'.Nonempty:=by
      obtain ⟨a,ha⟩:=hTne
      obtain ⟨_,_,j,hj,hband⟩:=hT a ha
      exact ⟨j,mem_filter.mpr ⟨hj,a,ha,hband⟩⟩
    let j₀:=J'.min' hJ'
    have hj₀:j₀∈J':=min'_mem _ _
    obtain ⟨a₀,ha₀,hA₀⟩:=(mem_filter.mp hj₀).2
    have ha₀0:0<a₀:=(hT a₀ ha₀).1
    have ha₀d:a₀∣n:=(hT a₀ ha₀).2.1
    have hlabel:∀a∈T,∃j:ℕ,j₀≤j∧NegBand X C B j a:=by
      intro a ha
      obtain ⟨_,_,j,hj,hAb⟩:=hT a ha
      have hh:j∈J':=mem_filter.mpr ⟨hj,a,ha,hAb⟩
      exact ⟨j,min'_le _ _ hh,hAb⟩
    let jf:ℕ→ℕ:=fun a=>if h:a∈T then (hlabel a h).choose else 0
    have hjf:∀a∈T,j₀≤jf a∧NegBand X C B (jf a) a:=by
      intro a ha
      dsimp [jf];rw [dite_eq_left ha]
      exact (hlabel a ha).choose_spec
    let E:=T.filter (fun a=>negS (jf a)<C*negS j₀)
    let L:=T.filter (fun a=>¬negS (jf a)<C*negS j₀)
    have hsplit:T.card=E.card+L.card:=(card_filter_add_card_filter_not (s:=T) (fun a=>negS (jf a)<C*negS j₀)).symm
    let I:=Ico j₀ (j₀+⌈log C/log 2⌉₊)
    have hmap:∀a∈E,jf a∈I:=by
      intro a ha
      exact neg_early_labels hC (hjf a (mem_filter.mp ha).1).1 (mem_filter.mp ha).2
    have he:E.card=∑j∈I,(E.filter (fun a=>jf a=j)).card:=by
      simpa only [card_eq_sum_ones] using (sum_fiberwise_of_maps_to hmap (fun _=>(1:ℕ))).symm
    have hE:E.card≤⌈log C/log 2⌉₊*(⌈C⌉₊+1+2*B):=by
      rw [he]
      calc
        _≤∑j∈I,(⌈C⌉₊+1+2*B):=by
          apply sum_le_sum
          intro j hj
          apply neg_early_single hC hn0 hnX ha₀0 ha₀d hA₀ (mem_Ico.mp hj).1
          intro a ha
          obtain ⟨haE,hjfa⟩:=mem_filter.mp ha
          have haT: a∈T:=(mem_filter.mp haE).1
          have hh:NegBand X C B j a:=by rw [←hjfa];exact (hjf a haT).2
          exact ⟨(hT a haT).1,(hT a haT).2.1,hh⟩
        _=_:=by simp [I,Nat.card_Ico]
    have hL:L.card≤1+(negHigh n j₀).card*(2*B+1):=by
      apply neg_late_total hC hn0 hnX ha₀0 ha₀d hA₀
      intro a ha
      obtain ⟨haT,hnlt⟩:=mem_filter.mp ha
      exact ⟨(hT a haT).1,(hT a haT).2.1,jf a,le_of_not_gt hnlt,(hjf a haT).2⟩
    let Q:=negHigh n j₀
    have hQeq:Q=negHigh a₀ j₀:=neg_high_forced hn0 hnX ha₀0 ha₀d hA₀
    have hQcap:∀k:ℕ,(Q.filter (fun p:ℕ=>negBin C p=k)).card≤B:=by
      rw [hQeq]
      exact hA₀.2.2.2.2.2.2
    have hQmap:∀p∈Q,negBin C p∈range (negBin C X+1):=by
      intro p hp
      have hpN:p∈n.primeFactors:=(mem_filter.mp hp).1
      have hp2:2≤p:=(Nat.prime_of_mem_primeFactors hpN).two_le
      have hpX:p≤X:=(Nat.le_of_mem_primeFactors hpN).trans hnX
      exact mem_range.mpr (Nat.lt_succ_of_le (negBin_mono hC hp2 hpX))
    have hQcard:Q.card=∑k∈range (negBin C X+1),(Q.filter (fun p:ℕ=>negBin C p=k)).card:=by
      simpa only [card_eq_sum_ones] using (sum_fiberwise_of_maps_to hQmap (fun _=>(1:ℕ))).symm
    have hQ:Q.card≤B*(negBin C X+1):=by
      rw [hQcard]
      calc
        _≤∑k∈range (negBin C X+1),B:=sum_le_sum (fun k _=>hQcap k)
        _=_:=by simp [Nat.mul_comm]
    change L.card≤1+Q.card*(2*B+1) at hL
    have hprod:=Nat.mul_le_mul_right (2*B+1) hQ
    rw [hsplit]
    omega
  · rw [not_nonempty_iff_eq_empty.mp hTne,card_empty]
    omega

#print axioms neg_family_divisor_bound
end ErdosSarkozySharp
