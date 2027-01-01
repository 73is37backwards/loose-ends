module
public import problems.erdos_nathanson_squarefree_oscillation.lean.Packets
@[expose] public section

namespace SquarefreeOscillation
open scoped BigOperators

/-- The abundant host tuples and sparse reservoir yield every finite target-packet test. -/
theorem packets_for_target {h : ℕ} {E X : Set ℕ} (hh : 3≤h)
    (rich : BalancedRich (h-1) E) (res : Reservoir h X)
    (V T : Finset ℕ) (B : ℕ) (_hTV : T ⊆ V) :
    ∃ w > h*B, Nonempty (Packet h E X V T w B) := by
  classical
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, h = r+1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at rich
  have hr : 2≤r := by omega
  obtain ⟨eta,c,heta,hc,N,hN⟩ := rich
  let C := V.card + T.card*r + 1
  obtain ⟨Ns,hNs⟩ := res.2.2.2 C (packetEpsilon r c) (packetEpsilon_pos r hc)
  obtain ⟨K,hK⟩ := exists_nat_gt ((B:ℝ)/eta)
  let W := max ((r+1)*B) (max Ns (2*(T.sup id + N + K + 1)))
  obtain ⟨w,hw,hold⟩ := old_only_target (r+1) (by omega) X res V W
  have hwB : (r+1)*B<w := (le_max_left _ _).trans_lt hw
  have Hlarge : 2*(T.sup id+N+K+1) < w := by
    exact (le_max_right Ns _).trans (le_max_right _ _) |>.trans_lt hw
  have hNs' : Ns≤w := le_trans (le_max_left Ns _) (le_trans (le_max_right _ _) hw.le)
  have chooseBlock : ∀ b∈T, ∀ Old : Finset ℕ, 0∈Old →
      Old.card ≤ (initialSegment X w).card + V.card + T.card*r + 1 →
      ∃ P : Finset ℕ, P.card=r ∧ (∑ x∈P,x)+b=w ∧
        (∀ x∈P, x∈E ∧ x∉Old ∧ B<x) ∧
        (∀ a : Fin (r+1)→ℕ, (∀ i, a i∈Old ∨ a i∈P) →
          (∑ i,a i)=w → (∃ i,a i∈P) →
          ∃ i,a i=b ∧ ∀ j,j≠i → a j∈P) := by
    intro b hb Old hz hsize
    have hb' : b ≤ T.sup id := Finset.le_sup (f:=id) hb
    let t := w-b
    have ht : t+b=w := by dsimp [t]; omega
    have ht1 : 1≤t := by omega
    have hw2 : w≤2*t := by omega
    have htN : N≤t := by omega
    have htK : K≤t := by omega
    have hEta : (B:ℝ)<eta*t := by
      have H1 : (B:ℝ) < (K:ℝ)*eta := (div_lt_iff₀ heta).mp hK
      have H2 : (K:ℝ) ≤ t := by exact_mod_cast htK
      exact H1.trans_le (by rw [mul_comm eta]; exact mul_le_mul_of_nonneg_right H2 heta.le)
    have hOld : (Old.card : ℝ)^r ≤ packetEpsilon r c * w := by
      have H0 : (Old.card:ℝ) ≤ ((initialSegment X w).card+C : ℝ) := by
        dsimp [C]
        exact_mod_cast (show Old.card ≤ (initialSegment X w).card+(V.card+T.card*r+1) by omega)
      have H1 := pow_le_pow_left₀ (by positivity : 0 ≤ (Old.card:ℝ)) H0 r
      exact H1.trans (by simpa only [Nat.add_sub_cancel] using hNs w hNs')
    have hRich : c*(t:ℝ)^(r-1) ≤ (balancedChoices r t E eta).card := by
      exact hN t htN
    exact select_local_packet r t w b B hr ht E Old hz eta hEta
      (enough_choices r t w hr ht1 hw2 Old hz E eta c hc hOld hRich)
  obtain ⟨p⟩ := all_packets r E X V T w B chooseBlock
  refine ⟨w,hwB,⟨{
    block := fun b => p.block b.val
    card_block := fun b => by simpa only [Nat.add_sub_cancel] using p.card_block b.val b.property
    sum_block := fun b => p.sum_block b.val b.property
    fresh := fun b x h => p.fresh b.val b.property x h
    disjoint := fun b c h => p.disjoint b.val b.property c.val c.property (fun e => h (Subtype.ext e))
    old_only := hold
    exhaustive := ?_
  }⟩⟩
  intro a ha hsum hhit
  have ha' : ∀ i, a i∈X ∨ a i∈V ∨ ∃ b∈T, a i∈p.block b := by
    intro i
    rcases ha i with hx|hx|⟨b,hb⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨b.val,b.property,hb⟩)
  obtain ⟨i,b,hb⟩ := hhit
  obtain ⟨l,hl,j,hj,hall⟩ := p.exhaustive a ha' hsum ⟨i,b.val,b.property,hb⟩
  exact ⟨⟨l,hl⟩,j,hj,hall⟩

end SquarefreeOscillation
