module

public import problems.serradilla_merinero_gap_swaps.lean.OrbitBridge
public import problems.serradilla_merinero_gap_swaps.lean.OrbitFinish

@[expose] public section
namespace SwapOrbit

def Cofinite (S : Nat → Prop) : Prop := ∃ N : Nat, ∀ n, N<n → S n

/-- All objects in the criterion are obtained from the initial finite gap set.
The stage sequence has the correct swap at every pre-terminal stage;
all stages are cofinite and the canonical criterion decides additivity of all. -/
theorem whole_orbit (G A : Finset Nat) (k : Nat)
    (hmon : AddMon (fun n => n∉G)) (hk : 1≤k) (hkG : k≤G.card)
    (hdom : ∃ n, 0<n ∧ n≤G.card-k+1 ∧ n∉G) (htop : Top G A k) :
    let D := G.card-k+1
    ∃ r : Nat, ∃ p q : Nat → Nat,
      r=(Low G D).card ∧ 0<r ∧ A.card=k-1 ∧
      (∀ n, n∈Low G D ↔ ∃ i, 0<i ∧ i≤r ∧ p i=n) ∧
      (∀ n, n∈Large G A D ↔ ∃ i, 0<i ∧ i≤r ∧ q i=n) ∧
      (∀ i≤r, Cofinite (Stage (fun n => n∉G) p q i)) ∧
      (∀ n, Stage (fun n=>n∉G) p q 0 n ↔ n∉G) ∧
      (∀ i<r,
        0<p (i+1) ∧ Stage (fun n=>n∉G) p q i (p (i+1)) ∧
        (∀ n,0<n → Stage (fun n=>n∉G) p q i n → p (i+1)≤n) ∧
        ¬ Stage (fun n=>n∉G) p q i (q (i+1)) ∧
        (∀ n, q (i+1)<n ∧ ¬ Stage (fun n=>n∉G) p q i n ↔ n∈A) ∧
        (∀ n,Stage (fun n=>n∉G) p q (i+1) n ↔
          (Stage (fun n=>n∉G) p q i n ∧ n≠p (i+1)) ∨ q (i+1)=n)) ∧
      ((∀ i≤r, AddMon (Stage (fun n=>n∉G) p q i)) ↔
        Conditions (fun n=>n∉G) (fun n=>n∈A) p q r) ∧
      (∀ n,Stage (fun n=>n∉G) p q r n ↔ ¬ (0<n ∧ n≤D) ∧ n∉A) := by
  dsimp only
  let D := G.card-k+1
  obtain ⟨r,p,q,hr,hpos,hD,hp,hq,hA⟩ := data_exists G A k hmon hk hkG hdom htop
  have hnG : G.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨r,p,q,hr,hpos,htop.2.1,hp,hq,?_,?_,?_,success hD,?_⟩
  · intro i hi
    have hpi : p i≤D := by
      by_cases h0:i=0
      · rw [h0,hD.p0]; omega
      · exact hD.pbound i (by omega) hi
    refine ⟨G.max' hnG + D,fun n hn=>Or.inl ⟨?_,Or.inr (by omega)⟩⟩
    intro hnmem
    have hmax := Finset.le_max' G n hnmem
    omega
  · intro n
    constructor
    · rintro (⟨hs,_⟩ | ⟨j,hj,hj0,_⟩)
      · exact hs
      · omega
    · intro hs
      exact Or.inl ⟨hs,by rw [hD.p0]; omega⟩
  · intro i hi
    obtain ⟨hmpos,hmmem,hmmin⟩ := nextMultiplicity hD i hi
    obtain ⟨hqgap,hqa⟩ := nextGap hD i hi
    refine ⟨hmpos,hmmem,hmmin,hqgap,?_,fun n => stageStep hD i n hi⟩
    intro n
    constructor
    · rintro ⟨hn,hng⟩
      exact (hqa n hn).mp hng
    · intro hn
      have hlt := hA n hn (i+1) (by omega) (by omega)
      exact ⟨hlt,(hqa n hlt).mpr hn⟩
  · apply terminalStage hD
    · intro n hn hnd hnG
      exact (hp n).mp (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hnd⟩,hnG⟩)
    · intro n hn hng hna
      classical
      have hnG : n∈G := Classical.byContradiction hng
      exact (hq n).mp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hnG,hna⟩,hn⟩)

end SwapOrbit
