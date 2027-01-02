module
public import problems.erdos_renyi_sos_diameter_four.lean.Defs
public import problems.erdos_renyi_sos_diameter_four.lean.Layers
@[expose] public section

namespace ERSDiameterFour
open SimpleGraph Finset
noncomputable section

/-- A finite minimum-degree-two graph of diameter at most four, with at least
ten vertices, has at most 26 times its cyclomatic surplus. -/
theorem degree_two_core_bound {W:Type*} [Fintype W] [DecidableEq W]
    (H:SimpleGraph W) [DecidableRel H.Adj] {r:ℕ}
    (hn:10≤Fintype.card W)
    (hd:∀v,2≤H.degree v)
    (hr:ecard H+1=Fintype.card W+r)
    (hdiam:∀u v,∃p:H.Walk u v,p.length≤4) :
    Fintype.card W+26≤26*r := by
  let A:Finset W:=univ.filter (fun v=>3≤H.degree v)
  have hA : A.Nonempty := by
    by_contra he
    have hAe : A=∅ := not_nonempty_iff_eq_empty.mp he
    have hdeg : ∀v,H.degree v≤2 := by
      intro v
      have hh : v∉A := by simp [hAe]
      simp [A] at hh
      omega
    let _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let w : W := Classical.choice inferInstance
    have hb:=ball_four_degree_two_count H (A:={w}) (fun v _=>hdeg v)
    rw [ball_four_eq_univ H (A:={w}) (singleton_nonempty w) hdiam,card_univ,sum_singleton,card_singleton] at hb
    have h:=hdeg w
    omega
  have hAd : ∀v∈A,3≤H.degree v := by simp [A]
  have hAd' : ∀v∉A,H.degree v≤2 := by
    intro v hv
    simp [A] at hv
    omega
  have hsum : ∑ v:W,H.degree v = 2*ecard H := by rw [H.sum_degrees_eq_twice_card_edges,ecard_eq_card_edgeFinset]
  have hdiff : ∑ v ∈ (univ : Finset W)\A,H.degree v = 2*((univ : Finset W)\A).card := by
    calc
      _ = ∑ v ∈ (univ : Finset W)\A,2 := by
        apply sum_congr rfl
        intro v hv
        exact le_antisymm (hAd' v (mem_sdiff.mp hv).2) (hd v)
      _=2*((univ : Finset W)\A).card := by simp [Nat.mul_comm]
  have hsplit : (∑v∈A,H.degree v)+2*((univ : Finset W)\A).card=2*ecard H := by
    rw [←hdiff,add_comm]
    exact (sum_sdiff (subset_univ A)).trans hsum
  have hcard : ((univ:Finset W)\A).card+A.card=Fintype.card W := by
    rw[card_sdiff_of_subset (subset_univ A),card_univ]
    have h:=A.card_le_univ
    omega
  have hlower : 3*A.card ≤ ∑ v∈A,H.degree v := by
    simpa [Nat.mul_comm] using (sum_le_sum hAd : (∑v∈A,3)≤_)
  have ha : A.card+2≤2*r := by omega
  have hs : (∑v∈A,H.degree v)+6≤6*r := by omega
  have hb:=ball_four_degree_two_count H hAd'
  rw[ball_four_eq_univ H hA hdiam,card_univ] at hb
  omega

end
end ERSDiameterFour
