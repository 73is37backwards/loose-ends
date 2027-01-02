module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
@[expose] public section

namespace ERSDiameterFour
open SimpleGraph Finset

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finite graph balls, starting from an arbitrary set of vertices. -/
def reachBall (A : Finset V) : ℕ → Finset V
| 0 => A
| n+1 => reachBall A n ∪ (reachBall A n).biUnion (fun v => G.neighborFinset v)

def reachLayer (A : Finset V) (n : ℕ) : Finset V := reachBall G A (n+1) \ reachBall G A n

theorem ball_step_subset (A : Finset V) (n : ℕ) : reachBall G A n ⊆ reachBall G A (n+1) := by
  simp [reachBall]

theorem ball_mono (A : Finset V) : Monotone (reachBall G A) := monotone_nat_of_le_succ (ball_step_subset G A)

theorem mem_ball_step {A : Finset V} {n : ℕ} {u v : V} (hu : u∈reachBall G A n) (hv : G.Adj u v) : v∈reachBall G A (n+1) := by
  simp only [reachBall,mem_union,mem_biUnion,G.mem_neighborFinset]
  exact Or.inr ⟨u,hu,hv⟩

theorem walk_mem_ball_from {A : Finset V} {u v : V} {i : ℕ} (w : G.Walk u v) (hu : u∈reachBall G A i) : v∈reachBall G A (i+w.length) := by
  induction w generalizing i with
  | nil => simpa using hu
  | @cons u u' v h w ih =>
    have hs := mem_ball_step G hu h
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (i:=i+1) hs

theorem walk_mem_ball {A : Finset V} {u v : V} (w : G.Walk u v) (hu : u∈A) : v∈reachBall G A w.length := by
  simpa using walk_mem_ball_from G (i:=0) w hu

theorem layer_neighbor_previous {A : Finset V} {n : ℕ} {v : V} (hv : v∈reachLayer G A n) :
    ∃ u∈reachBall G A n, G.Adj v u := by
  simp only [reachLayer,mem_sdiff,reachBall,mem_union,mem_biUnion,G.mem_neighborFinset] at hv
  rcases hv.1 with h|⟨u,hu,hvu⟩
  · exact (hv.2 h).elim
  · exact ⟨u,hu,hvu.symm⟩

theorem layer_next_subset {A : Finset V} {n : ℕ} : reachLayer G A (n+1) ⊆
    (reachLayer G A n).biUnion fun v => G.neighborFinset v \ reachBall G A (n+1) := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := layer_neighbor_previous G hx
  have hyold : y∉reachBall G A n := by
    intro hy'
    exact (mem_sdiff.mp hx).2 (mem_ball_step G hy' hyx.symm)
  exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,hyold⟩,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hyx.symm,(mem_sdiff.mp hx).2⟩⟩

theorem layer_zero_card (A : Finset V) : (reachLayer G A 0).card ≤ ∑ v∈A,G.degree v := by
  have hs : reachLayer G A 0 ⊆ A.biUnion (fun v => G.neighborFinset v) := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := layer_neighbor_previous G hx
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr hyx.symm⟩
  exact (card_le_card hs).trans (by simpa [G.card_neighborFinset_eq_degree] using (card_biUnion_le : (A.biUnion (fun v => G.neighborFinset v)).card ≤ ∑ v∈A,(G.neighborFinset v).card))

theorem layer_growth {A : Finset V} {n D : ℕ} (hD : 0<D)
    (hdeg : ∀ v∈reachLayer G A n,G.degree v≤D) :
    (reachLayer G A (n+1)).card ≤ (reachLayer G A n).card*(D-1) := by
  have hcard := (card_le_card (layer_next_subset G (A:=A) (n:=n))).trans card_biUnion_le
  have hparts : ∀ v∈reachLayer G A n,(G.neighborFinset v \ reachBall G A (n+1)).card ≤ D-1 := by
    intro v hv
    obtain ⟨u,hu,hvu⟩ := layer_neighbor_previous G hv
    have hu' := ball_step_subset G A n hu
    have huN : u∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hvu
    have hsub : G.neighborFinset v \ reachBall G A (n+1) ⊆ (G.neighborFinset v).erase u := by
      intro x hx
      exact mem_erase.mpr ⟨by intro h; exact (mem_sdiff.mp hx).2 (h ▸ hu'),(mem_sdiff.mp hx).1⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem huN,G.card_neighborFinset_eq_degree] at h
    have hdv := hdeg v hv
    omega
  exact hcard.trans (by simpa using sum_le_sum hparts)

theorem ball_card_succ (A : Finset V) (n : ℕ) : (reachBall G A (n+1)).card = (reachBall G A n).card+(reachLayer G A n).card := by
  unfold reachLayer
  rw [card_sdiff_of_subset (ball_step_subset G A n)]
  have := card_le_card (ball_step_subset G A n)
  omega

theorem ball_two_card {k : ℕ} (hk : 0<k) (hd : ∀ v,G.degree v≤k) (u : V) :
    (reachBall G {u} 2).card ≤ 1+k+k*(k-1) := by
  have h0 := layer_zero_card G {u}
  simp only [sum_singleton] at h0
  have h1 := layer_growth G (A:={u}) (n:=0) hk (by intro v hv; exact hd v)
  rw [ball_card_succ G {u} 1,ball_card_succ G {u} 0]
  change 1 + (reachLayer G {u} 0).card + (reachLayer G {u} 1).card ≤ _
  have h0' := h0.trans (hd u)
  have h1' : (reachLayer G {u} 1).card ≤ k*(k-1) := h1.trans (Nat.mul_le_mul_right (k-1) h0')
  exact Nat.add_le_add (Nat.add_le_add_left h0' 1) h1'

theorem ball_four_degree_two_count {A : Finset V} (hdeg : ∀ v∉A,G.degree v≤2) :
    (reachBall G A 4).card ≤ A.card+4*(∑ v∈A,G.degree v) := by
  have hl (n : ℕ) : (reachLayer G A (n+1)).card ≤ (reachLayer G A n).card := by
    have h := layer_growth G (A:=A) (n:=n) (D:=2) (by decide) (by
      intro v hv
      apply hdeg v
      intro ha
      exact (mem_sdiff.mp hv).2 ((ball_mono G A (Nat.zero_le n)) ha))
    simpa using h
  have h0 := layer_zero_card G A
  have h1 : (reachLayer G A 1).card ≤ (reachLayer G A 0).card := hl 0
  have h2 : (reachLayer G A 2).card ≤ (reachLayer G A 1).card := hl 1
  have h3 : (reachLayer G A 3).card ≤ (reachLayer G A 2).card := hl 2
  rw [ball_card_succ G A 3,ball_card_succ G A 2,ball_card_succ G A 1,ball_card_succ G A 0]
  change A.card+(reachLayer G A 0).card+(reachLayer G A 1).card+(reachLayer G A 2).card+(reachLayer G A 3).card ≤ _
  omega

theorem ball_four_eq_univ {A : Finset V} (hA : A.Nonempty)
    (hd : ∀ u v, ∃ w:G.Walk u v,w.length≤4) : reachBall G A 4=univ := by
  obtain ⟨u,hu⟩ := hA
  apply eq_univ_of_forall
  intro v
  obtain ⟨w,hw⟩ := hd u v
  exact (ball_mono G A hw) (walk_mem_ball G w hu)

end
end ERSDiameterFour
