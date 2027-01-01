module
public import problems.chouinard_graphical_balanced.lean.VertexBound
public import problems.chouinard_graphical_balanced.lean.TestFinish
public import problems.chouinard_graphical_balanced.lean.MixedBound
public import problems.chouinard_graphical_balanced.lean.Matching
@[expose] public section
namespace Chouinard
open Finset
open scoped Classical

/-- Explicit terminal strength bound using a reconstructed vertex bound and
Chee’s test graph. -/
def terminalCapLinear (lam : ℕ) := 3920*lam*(lam+2)+16*(lam+3)+72

def complementCapLinear (lam : ℕ) := max lam ((4*terminalCapLinear lam+16*(lam+3)).choose 2)

theorem terminal_bound_linear
    {n t lam : ℕ} {D : Finset (Graph n)} (hD : NontrivialGraphicalDesign n t lam D)
    (ht : 2≤t) (htn : t≤n) (hlam : 0<lam) (hN : t≤n.choose 2) : t≤terminalCapLinear lam := by
  by_contra! hbad
  have ht72 : 72≤t := by unfold terminalCapLinear at hbad; omega
  have htl : 16*(lam+3)≤t := by unfold terminalCapLinear at hbad; omega
  have hnn := vertex_linear_bound hD ht hlam hN
  obtain ⟨T,htT,horbit⟩ := published_test_graph n t ht72 htn
  have hstrength := hD.strength T htT
  have hpositive : 0<(D.filter (T⊆·)).card := by omega
  obtain ⟨B,hB0⟩ := Finset.card_pos.mp hpositive
  obtain ⟨hB,hTB⟩ := Finset.mem_filter.mp hB0
  have hs := (hD.blockSize B hB).1
  have he : ¬B⊆T := by
    intro hb; have hb' := card_le_card hb; omega
  obtain ⟨e,heB,heT⟩ := Finset.not_subset.mp he
  have h1 := (horbit e heT).trans (Nat.mul_le_mul_left 784 (orbit_mixed hD T B htT hB hTB e heB heT))
  have h2 := local_excess_bound hD hB
  have h3 : B.card-t ≤ (lam+2)*n := by omega
  have h4 : n≤5*t := by omega
  have hb : lam*(B.card-t) ≤ lam*((lam+2)*(5*t)) :=
    Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ h4))
  have hh : t*t≤(3920*lam*(lam+2))*t := by
    calc
      t*t ≤ 784*(lam*(B.card-t)) := h1
      _ ≤ 784*(lam*((lam+2)*(5*t))) := Nat.mul_le_mul_left _ hb
      _ = (3920*lam*(lam+2))*t := by ring
  have hb' := Nat.le_of_mul_le_mul_right hh (show 0<t by omega)
  unfold terminalCapLinear at hbad
  omega

theorem bounded_complement_linear
    {n t lam : ℕ} {D : Finset (Graph n)} (hD : NontrivialGraphicalDesign n t lam D)
    (ht : 2≤t) (hlam : 0<lam) : n.choose 2-t ≤ complementCapLinear lam := by
  rcases descent hD ht with h|⟨m,s,E,hE,hs,hsn,he⟩
  · exact h.trans (le_max_left ..)
  · rw [he]
    by_cases hN : s≤m.choose 2
    · have hp := terminal_bound_linear hE hs hsn hlam hN
      have hm := vertex_linear_bound hE hs hlam hN
      have hmb : m≤4*terminalCapLinear lam+16*(lam+3) := by omega
      exact (Nat.sub_le ..).trans ((Nat.choose_le_choose 2 hmb).trans (le_max_right ..))
    · omega


/-- For sufficiently many vertices the residual size cannot exceed the index. -/
theorem eventual_complement_le_index_linear
    {n t lam : ℕ} {D : Finset (Graph n)} (hD : NontrivialGraphicalDesign n t lam D)
    (ht : 2≤t) (hlam : 0<lam) (hn : 2*complementCapLinear lam≤n) : n.choose 2-t ≤ lam := by
  by_cases hN : t≤n.choose 2
  · have hb := bounded_complement_linear hD ht hlam
    exact matching_complement_bound hD hlam (by omega) (by omega)
  · omega

end Chouinard
