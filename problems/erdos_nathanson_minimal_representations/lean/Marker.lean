module
public import problems.erdos_nathanson_minimal_representations.lean.Coverage
public import problems.erdos_nathanson_minimal_representations.lean.Parameters
public import problems.erdos_nathanson_minimal_representations.lean.Witness

@[expose] public section
namespace MinimalBasis
open Witness

/-- One lifted prefix. Both the forced targets and the represented targets are
translated by the very same marker. -/
structure MarkerPrefix {ι : Type*} (h k R start a : ℕ) (Z : Finset ℕ)
    (w v : ι → ℕ) (s : ℕ) where
  A : Finset ℕ
  U : ℕ
  shift : ℕ
  bounded : ∀ x ∈ A, x < U
  hRU : R < U
  h0 : 0 ∈ A
  anchors : ∀ z ∈ Z, z ≤ R ∧ z ∈ A
  cardZ : k ≤ Z.card
  smallW : ∀ i, w i + shift < U
  smallV : ∀ i, v i + shift < U
  forced : ∀ i, Forces (↑A) s (w i + shift) a
  represented : ∀ i, ∃ t, Rep (↑A) s (v i + shift) t
  coverage : ∀ n, start ≤ n → n ≤ U+R → AtLeastReps (↑A) h n k

/-- Fill a new dense interval, then add a single marker before the next gap.
Every small forced representation still lies in the old finite prefix. -/
theorem markerLayer {ι : Type*} {h k R start a s : ℕ} {Z : Finset ℕ}
    {w v : ι → ℕ} (p : MarkerPrefix h k R start a Z w v s)
    (hh : 2 ≤ h) (hs : s+1 < h) :
    ∃ p' : MarkerPrefix h k R start a Z w v (s+1),
      p.U < p'.U ∧ p.A ⊆ p'.A ∧ p.shift ≤ p'.shift ∧
      ∀ x < p.U, x ∈ p'.A → x ∈ p.A := by
  classical
  let width := p.U + R + h * ((h-1)*k+h) + 1
  let lower := h * (p.U+k+2) + R + p.U
  obtain ⟨L,H,hL,hw,hhL,hHL⟩ := gap_scale (h:=h) (by omega) lower width
  let B := insert H (p.A ∪ Finset.Icc p.U L)
  let U' := H+p.U
  have hL0 : p.U < L := by dsimp [lower] at hL; omega
  have hUL : p.U < H := by
    have hm := Nat.le_mul_of_pos_left L (show 0<h-1 from by omega)
    dsimp [width] at hhL
    omega
  have hLH : L < H := by
    have hm := Nat.le_mul_of_pos_left L (show 0<h-1 from by omega)
    omega
  have hBU : ∀ x ∈ B, x < U' := by
    intro x hx
    simp only [B,Finset.mem_insert,Finset.mem_union,Finset.mem_Icc] at hx
    dsimp [U']
    rcases hx with rfl | ha | ⟨_,hl⟩
    · have hp := p.hRU; omega
    · have hp := p.bounded x ha; omega
    · omega
  have hAB : p.A ⊆ B := by
    intro x hx
    simp [B,hx]
  have agree : ∀ x < p.U, x ∈ B → x ∈ p.A := by
    intro x hx hb
    simp only [B,Finset.mem_insert,Finset.mem_union,Finset.mem_Icc] at hb
    rcases hb with rfl | hb | ⟨hb,_⟩
    · omega
    · exact hb
    · omega
  have liftforce (i : ι) : Forces (↑B) (s+1) (w i + (p.shift+H)) a := by
    have old : Forces (↑B) s (w i+p.shift) a := by
      intro t ht
      apply p.forced i t
      refine ⟨ht.1,ht.2.1,?_⟩
      intro x hx
      exact agree x (lt_of_le_of_lt (rep_mem_le ht hx) (p.smallW i)) (ht.2.2 x hx)
    have hb : Band (↑B) L (H+(w i+p.shift)) (fun _ : Unit => H) := by
      intro x hx hxl _
      change x ∈ B at hx
      simp only [B,Finset.mem_insert,Finset.mem_union,Finset.mem_Icc] at hx
      rcases hx with rfl | ha | ⟨_,hl⟩
      · exact ⟨(),rfl⟩
      · have hp := p.bounded x ha; omega
      · omega
    have hsL := Nat.mul_le_mul_right L (show s+1 ≤ h-1 from by omega)
    have he : w i+(p.shift+H) = H+(w i+p.shift) := by omega
    rw [he]
    exact Witness.marker (by omega) hb old
  have liftrep (i : ι) : ∃ t, Rep (↑B) (s+1) (v i + (p.shift+H)) t := by
    obtain ⟨t,ht⟩ := p.represented i
    refine ⟨H ::ₘ t, ?_, ?_, ?_⟩
    · simp [ht.1]
    · simp [ht.2.1]; omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · simp [B]
      · exact hAB (ht.2.2 x hx)
  have hcover : ∀ n, start ≤ n → n ≤ U'+R → AtLeastReps (↑B) h n k := by
    intro n hn hnu
    by_cases hnp : n ≤ p.U+R
    · exact (p.coverage n hn hnp).mono hAB
    have hhi : n ≤ h*L-h*((h-1)*(2*0+k)+h) := by
      simp only [mul_zero,zero_add]
      dsimp [width] at hHL
      dsimp [U'] at hnu
      omega
    apply intervalCoverage Z ∅ hh p.cardZ (hAB p.h0) (fun z hz => ⟨(p.anchors z hz).1,hAB (p.anchors z hz).2⟩) p.hRU (show (∅ : Finset ℕ).card ≤ 0 by simp) _ _ (by omega) hhi
    · intro x hx hx'
      change x ∈ B
      simp only [mul_zero,zero_add] at hx'
      dsimp [lower] at hL
      simp [B,hx,show x≤L by omega]
    · intro x hx hx' _
      change x ∈ B
      simp [B,hx,hx']
  have hpRU : R < U' := by dsimp [U']; have hp := p.hRU; omega
  have hw' : ∀ i, w i+(p.shift+H) < U' := by
    intro i; have hp := p.smallW i; dsimp [U']; omega
  have hv' : ∀ i, v i+(p.shift+H) < U' := by
    intro i; have hp := p.smallV i; dsimp [U']; omega
  let p' : MarkerPrefix h k R start a Z w v (s+1) :=
    ⟨B,U',p.shift+H,hBU,hpRU,hAB p.h0,fun z hz=>⟨(p.anchors z hz).1,hAB (p.anchors z hz).2⟩,
      p.cardZ,hw',hv',liftforce,liftrep,hcover⟩
  refine ⟨p', ?_, hAB, ?_, agree⟩
  · change p.U < H+p.U; omega
  · change p.shift ≤ p.shift+H; omega

/-- Iterate the layer construction without losing the original prefix. -/
theorem markerLayers {ι : Type*} {h k R start a s : ℕ} {Z : Finset ℕ}
    {w v : ι → ℕ} (p : MarkerPrefix h k R start a Z w v s)
    (hh : 2 ≤ h) (l : ℕ) (hl : s+l < h) :
    ∃ p' : MarkerPrefix h k R start a Z w v (s+l),
      p.U ≤ p'.U ∧ p.A ⊆ p'.A ∧ p.shift ≤ p'.shift ∧
      ∀ x < p.U, x ∈ p'.A → x ∈ p.A := by
  induction l with
  | zero => exact ⟨p,le_rfl,Finset.Subset.rfl,le_rfl,fun _ _ hx=>hx⟩
  | succ l ih =>
    obtain ⟨q,hU,hA,hshift,hagree⟩ := ih (by omega)
    obtain ⟨p',hU',hA',hshift',hagree'⟩ := markerLayer q hh (by omega)
    exact ⟨p',hU.trans hU'.le,hA.trans hA',hshift.trans hshift',
      fun x hx hx' => hagree x hx (hagree' x (lt_of_lt_of_le hx hU) hx')⟩

end MinimalBasis
