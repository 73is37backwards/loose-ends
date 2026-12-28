module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallPieces
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle

/-- All pieces in this list are ordered along the chain direction. -/
def fsSmallFillerPieces (d N K L : ℕ) (p : FSSmallParams) : List (List ℕ) :=
  [fsSmallF1 d N K p,fsSmallFB d N K p]++
  (List.range' 2 (d-2)).map (fun c=>fsSegment d N K c (fsSmallNeutralPhase K L p c) N)++
  [fsSmallF2 d N K p]

theorem fsSmallFillerPieces_flatten (d N K L : ℕ) (p : FSSmallParams) :
    (fsSmallFillerPieces d N K L p).flatten=fsSmallFiller d N K L p := by
  simp [fsSmallFillerPieces,fsSmallFiller,fsSmallNeutral,List.flatMap,List.append_assoc]

/-- Every location between pieces, as a prefix length. -/
def fsBlockBoundary (B : List (List ℕ)) (t : ℕ) : Prop :=
  ∃ q  ≤  B.length,t=(B.take q).flatten.length

theorem fsBlockBoundary_zero (B : List (List ℕ)) : fsBlockBoundary B 0 := by
  exact ⟨0,by omega,by simp⟩
theorem fsBlockBoundary_length (B : List (List ℕ)) : fsBlockBoundary B B.flatten.length := by
  exact ⟨B.length,by omega,by simp⟩

theorem fsBlockBoundary_tail {A : List ℕ} {B : List (List ℕ)} {t : ℕ}
    (h : fsBlockBoundary B t) : fsBlockBoundary (A::B) (A.length+t) := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q+1,by simpa using Nat.succ_le_succ hq,by simp⟩

theorem fsBlockBoundary_head (A : List ℕ) (B : List (List ℕ)) :
    fsBlockBoundary (A::B) A.length := by
  exact ⟨1,by simp,by simp⟩

/-- Crossing a physical chain successor within a piece is also adjacency in
the flattened absolute-order list, unless the successor crosses a boundary. -/
theorem fsBlockSucc {B : List (List ℕ)} (f : ℕ→ℕ)
    (hB : ∀ A∈B,∀ i (hi : i+1 < A.length), f (A[i]'(by omega))=A[i+1])
    (q : ℕ) (hq : q+1 < B.flatten.length) (h : ¬fsBlockBoundary B (q+1)) :
    f (B.flatten[q]'(by omega))=B.flatten[q+1] := by
  induction B generalizing q with
  | nil => simp at hq
  | cons A B ih =>
    have hA := hB A (by simp)
    have hB' : ∀ C∈B,∀ i (hi : i+1 < C.length), f (C[i]'(by omega))=C[i+1] :=
      fun C hC i hi=>hB C (by simp [hC]) i hi
    have H : (A::B).flatten=A++B.flatten := by rfl
    by_cases hqa : q+1 < A.length
    · simpa only [H,List.getElem_append_left (by omega : q < A.length),List.getElem_append_left hqa] using hA q hqa
    · have hqA : A.length ≤ q := by
        by_contra! hh
        have E : q+1=A.length := by omega
        exact h (E ▸ fsBlockBoundary_head A B)
      have hqB : q-A.length+1 < B.flatten.length := by
        rw [H,List.length_append] at hq
        omega
      have hno : ¬fsBlockBoundary B (q-A.length+1) := by
        intro he
        have HH := fsBlockBoundary_tail (A:=A) he
        have E : A.length+(q-A.length+1)=q+1 := by omega
        rw [E] at HH
        exact h HH
      have E : q+1-A.length=q-A.length+1 := by omega
      simpa only [H,List.getElem_append_right hqA,
        List.getElem_append_right (by omega : A.length ≤ q+1),E] using ih hB' (q-A.length) hqB hno

theorem fsSegment_successor {d N K c a m : ℕ} (hN : 0 < N) (hc : c < d)
    (q : ℕ) (hq : q+1 < (fsSegment d N K c a m).length) :
    ((fsSegment d N K c a m)[q]'(by omega)+d*K)%(d*N)=(fsSegment d N K c a m)[q+1] := by
  simp only [fsSegment,List.getElem_map,List.getElem_range]
  exact (fsChain_succ (K:=K) (a:=a) (t:=q) hN hc).symm

theorem fsSmallFillerPieces_successor {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2 ≤ d) (hN : 0 < N) :
    ∀ A∈fsSmallFillerPieces d N K L p, ∀ q (hq : q+1 < A.length),
      (A[q]'(by omega)+d*K)%(d*N)=A[q+1] := by
  intro A hA q hq
  simp only [fsSmallFillerPieces,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hA
  rcases hA with ((hA|hA)|hA)|hA
  · subst A
    unfold fsSmallF1 at *
    exact fsSegment_successor hN (by omega : 0 < d) q hq
  · subst A
    unfold fsSmallFB at *
    exact fsSegment_successor hN (by omega : 1 < d) q hq
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hA
    rw [List.mem_range'_1] at hc
    exact fsSegment_successor hN (by omega : c < d) q hq
  · subst A
    unfold fsSmallF2 at *
    exact fsSegment_successor hN (by omega : 0 < d) q hq

theorem fsSmallFiller_successor {d N K L : ℕ} (p : FSSmallParams)
    (hd : 2 ≤ d) (hN : 0 < N) (q : ℕ)
    (hq : q+1 < (fsSmallFiller d N K L p).length)
    (h : ¬fsBlockBoundary (fsSmallFillerPieces d N K L p) (q+1)) :
    ((fsSmallFiller d N K L p)[q]'(by omega)+d*K)%(d*N)=(fsSmallFiller d N K L p)[q+1] := by
  have E := fsSmallFillerPieces_flatten d N K L p
  have H := fsBlockSucc (fun v=>(v+d*K)%(d*N)) (fsSmallFillerPieces_successor p hd hN) q
    (by simpa only [E] using hq) h
  simpa only [E] using H

end LSZTightCycles.GeneralCycle
