module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCGood
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace LSZTightCycles.ShortCycle

/-- Physical transition positions strictly after start, for a given gap length. -/
def ccArc (n start len : ℕ) : List ℕ :=
  (List.range len).map (fun x => (start+1+x)%n)

theorem ccArc_length (n start len : ℕ) : (ccArc n start len).length=len := by
  simp [ccArc]

theorem ccArc_nodup (n start len : ℕ) (hlen : len≤n) :
    (ccArc n start len).Nodup := by
  unfold ccArc
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy he
  have hx' : x<n := (List.mem_range.mp hx).trans_le hlen
  have hy' : y<n := (List.mem_range.mp hy).trans_le hlen
  have H : Nat.ModEq n (start+1+x) (start+1+y) := he
  have H' := Nat.ModEq.add_left_cancel' (start+1) H
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using H'

theorem ccArc_mem_lt (n start len : ℕ) (hn : 0<n) {i : ℕ}
    (hi : i∈ccArc n start len) : i<n := by
  unfold ccArc at hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ hn

def ccUPos (k r s : ℕ) : List ℕ :=
  ccArc (ccN k r) (ccPhys k r (s-1)) (ccN k r-ccDist k r s-1)

def ccVPos (k r s : ℕ) : List ℕ :=
  ccArc (ccN k r) r (ccDist k r s-1)

noncomputable def ccRankArg (k r s i : ℕ) : ℕ :=
  let t := ccUnphys k r i
  if t<s-1 then s-t-1 else t+1

theorem ccRankArg_inj (k r s i j : ℕ) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hi : i<ccN k r) (hj : j<ccN k r)
    (he : ccRankArg k r s i=ccRankArg k r s j) : i=j := by
  have h : ccUnphys k r i=ccUnphys k r j := by
    change (if ccUnphys k r i<s-1 then s-ccUnphys k r i-1 else ccUnphys k r i+1) =
      (if ccUnphys k r j<s-1 then s-ccUnphys k r j-1 else ccUnphys k r j+1) at he
    split_ifs at he <;> omega
  have H := congrArg (ccPhys k r) h
  rwa [cc_phys_unphys k r i hr hc hi,cc_phys_unphys k r j hr hc hj] at H

theorem ccRankArg_pos (k r s i : ℕ) : 1≤ccRankArg k r s i := by
  change 1≤(if ccUnphys k r i<s-1 then s-ccUnphys k r i-1 else ccUnphys k r i+1)
  split_ifs <;> omega

/-- At most two occurrences of every diagonal rank, in any injective physical
position list. This permits reflected diagonal words and cyclic gaps alike. -/
theorem ccArg_word_count (k r s : ℕ) (hk : 3≤k) (hr : 2≤r) (hle : r≤k+1)
    (hc : Nat.Coprime k (ccN k r)) (P : List ℕ) (hP : P.Nodup)
    (hpos : ∀ i∈P, i<ccN k r) :
    ∀ a, (P.map (fun i => ccF k r (ccRankArg k r s i))).count a≤2 := by
  have hn : (P.map (ccRankArg k r s)).Nodup :=
    List.Nodup.map_on (fun i hi j hj he => ccRankArg_inj k r s i j hr hc
      (hpos i hi) (hpos j hj) he) hP
  simpa [List.map_map,Function.comp_def] using ccF_word_count k r hk hr hle _ hn

theorem ccUPos_length (k r s : ℕ) : (ccUPos k r s).length=ccN k r-ccDist k r s-1 :=
  ccArc_length _ _ _

theorem ccVPos_length (k r s : ℕ) : (ccVPos k r s).length=ccDist k r s-1 :=
  ccArc_length _ _ _

theorem ccUPos_nodup (k r s : ℕ) : (ccUPos k r s).Nodup :=
  ccArc_nodup _ _ _ (by omega)

theorem ccVPos_nodup (k r s : ℕ) (hr : 2≤r) : (ccVPos k r s).Nodup :=
  ccArc_nodup _ _ _ (by have H := cc_phys_lt k r s hr;unfold ccDist;omega)

end LSZTightCycles.ShortCycle
