module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainGeometry
@[expose] public section
namespace LSZTightCycles.ShortCycle

open Finset

def fsSegmentCount (d N K c a m i : ℕ) : ℕ :=
  ((range m).filter (fun t => fsInWindow (d*N) (d*K) i (fsChain d N K c a t))).card

def fsMechanical (N K x m : ℕ) : ℕ :=
  ((range m).filter (fun t => N≤(x+t*K)%N+K)).card

theorem fsMechanical_exact {N K : ℕ} (hN : 0<N) (hK : K<N) (x m : ℕ) :
    fsMechanical N K x m+x/N=(x+m*K)/N := by
  induction m with
  | zero => simp [fsMechanical]
  | succ m ih =>
    rw [fsMechanical,range_add_one,filter_insert]
    have hnmem : m∉(range m).filter (fun t => N≤(x+t*K)%N+K) := by simp
    rw [Nat.succ_mul,←add_assoc,Nat.add_div hN,Nat.div_eq_of_lt hK,
      Nat.mod_eq_of_lt hK,Nat.add_zero]
    by_cases H : N≤(x+m*K)%N+K
    · simp only [H,ite_true,Finset.card_insert_of_notMem hnmem]
      change fsMechanical N K x m+1+x/N=(x+m*K)/N+1
      omega
    · simp only [H,ite_false,Nat.add_zero]
      exact ih

theorem fsMechanical_bounds {N K : ℕ} (hN : 0<N) (hK : K<N) (x m : ℕ) :
    m*K/N≤fsMechanical N K x m ∧ fsMechanical N K x m≤ m*K/N+1 := by
  have H := fsMechanical_exact hN hK x m
  rw [Nat.add_div hN] at H
  split_ifs at H <;> omega

theorem fsMechanical_full {N K : ℕ} (hN : 0<N) (hK : K<N) (x : ℕ) :
    fsMechanical N K x N=K := by
  have H := fsMechanical_exact hN hK x N
  rw [Nat.add_mul_div_left _ _ hN] at H
  omega

theorem fsMechanical_rotate {N K u s : ℕ} (hN : 0<N) (hK : K<N) (hs : s≤N) :
    (u+N-s)%N<K ↔ N≤(u+(2*N-s-K))%N+K := by
  let y := (u+N-s)%N
  have hy : y<N := Nat.mod_lt _ hN
  have E : u+(2*N-s-K)=(u+N-s)+(N-K) := by omega
  rw [E,←Nat.mod_add_mod]
  change y<K ↔ N≤(y+(N-K))%N+K
  by_cases H : y<K
  · rw [Nat.mod_eq_of_lt (by omega : y+(N-K)<N)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : N≤y+(N-K)),
      Nat.mod_eq_of_lt (by omega : y+(N-K)-N<N)]
    omega

theorem fsSegment_eq_mechanical {d N K c a m i : ℕ} (hN : 0<N)
    (hK : K<N) (hc : c<d) (hi : i<d*N) :
    fsSegmentCount d N K c a m i=
      fsMechanical N K (a+(2*N-fsStart (i/d) (i%d) c-K)) m := by
  have hd : 0<d := by omega
  have hq : i/d<N := (Nat.div_lt_iff_lt_mul hd).2 (by simpa [mul_comm] using hi)
  have hs : fsStart (i/d) (i%d) c≤N := by unfold fsStart; split_ifs <;> omega
  unfold fsSegmentCount fsMechanical
  congr 1
  ext t
  rw [mem_filter,mem_filter,fs_window_chain hN hc hi,fsMechanical_rotate hN hK hs,
      Nat.mod_add_mod]
  rw [add_right_comm a (t*K)]

theorem fsSegment_bounds {d N K c a m i : ℕ} (hN : 0<N) (hK : K<N)
    (hc : c<d) (hi : i<d*N) :
    m*K/N≤fsSegmentCount d N K c a m i ∧
    fsSegmentCount d N K c a m i≤ m*K/N+1 := by
  rw [fsSegment_eq_mechanical hN hK hc hi]
  exact fsMechanical_bounds hN hK _ _

theorem fsSegment_balance {d N K c a m i j : ℕ} (hN : 0<N) (hK : K<N)
    (hc : c<d) (hi : i<d*N) (hj : j<d*N) :
    fsSegmentCount d N K c a m i≤fsSegmentCount d N K c a m j+1 ∧
    fsSegmentCount d N K c a m j≤fsSegmentCount d N K c a m i+1 := by
  obtain ⟨H1,H2⟩ := fsSegment_bounds (a:=a) (m:=m) hN hK hc hi
  obtain ⟨H3,H4⟩ := fsSegment_bounds (a:=a) (m:=m) hN hK hc hj
  omega

theorem fsSegment_full {d N K c a i : ℕ} (hN : 0<N) (hK : K<N)
    (hc : c<d) (hi : i<d*N) :
    fsSegmentCount d N K c a N i=K := by
  rw [fsSegment_eq_mechanical hN hK hc hi]
  exact fsMechanical_full hN hK _

end LSZTightCycles.ShortCycle
