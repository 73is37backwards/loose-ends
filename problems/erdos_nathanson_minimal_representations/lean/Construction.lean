module
public import problems.erdos_nathanson_minimal_representations.lean.Start
public import problems.erdos_nathanson_minimal_representations.lean.BaseTags
public import problems.erdos_nathanson_minimal_representations.lean.Marker
public import problems.erdos_nathanson_minimal_representations.lean.Terminal
@[expose] public section
namespace MinimalBasis

/-- The extension lemma has no assumptions about the finite prefix except
    those in `Stage`; in particular the element being scheduled is arbitrary. -/
theorem stage_extend (h k : ℕ) (hh : 3 ≤ h) (hk : 1 ≤ k) (e : Stage k)
    (a : ℕ) (ha : a ∈ e.A) : ∃ f : Stage (k+1), Extension h k e a f := by
  classical
  cases h with
  | zero => omega
  | succ s =>
    let h := s+1
    let R := nextBuffer h k e.P
    let m := Tags.count R k
    let I := Fin m
    have hpos : 0 < m := Nat.mul_pos (Nat.succ_pos _) hk
    let i0 : I := ⟨0,hpos⟩
    obtain ⟨b⟩ := lowBlock_nonempty e a R hh ha
    let S := Tags.tagged b.low b.B b.D m
    let W := Tags.w a b.c R k b.B b.D
    let u := Tags.data a b.c R k b.B b.D
    let V (i : I) := (u i).sum
    let Z := e.A.filter (· ≤ e.R)
    let start := e.P+e.R+1
    have hlow : b.low ⊆ S := Tags.tagged_subset ..
    have heS : e.A ⊆ S := b.keep.trans hlow
    have hDS (i : I) := Tags.data_spec (R:=R) (k:=k) (B:=b.B) (D:=b.D)
      (b.keep ha) b.cMem b.rc i
    have hLU : b.L < b.U := by
      have := b.shiftBound i0
      have := b.heavy
      omega
    have hSB : ∀ x ∈ S, x < b.U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact lt_of_le_of_lt (b.bound x hx) hLU
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        have hu := b.shiftBound i
        unfold Tags.tag
        omega
    have hWB (i : I) : W i < b.U := by
      have h := b.shiftBound i
      have := Tags.v_le (R:=R) (k:=k) i b.ac
      dsimp [W,Tags.w,Tags.tag]
      omega
    have hVB (i : I) : V i < b.U := by
      have h := b.shiftBound i
      have hsmall : Tags.smallTerm a b.c R k i ≤ b.c := by
        unfold Tags.smallTerm
        split
        · exact b.ac
        · rfl
      simp only [V,u,Tags.data,Tags.tag,Multiset.sum_cons,Multiset.sum_singleton]
      omega
    have hforced (i : I) : Witness.Forces (↑S) 2 (W i) a :=
      Tags.tagged_forced b.bound b.heavy b.holesBound b.holes b.ac b.sep i
    let p : MarkerPrefix h k e.R start a Z W V 2 := {
      A := S, U := b.U, shift := 0, bounded := hSB, hRU := b.after, h0 := heS e.zero,
      anchors := fun _ hz => ⟨(Finset.mem_filter.mp hz).2, heS (Finset.mem_filter.mp hz).1⟩,
      cardZ := e.anchors, smallW := fun i => by simpa using hWB i,
      smallV := fun i => by simpa using hVB i, forced := fun i => by simpa using hforced i,
      represented := fun i => ⟨u i,(hDS i).1,by simp [V],(hDS i).2.2⟩,
      coverage := fun n hn hi => (b.covered n (by dsimp [start] at hn; omega) hi).mono hlow }
    have hs2 : 2 ≤ s := by omega
    have hl : 2+(s-2)<h := by dsimp [h]; omega
    obtain ⟨q,hU,hSub,_,hag⟩ := markerLayers p (by dsimp [h]; omega) (s-2) hl
    have hlen : 2+(s-2)=s := by omega
    let z (i : I) := W i+q.shift
    let t (i : I) := Classical.choose (q.represented i)
    have ht (i : I) := Classical.choose_spec (q.represented i)
    have hWI : Function.Injective W := Tags.w_injective b.ac b.sep
    have hZI : Function.Injective z := by
      intro i j hc; apply hWI; dsimp [z] at hc; omega
    have hSq : S ⊆ q.A := hSub
    refine finishTerminal e q.A z t (by omega) rfl q.bounded (heS.trans hSq)
      (hSq (hlow b.nextPoint)) ?_ ?_ q.smallW hZI ?_ ?_ ?_ ?_
    · intro x hx hxe
      have hbound := b.oldBound
      have hS : x ∈ S := hag x (show x < b.U by omega) hxe
      apply b.agree x hx
      have := b.heavy
      exact Tags.tagged_agrees (by omega : b.L < b.B) x (by omega) hS
    · intro n hn hnu
      exact q.coverage n (show e.P+e.R+1 ≤ n by omega) hnu
    · intro i
      exact (ht i).1.trans hlen
    · intro i
      have hb := (hDS i).2.1
      have hh := (ht i).2.1
      change (t i).sum=V i+q.shift at hh
      change V i+R=W i+Tags.row i at hb
      dsimp only [z]
      omega
    · exact fun i => (ht i).2.2
    · intro i
      simpa only [hlen] using q.forced i

end MinimalBasis
