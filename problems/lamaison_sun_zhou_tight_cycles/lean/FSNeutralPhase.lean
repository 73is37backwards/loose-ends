module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSChainGeometry
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSSmallCounting
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle Finset

def fsNeutralWrap (d N L off c : ℕ) : ℕ :=
  fsPhys d N c (off+c*(4*L+2))

theorem fsNeutralWrap_inj {d N L c a b : ℕ} (hc : c<d)
    (ha : a<N) (hb : b<N)
    (he : fsNeutralWrap d N L a c=fsNeutralWrap d N L b c) : a=b := by
  have H := congrArg (· /d) he
  rw [fsNeutralWrap,fsPhys_div hc,fsNeutralWrap,fsPhys_div hc] at H
  have H' : a ≡ b [MOD N] :=
    Nat.ModEq.add_right_cancel' _ H
  simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using H'

theorem fsNeutralWrap_forward {d N L off c c' : ℕ} (hN : 0<N)
    (hc : c≤c') (hc' : c'<d) :
    fsNeutralWrap d N L off c'=
      (fsNeutralWrap d N L off c+d*((c'-c)*(4*L+2))+(c'-c))%(d*N) := by
  let m := (c'-c)*(4*L+2)
  have he : off+c'*(4*L+2)=off+c*(4*L+2)+m := by
    have H := congrArg (· *(4*L+2)) (Nat.add_sub_of_le hc)
    rw [add_mul] at H
    dsimp [m]
    omega
  unfold fsNeutralWrap fsPhys
  rw [he]
  have E : d*((off+c*(4*L+2))%N)+c+d*m+(c'-c)
      =d*(((off+c*(4*L+2))%N)+m)+c' := by
    simp only [Nat.mul_add]
    omega
  change d*((off+c*(4*L+2)+m)%N)+c'=(d*((off+c*(4*L+2))%N)+c+d*m+(c'-c))%(d*N)
  rw [E,fs_mul_mod_add hN hc',Nat.mod_add_mod]

theorem fsCyclicBall_avoid_forward {n R x y a : ℕ} (hR : R<n) (_hx : x<n)
    (ha : a<n) (h1 : R<a) (h2 : R<n-a) (he : y=(x+a)%n) :
    y∉fsCyclicBall n R x := by
  intro H
  rcases mem_union.mp H with H|H
  · obtain ⟨t,ht,hty⟩ := mem_image.mp H
    have htR : t≤R := by simpa using Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [he] at hty
    have hh : t ≡ a [MOD n] := Nat.ModEq.add_left_cancel' x hty
    unfold Nat.ModEq at hh
    rw [Nat.mod_eq_of_lt (by omega : t<n),Nat.mod_eq_of_lt ha] at hh
    omega
  · obtain ⟨t,ht,hty⟩ := mem_image.mp H
    have htR : t≤R := by simpa using Nat.lt_succ_iff.mp (mem_range.mp ht)
    rw [he] at hty
    have E : x+n-t=x+(n-t) := by omega
    rw [E] at hty
    have hh : n-t ≡ a [MOD n] := Nat.ModEq.add_left_cancel' x hty
    unfold Nat.ModEq at hh
    by_cases hz : t=0
    · rw [hz,Nat.sub_zero,Nat.mod_self,Nat.mod_eq_of_lt ha] at hh
      omega
    · rw [Nat.mod_eq_of_lt (by omega : n-t<n),Nat.mod_eq_of_lt ha] at hh
      omega

theorem fsNeutralWrap_separated_lt {d N L off c c' : ℕ}
    (hspace : d*(4*L+2)<N) (hc : c<c') (hc' : c'<d) :
    fsNeutralWrap d N L off c'∉fsCyclicBall (d*N) (2*L) (fsNeutralWrap d N L off c) := by
  have hN : 0<N := by omega
  have hd : 0<d := by omega
  let m := (c'-c)*(4*L+2)
  let a := d*m+(c'-c)
  have hmlo : 4*L+2≤ m := by
    dsimp [m]
    calc
      4*L+2=1*(4*L+2) := by simp
      _≤_ := Nat.mul_le_mul_right _ (by omega)
  have hmhi : m+(4*L+2)<N := by
    dsimp [m]
    rw [←Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ (by omega : c'-c+1≤d)).trans_lt hspace
  have ha1 : 2*L<a := by
    have H := Nat.mul_le_mul_right m (by omega : 1≤d)
    simp only [one_mul] at H
    dsimp [a]
    omega
  have ha2 : a+2*L<d*N := by
    have H := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hmhi)
    rw [Nat.mul_succ,Nat.mul_add] at H
    have H' := Nat.mul_le_mul_right (4*L+2) (by omega : 1≤d)
    simp only [one_mul] at H'
    dsimp [a]
    omega
  apply fsCyclicBall_avoid_forward (a:=a) (by omega) (fsPhys_lt hN (hc.trans hc'))
      (by omega) ha1 (by omega)
  change fsNeutralWrap d N L off c' = (fsNeutralWrap d N L off c+(d*m+(c'-c)))%(d*N)
  rw [←Nat.add_assoc]
  exact fsNeutralWrap_forward hN hc.le hc'

theorem fsNeutralWrap_separated {d N L off c c' : ℕ}
    (hspace : d*(4*L+2)<N) (hc : c<d) (hc' : c'<d) (hne : c≠c') :
    fsNeutralWrap d N L off c'∉fsCyclicBall (d*N) (2*L) (fsNeutralWrap d N L off c) := by
  rcases lt_or_gt_of_ne hne with H|H
  · exact fsNeutralWrap_separated_lt hspace H hc'
  · intro hm
    have hN : 0<N := by omega
    have hR : 2*L<d*N := by
      have Hd := Nat.mul_le_mul_right N (by omega : 1≤d)
      have HS := Nat.mul_le_mul_right (4*L+2) (by omega : 1≤d)
      simp only [one_mul] at Hd HS
      omega
    exact fsNeutralWrap_separated_lt hspace H hc
      (fsCyclicBall_symm hR (fsPhys_lt hN hc) (fsPhys_lt hN hc') hm)

theorem fsNeutralWrap_off_exists {d N L : ℕ} {E : Finset ℕ}
    (hE : E.card≤7) (hbudget : 7*d*(4*L+2)<N) :
    ∃ off<N, ∀ c<d, ∀ e∈E,
      fsNeutralWrap d N L off c∉fsCyclicBall (d*N) (2*L) e := by
  let B := fsManyCyclicBalls (d*N) (2*L) E
  let bad (c : ℕ) := (range N).filter (fun off => fsNeutralWrap d N L off c∈B)
  let All := (range d).biUnion bad
  have hB := fsManyCyclicBalls_card (d*N) (2*L) E
  have HB : B.card≤7*(4*L+2) := by
    change B.card≤E.card*(2*(2*L+1)) at hB
    calc
      _ ≤ _ := hB
      _ ≤ _ := by gcongr; omega
  have hbad (c : ℕ) (hc : c∈range d) : (bad c).card≤7*(4*L+2) := by
    apply (fsBadPreimage_card (range N) B (fun off=>fsNeutralWrap d N L off c) ?_).trans HB
    intro a ha b hb he
    exact fsNeutralWrap_inj (mem_range.mp hc) (mem_range.mp ha) (mem_range.mp hb) he
  have hAll : All.card<N := by
    calc
      _ ≤ ∑ c∈range d,(bad c).card := card_biUnion_le
      _ ≤ ∑ _c∈range d,7*(4*L+2) := sum_le_sum hbad
      _ = 7*d*(4*L+2) := by simp; ring
      _ < N := hbudget
  have H : ¬ range N⊆All := by
    intro H
    have hc := card_le_card H
    rw [card_range] at hc
    omega
  obtain ⟨off,ho,hn⟩ := Finset.not_subset.mp H
  refine ⟨off,mem_range.mp ho,?_⟩
  intro c hc e he hbad'
  apply hn
  apply mem_biUnion.mpr
  refine ⟨c,mem_range.mpr hc,mem_filter.mpr ⟨ho,?_⟩⟩
  apply mem_biUnion.mpr
  exact ⟨e,he,hbad'⟩

theorem fsNeutralWrap_last {d N K c q : ℕ} (hN : 0<N) :
    fsChain d N K c (q+K) (N-1)=fsPhys d N c q := by
  unfold fsChain fsPhys
  have E : q+K+(N-1)*K=q+N*K := by
    have H := congrArg (·*K) (Nat.sub_add_cancel (by omega : 1≤N))
    rw [Nat.add_mul,Nat.one_mul] at H
    omega
  rw [E,Nat.add_mul_mod_self_left]

end LSZTightCycles.ShortCycle
