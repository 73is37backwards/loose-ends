module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCArc
@[expose] public section
namespace LSZTightCycles.ShortCycle

theorem ccArc_not_start (n start len : ℕ) (hstart : start<n) (hlen : len<n) :
    start ∉ ccArc n start len := by
  intro hi
  unfold ccArc at hi
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hi
  have hx' : 1+x<n := by have H := List.mem_range.mp hx;omega
  have H : Nat.ModEq n (start+(1+x)) (start+0) := by
    unfold Nat.ModEq
    rw [← Nat.add_assoc,he]
    simp [Nat.mod_eq_of_lt hstart]
  have H' := Nat.ModEq.add_left_cancel' start H
  unfold Nat.ModEq at H'
  rw [Nat.mod_eq_of_lt hx',Nat.zero_mod] at H'
  omega

theorem ccArc_not_end (n start len : ℕ) (hlen : len<n) :
    (start+1+len)%n ∉ ccArc n start len := by
  intro hi
  unfold ccArc at hi
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hi
  have hx' : x<n := (List.mem_range.mp hx).trans hlen
  have H : Nat.ModEq n (start+1+x) (start+1+len) := he
  have H' := Nat.ModEq.add_left_cancel' (start+1) H
  unfold Nat.ModEq at H'
  rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hlen] at H'
  have := List.mem_range.mp hx
  omega

theorem cc_dist_end_v (k r s : ℕ) (hr : 2≤r) (hs : 1≤ s) :
    (r+ccDist k r s)%ccN k r=ccPhys k r (s-1) := by
  rw [ccDist_eq k r s hr hs,Nat.add_mod_mod]
  have H : r+(ccPhys k r (s-1)+ccN k r-r)=ccPhys k r (s-1)+ccN k r := by
    unfold ccN
    omega
  rw [H,Nat.add_mod_right,Nat.mod_eq_of_lt (cc_phys_lt k r (s-1) hr)]

theorem cc_dist_end_u (k r s : ℕ) (hk : 1≤k) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1≤ s) (hsn : s<ccN k r) :
    (ccPhys k r (s-1)+(ccN k r-ccDist k r s))%ccN k r=r := by
  have H := cc_dist_end_v k r s hr hs
  have hd := cc_phys_lt k r s hr
  have hp := cc_phys_lt k r (s-1) hr
  have hd0 := ccDist_pos k r s hr hc hs hsn
  change ccDist k r s < ccN k r at hd
  have hrn : r<ccN k r := by unfold ccN at *; omega
  by_cases hh : r+ccDist k r s < ccN k r
  · rw [Nat.mod_eq_of_lt hh] at H
    rw [← H,show r+ccDist k r s+(ccN k r-ccDist k r s)=r+ccN k r by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt hrn]
  · have hh' : r+ccDist k r s-ccN k r<ccN k r := by omega
    rw [Nat.mod_eq_sub_mod (by omega : ccN k r≤r+ccDist k r s),Nat.mod_eq_of_lt hh'] at H
    rw [← H,show r+ccDist k r s-ccN k r+(ccN k r-ccDist k r s)=r by omega,
      Nat.mod_eq_of_lt hrn]

theorem ccUPos_not_r (k r s : ℕ) (hk : 1≤k) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1≤ s) (hsn : s<ccN k r) : r∉ccUPos k r s := by
  have hd0 := ccDist_pos k r s hr hc hs hsn
  have hd := cc_phys_lt k r s hr
  change ccDist k r s<ccN k r at hd
  let n:=ccN k r
  let p:=ccPhys k r (s-1)
  let len:=n-ccDist k r s-1
  have H := ccArc_not_end n p len (by dsimp [len,n]; omega)
  have he : (p+1+len)%n=r := by
    have H' := cc_dist_end_u k r s hk hr hc hs hsn
    have hEq : p+1+len=p+(n-ccDist k r s) := by dsimp [len,n];omega
    rw [hEq]; exact H'
  rw [he] at H
  exact H

theorem ccVPos_not_r (k r s : ℕ) (hk : 1≤k) (hr : 2≤r) (_hs : 1≤ s) (_hsn : s<ccN k r) :
    r∉ccVPos k r s := by
  apply ccArc_not_start
  · unfold ccN at *
    omega
  · have H := cc_phys_lt k r s hr
    unfold ccDist
    omega

theorem cc_arg_bounds (k r s i : ℕ) (hk : 1≤k) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hsn : s<ccN k r) (hi : i<ccN k r) (hir : i≠r) :
    1≤ccRankArg k r s i ∧ ccRankArg k r s i<ccN k r := by
  refine ⟨ccRankArg_pos k r s i,?_⟩
  have H := cc_unphys_lt k r i hr
  have hlast : ccUnphys k r i≠ccN k r-1 := by
    intro he
    have E := cc_phys_unphys k r i hr hc hi
    rw [he,cc_phys_last k r hk hr] at E
    exact hir E.symm
  change (if ccUnphys k r i<s-1 then s-ccUnphys k r i-1 else ccUnphys k r i+1)<ccN k r
  split_ifs <;> omega

noncomputable def ccUWord (k r s : ℕ) : List ℕ :=
  (ccUPos k r s).map (fun i => ccF k r (ccRankArg k r s i))

noncomputable def ccVWord (k r s : ℕ) : List ℕ :=
  (ccVPos k r s).map (fun i => ccF k r (ccRankArg k r s i))

noncomputable def ccBaseWord (k r : ℕ) : List ℕ :=
  (ccArc (ccN k r) r (ccN k r-1)).map (fun i => k+1-ccF k r (ccUnphys k r i+1))

theorem cc_gap_word_spec (k r s : ℕ) (hk : 3≤k) (hr : 2≤r) (hle : r≤k+1)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r) :
    ((∀ a∈ccUWord k r s,1≤a ∧ a≤k) ∧ (∀ a,(ccUWord k r s).count a≤2)) ∧
    ((∀ a∈ccVWord k r s,1≤a ∧ a≤k) ∧ (∀ a,(ccVWord k r s).count a≤2)) := by
  have aux (P : List ℕ) (hP : P.Nodup) (hpos : ∀ i∈P,i<ccN k r) (hnr : r∉P) :
      (∀ a∈P.map (fun i=>ccF k r (ccRankArg k r s i)),1≤a ∧ a≤k) ∧
      (∀ a,(P.map (fun i=>ccF k r (ccRankArg k r s i))).count a≤2) := by
    refine ⟨?_,ccArg_word_count k r s hk hr hle hc P hP hpos⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have H := cc_arg_bounds k r s i (by omega) hr hc hsn (hpos i hi) (fun he=>hnr (he ▸ hi))
    exact ccF_bounds k r _ (by omega) hr hc H.1 H.2
  exact ⟨aux _ (ccUPos_nodup k r s)
      (fun i hi=>ccArc_mem_lt _ _ _ (by unfold ccN;omega) hi)
      (ccUPos_not_r k r s (by omega) hr hc hs hsn),
    aux _ (ccVPos_nodup k r s hr)
      (fun i hi=>ccArc_mem_lt _ _ _ (by unfold ccN;omega) hi)
      (ccVPos_not_r k r s (by omega) hr hs hsn)⟩

theorem ccUWord_length (k r s : ℕ) :
    (ccUWord k r s).length=ccN k r-ccDist k r s-1 := by
  simp [ccUWord,ccUPos_length]

theorem ccVWord_length (k r s : ℕ) :
    (ccVWord k r s).length=ccDist k r s-1 := by
  simp [ccVWord,ccVPos_length]

theorem ccBaseWord_length (k r : ℕ) : (ccBaseWord k r).length=ccN k r-1 := by
  simp [ccBaseWord,ccArc_length]

theorem ccBaseWord_spec (k r : ℕ) (hk : 3≤k) (hr : 2≤r) (hle : r≤k+1)
    (hc : Nat.Coprime k (ccN k r)) :
    (∀ a∈ccBaseWord k r,1≤a ∧ a≤k) ∧ (∀ a,(ccBaseWord k r).count a≤2) := by
  let P := ccArc (ccN k r) r (ccN k r-1)
  let f := fun i=>ccUnphys k r i+1
  have hP : P.Nodup := ccArc_nodup _ _ _ (by omega)
  have hpos : ∀ i∈P,i<ccN k r := fun i hi=>ccArc_mem_lt _ _ _ (by unfold ccN;omega) hi
  have hnr : r∉P := ccArc_not_start _ _ _ (by unfold ccN;omega) (by unfold ccN;omega)
  have hf : ∀ i∈P,1≤f i ∧ f i<ccN k r := by
    intro i hi
    have H := cc_unphys_lt k r i hr
    have hlast : ccUnphys k r i≠ccN k r-1 := by
      intro he
      have E := cc_phys_unphys k r i hr hc (hpos i hi)
      rw [he,cc_phys_last k r (by omega) hr] at E
      exact hnr (E.symm ▸ hi)
    dsimp [f]
    omega
  have hF : ∀ i∈P,1≤ccF k r (f i) ∧ ccF k r (f i)≤k :=
    fun i hi=>ccF_bounds k r _ (by omega) hr hc (hf i hi).1 (hf i hi).2
  constructor
  · intro a ha
    change a∈P.map (fun i=>k+1-ccF k r (f i)) at ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have H := hF i hi
    omega
  · have hfnd : (P.map f).Nodup := by
      apply List.Nodup.map_on _ hP
      intro i hi j hj he
      dsimp [f] at he
      have H : ccUnphys k r i=ccUnphys k r j := by omega
      have E := congrArg (ccPhys k r) H
      rwa [cc_phys_unphys k r i hr hc (hpos i hi),cc_phys_unphys k r j hr hc (hpos j hj)] at E
    let W := (P.map f).map (ccF k r)
    have hW : ∀ a,W.count a≤2 := ccF_word_count k r hk hr hle _ hfnd
    have hWb : ∀ a∈W,1≤a ∧ a≤k := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact hF i hi
    have H := gc_count_map_of_injOn W (fun a=>k+1-a)
      (fun a ha b hb he=>by have A:=hWb a ha;have B:=hWb b hb;omega) hW
    simpa [ccBaseWord,W,P,f,List.map_map,Function.comp_def] using H

end LSZTightCycles.ShortCycle
