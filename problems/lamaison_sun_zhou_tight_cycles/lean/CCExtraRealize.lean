module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCRealize
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCSpecial
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

theorem ccBase_get_at_dist (k r s : ℕ) (_hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r) :
    (ccBaseWord k r)[ccDist k r s-1]'(by
      rw [ccBaseWord_length];have H:=cc_phys_lt k r s hr
      have H' := ccDist_pos k r s hr hc hs hsn
      unfold ccDist at *;omega) = k+1-ccF k r s := by
  have hd := ccDist_pos k r s hr hc hs hsn
  have H := cc_dist_end_v k r s hr hs
  have hE : (r+1+(ccDist k r s-1))%ccN k r=ccPhys k r (s-1) := by
    rw [show r+1+(ccDist k r s-1)=r+ccDist k r s by omega];exact H
  simp only [ccBaseWord,ccArc,List.getElem_map,List.getElem_range,hE,
    cc_unphys_phys k r (s-1) hr hc (by omega),Nat.sub_add_cancel hs]

theorem ccBase_split_realized (k r s : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r) :
    WordRealized (ccN k r) k
      ([(1,k)]++(ccBaseMatchPrefix k r s).map diagPair++
        [(k+1-ccF k r s,k+1-ccF k r s)]++(ccBaseMatchSuffix k r s).map diagPair) := by
  let W := ccBaseWord k r
  let d := ccDist k r s
  have hd0 : 1≤d := ccDist_pos k r s hr hc hs hsn
  have hd : d<ccN k r := cc_phys_lt k r _ hr
  have hl : d-1<W.length := by dsimp [W];rw [ccBaseWord_length];omega
  have E : W[d-1]'hl=k+1-ccF k r s := ccBase_get_at_dist k r s hk hr hc hs hsn
  have hcat : W.take (d-1) ++ [k+1-ccF k r s] ++ W.drop d = W := by
    rw [←E,List.take_concat_get' _ _ hl,Nat.sub_add_cancel hd0,List.take_append_drop]
  have H := ccBase_realized k r hk hr hc
  change WordRealized _ _ ((1,k)::W.map diagPair) at H
  rw [←hcat] at H
  simpa [ccBaseMatchPrefix,ccBaseMatchSuffix,W,d,List.map_append,diagPair,List.append_assoc] using H

theorem ccBase_first_realized (k r : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) :
    WordRealized (ccN k r) k
      ([(1,k)]++(ccBaseFirstException k r).map diagPair++[(k,k)]++
        ((ccBaseWord k r).drop k).map diagPair) := by
  have H := ccBase_split_realized k r 1 hk hr hc (by omega) (by unfold ccN;omega)
  simpa [ccBaseMatchPrefix,ccBaseMatchSuffix,ccBaseFirstException,ccDist,
    cc_phys_one k r hr,ccF_one] using H

theorem ccBase_exteriorX_realized (k r : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) :
    WordRealized (ccN k r) k
      ([(1,k)]++((ccBaseWord k r).take (r-1)).map diagPair++[(1,1)]++
        (ccBaseExteriorX k r).map diagPair) := by
  have H := ccBase_split_realized k r (ccN k r-1) hk hr hc
    (by unfold ccN;omega) (by unfold ccN;omega)
  simpa [ccBaseMatchPrefix,ccBaseMatchSuffix,ccBaseExteriorX,ccDist,
    cc_phys_last k r (by omega) hr,ccF_last k r (by omega) hr hc] using H

theorem ccBase_match_realized (k r s : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r)
    (hf : ccF k r s=k-1) :
    WordRealized (ccN k r) k
      ([(1,k)]++(ccBaseMatchPrefix k r s).map diagPair++[(2,2)]++
        (ccBaseMatchSuffix k r s).map diagPair) := by
  have H := ccBase_split_realized k r s hk hr hc hs hsn
  rw [hf,show k+1-(k-1)=2 by omega] at H
  exact H

theorem ccV_contains_k_small (k r s : ℕ) (hk : 3≤k) (hr : 2≤r) (hrk : r<k)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r)
    (hp : ccPhys k r (s-1)<r ∨ 2*r < ccPhys k r (s-1)) :
    k∈ccVWord k r s := by
  have hd_eq := ccDist_eq k r s hr hs
  have hp_lt := cc_phys_lt k r (s-1) hr
  have hd : r<ccDist k r s := by
    rw [hd_eq]
    rcases hp with hsmall|hlarge
    · rw [show ccPhys k r (s-1)+ccN k r-r=ccPhys k r (s-1)+k by unfold ccN;omega,
          Nat.mod_eq_of_lt (by unfold ccN;omega)]
      omega
    · have hwrap : ccN k r≤ccPhys k r (s-1)+ccN k r-r := by omega
      have hrem : ccPhys k r (s-1)+ccN k r-r-ccN k r<ccN k r := by omega
      rw [Nat.mod_eq_sub_mod hwrap,Nat.mod_eq_of_lt hrem]
      omega
  have hpos : 2*r∈ccVPos k r s := by
    unfold ccVPos ccArc
    apply List.mem_map.mpr
    refine ⟨r-1,List.mem_range.mpr (by omega),?_⟩
    rw [show r+1+(r-1)=2*r by omega,Nat.mod_eq_of_lt (by unfold ccN;omega)]
  apply List.mem_map.mpr
  refine ⟨2*r,hpos,?_⟩
  have hu : ccUnphys k r (2*r)=ccN k r-2 := by
    rw [←cc_phys_penult_small k r hk hr hrk,
      cc_unphys_phys k r _ hr hc (by unfold ccN;omega)]
  have he : ¬ ccN k r-2<s-1 := by omega
  change ccF k r (if ccUnphys k r (2*r)<s-1 then s-ccUnphys k r (2*r)-1
    else ccUnphys k r (2*r)+1)=k
  rw [hu,ite_eq_right he,show ccN k r-2+1=ccN k r-1 by unfold ccN;omega,
    ccF_last k r (by omega) hr hc]

theorem ccV_contains_k_large (k s : ℕ) (hk : 3≤k)
    (hc : Nat.Coprime k (ccN k (k+1))) (hs : 1≤ s) (hsn : s<ccN k (k+1))
    (hsmall : s≤ccN k (k+1)-3) :
    k∈ccVWord k (k+1) s := by
  let r:=k+1
  have hr : 2≤r := by dsimp [r];omega
  have hd0 := ccDist_pos k r s hr hc hs hsn
  have hd : 1<ccDist k r s := by
    by_contra! h
    have H : ccPhys k r s=ccPhys k r (ccN k r-2) := by
      change ccDist k r s = ccPhys k r (ccN k r-2)
      rw [show ccPhys k r (ccN k r-2)=1 from cc_phys_penult_large k hk]
      omega
    have E := cc_phys_inj k r s (ccN k r-2) hr hc hsn (by unfold ccN;omega) H
    change s≤ccN k r-3 at hsmall
    omega
  have hpos : k+2∈ccVPos k r s := by
    unfold ccVPos ccArc
    refine List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),?_⟩
    rw [show r+1+0=k+2 by rfl,Nat.mod_eq_of_lt (by unfold ccN r;omega)]
  apply List.mem_map.mpr
  refine ⟨k+2,hpos,?_⟩
  have hu : ccUnphys k r (k+2)=ccN k r-3 := by
    rw [←show ccPhys k r (ccN k r-3)=k+2 from cc_phys_antepenult_large k hk,
      cc_unphys_phys k r _ hr hc (by unfold ccN;omega)]
  change ccF k r (if ccUnphys k r (k+2)<s-1 then s-ccUnphys k r (k+2)-1
    else ccUnphys k r (k+2)+1)=k
  change s≤ccN k r-3 at hsmall
  rw [hu,ite_eq_right (by omega),show ccN k r-3+1=ccN k r-2 by unfold ccN;omega]
  exact ccF_penult_large k hk hc

end LSZTightCycles.ShortCycle
