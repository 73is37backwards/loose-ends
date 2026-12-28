module
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCWordFamilySpec
public import problems.lamaison_sun_zhou_tight_cycles.lean.CCPhysical
public import problems.lamaison_sun_zhou_tight_cycles.lean.GCRotation
@[expose] public section
namespace LSZTightCycles.ShortCycle

open LSZTightCycles.GeneralCycle

theorem ccBase_realized (k r : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) :
    WordRealized (ccN k r) k ((1,k)::(ccBaseWord k r).map diagPair) := by
  let n:=ccN k r
  let P:=ccBaseP k r
  have hn : k+2≤n := by dsimp [n];unfold ccN;omega
  have hrn : r<n := by dsimp [n];unfold ccN;omega
  refine ⟨shiftRank n r P,shiftRank_order (ccBase_order k r hk hr hc) hrn,?_⟩
  apply List.ext_getElem
  · rw [tape_length,List.length_cons,List.length_map,ccBaseWord_length]
    unfold ccN
    omega
  · intro j hj hj'
    have hjn : j<n := by rw [tape_length] at hj; exact hj
    let i : Fin n := ⟨j,hjn⟩
    have H := tape_get n k (shiftRank n r P) i
    rw [rankPair_shift hk hn,ccBase_pair_phys k r hk hr hc] at H
    have hval : (step i r).val=(j+r)%n := rfl
    cases j with
    | zero =>
      have E : (step i r).val=r := by rw [hval,Nat.zero_add,Nat.mod_eq_of_lt hrn]
      rw [ite_eq_left E] at H
      exact H
    | succ j =>
      have hgap : j<n-1 := by omega
      have hpos : (r+1+j)%n∈ccArc n r (n-1) :=
        List.mem_map.mpr ⟨j,List.mem_range.mpr hgap,rfl⟩
      have he : (step i r).val=(r+1+j)%n := by
        rw [hval]; congr 1; omega
      have hneq : (step i r).val≠r := fun h =>
        ccArc_not_start n r (n-1) hrn (by omega) (by rwa [← he,h] at hpos)
      rw [ite_eq_right hneq,he] at H
      change _ = ((ccBaseWord k r).map diagPair)[j]'(by simpa using hj')
      rw [H]
      simp [ccBaseWord,ccArc,ccBaseDiag,diagPair,n]

theorem ccUPos_not_first (k r s : ℕ) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1≤ s) (hsn : s<ccN k r) : ccPhys k r (s-1) ∉ ccUPos k r s :=
  ccArc_not_start _ _ _ (cc_phys_lt k r _ hr)
    (by have H := ccDist_pos k r s hr hc hs hsn; have H' := cc_phys_lt k r s hr;unfold ccDist at *;omega)

theorem ccVPos_not_first (k r s : ℕ) (hr : 2≤r) (hc : Nat.Coprime k (ccN k r))
    (hs : 1≤ s) (hsn : s<ccN k r) : ccPhys k r (s-1) ∉ ccVPos k r s := by
  have hd := cc_phys_lt k r s hr
  have hd0 := ccDist_pos k r s hr hc hs hsn
  change ccDist k r s < ccN k r at hd
  have H := ccArc_not_end (ccN k r) r (ccDist k r s-1) (by omega)
  rw [show r+1+(ccDist k r s-1)=r+ccDist k r s by omega,cc_dist_end_v k r s hr hs] at H
  exact H

theorem ccBlock_realized (k r s : ℕ) (hk : 3≤k) (hr : 2≤r)
    (hc : Nat.Coprime k (ccN k r)) (hs : 1≤ s) (hsn : s<ccN k r) :
    WordRealized (ccN k r) k
      ((1,ccF k r s)::((ccUWord k r s).map diagPair ++
        (k,ccF k r s)::(ccVWord k r s).map diagPair)) := by
  let n:=ccN k r
  let p:=ccPhys k r (s-1)
  let d:=ccDist k r s
  let L:=n-d-1
  let M:=d-1
  let P:=ccBlockP k r s
  have hn : k+2≤n := by dsimp [n];unfold ccN;omega
  have hn0 : 0<n := by omega
  have hp : p<n := cc_phys_lt k r _ hr
  have hd : d<n := cc_phys_lt k r _ hr
  have hd0 : 1≤d := ccDist_pos k r s hr hc hs hsn
  have hrn : r<n := by dsimp [n];unfold ccN;omega
  have hL : (ccUWord k r s).length=L := ccUWord_length _ _ _
  have hM : (ccVWord k r s).length=M := ccVWord_length _ _ _
  have hsum : L+M+2=n := by dsimp [L,M];omega
  have hpr : (p+(L+1))%n=r := by
    have E := cc_dist_end_u k r s (by omega) hr hc hs hsn
    have hEq : L+1=n-d := by dsimp [L];omega
    rw [hEq]; exact E
  refine ⟨shiftRank n p P,shiftRank_order (ccBlock_order k r s hr hc hs hsn) hp,?_⟩
  apply List.ext_getElem
  · simp only [tape_length,List.length_cons,List.length_append,List.length_map,hL,hM]
    omega
  · intro j hj hj'
    have hjn : j<n := by rw [tape_length] at hj; exact hj
    let i : Fin n := ⟨j,hjn⟩
    have H := tape_get n k (shiftRank n p P) i
    rw [rankPair_shift hk hn,ccBlock_pair_phys k r s hk hr hc hs hsn] at H
    have hval : (step i p).val=(j+p)%n := rfl
    have hpr_ne : p≠r := by
      intro he
      have E : ccPhys k r (s-1)=ccPhys k r (n-1) := by
        rw [cc_phys_last k r (by omega) hr]
        exact he
      have E' := cc_phys_inj k r (s-1) (n-1) hr hc (by omega) (by omega) E
      change s<n at hsn
      omega
    cases j with
    | zero =>
      have E : (step i p).val=p := by rw [hval,Nat.zero_add,Nat.mod_eq_of_lt hp]
      change (step i p).val=ccPhys k r (s-1) at E
      rw [ite_eq_left E] at H
      exact H
    | succ j =>
      change _ = ((ccUWord k r s).map diagPair ++
        (k,ccF k r s)::(ccVWord k r s).map diagPair)[j]'(by simpa using hj')
      by_cases hjL : j<L
      · have hpos : (p+1+j)%n∈ccUPos k r s :=
          List.mem_map.mpr ⟨j,List.mem_range.mpr hjL,rfl⟩
        have E : (step i p).val=(p+1+j)%n := by rw [hval];congr 1;omega
        have hno1 : (step i p).val≠ccPhys k r (s-1) := fun h =>
          ccUPos_not_first k r s hr hc hs hsn (by rwa [← E,h] at hpos)
        have hno2 : (step i p).val≠r := fun h =>
          ccUPos_not_r k r s (by omega) hr hc hs hsn (by rwa [← E,h] at hpos)
        rw [ite_eq_right hno1,ite_eq_right hno2,E] at H
        rw [H,List.getElem_append_left (by rw [List.length_map,hL]; exact hjL)]
        simp [ccUWord,ccUPos,ccArc,ccDiag,ccRankArg,diagPair,p,n]
      · by_cases hjEq : j=L
        · have E : (step i p).val=r := by rw [hval,hjEq,show L+1+p=p+(L+1) by omega,hpr]
          rw [ite_eq_right (by rw [E]; exact hpr_ne.symm),ite_eq_left E] at H
          rw [H,List.getElem_append_right (by rw [List.length_map,hL]; omega)]
          simp [hL,hjEq]
        · let z:=j-L-1
          have hz : z<M := by dsimp [z];omega
          have hpos : (r+1+z)%n∈ccVPos k r s :=
            List.mem_map.mpr ⟨z,List.mem_range.mpr hz,rfl⟩
          have E : (step i p).val=(r+1+z)%n := by
            rw [hval,show j+1+p=(p+(L+1))+(1+z) by dsimp [z];omega,
              ← Nat.mod_add_mod,hpr]
            congr 1
            omega
          have hno1 : (step i p).val≠ccPhys k r (s-1) := fun h =>
            ccVPos_not_first k r s hr hc hs hsn (by rwa [← E,h] at hpos)
          have hno2 : (step i p).val≠r := fun h =>
            ccVPos_not_r k r s (by omega) hr hs hsn (by rwa [← E,h] at hpos)
          rw [ite_eq_right hno1,ite_eq_right hno2,E] at H
          rw [H,List.getElem_append_right (by rw [List.length_map,hL]; omega)]
          simp only [List.length_map,hL]
          have he : j-L=z+1 := by dsimp [z];omega
          simp only [he,List.getElem_cons_succ]
          simp [ccVWord,ccVPos,ccArc,ccDiag,ccRankArg,diagPair,n]

end LSZTightCycles.ShortCycle
