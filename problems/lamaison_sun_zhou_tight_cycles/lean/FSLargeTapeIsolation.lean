module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargeIsolation
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSRealTape
@[expose] public section

namespace LSZTightCycles.GeneralCycle

open LSZTightCycles.ShortCycle Finset

theorem fsLarge_active_isolated (P : FSLargePlan) {K N a : ℕ} (ht : 2≤P.t)
    (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) (hk : 3≤P.d*K) (hn : P.d*K+2≤P.d*N)
    (ha : a<2*P.t+2) (i : Fin (P.d*N)) (hi : i.val%P.d=P.activeClass a)
    (hrow : i.val/P.d=0 ∨ i.val/P.d=P.compRow K N a) :
    fsIsolated (tape (P.d*N) (P.d*K) (P.ranks K N)) P.L i.val := by
  have hd : 0<P.d := by have := fsLarge_d_ge P ht;omega
  have hN : 0<N := by omega
  have hn' : 0<P.d*N := by positivity
  intro z hz hL
  let q := i.val/P.d
  have hq : q<N := (Nat.div_lt_iff_lt_mul hd).mpr (by calc
    i.val < P.d*N := i.isLt
    _ = N*P.d := mul_comm _ _)
  have i_eq : i.val=P.d*q+P.activeClass a := by
    change i.val=P.d*(i.val/P.d)+P.activeClass a
    rw [←hi,Nat.div_add_mod]
  let cplus := P.auxClass a (P.L+z)
  let cminus := P.auxClass a (P.L-z)
  have hsplus : P.L+z<P.stride := by unfold FSLargePlan.stride;omega
  have hsminus : P.L-z<P.stride := by unfold FSLargePlan.stride;omega
  have hcplus : cplus<P.d := fsLarge_aux_bound P ha hsplus
  have hcminus : cminus<P.d := fsLarge_aux_bound P ha hsminus
  have plusEq : i.val+z=P.d*q+cplus := by
    rw [i_eq]
    unfold FSLargePlan.activeClass
    dsimp [cplus,FSLargePlan.auxClass]
    omega
  have minusEq : i.val-z=P.d*q+cminus := by
    rw [i_eq]
    unfold FSLargePlan.activeClass
    dsimp [cminus,FSLargePlan.auxClass]
    omega
  have plusLt : i.val+z<P.d*N := by
    rw [plusEq]
    have H := Nat.mul_le_mul_left P.d (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at H
    omega
  have minusLt : i.val-z<P.d*N := by have := i.isLt;omega
  have hzi : z ≤ i.val := by rw [i_eq]; unfold FSLargePlan.activeClass;omega
  constructor
  · unfold fsDiagonal
    rw [fsPair_actual hn']
    let x : Fin (P.d*N) := ⟨i.val+z,plusLt⟩
    have he : (⟨(i.val+z)%(P.d*N),Nat.mod_lt _ hn'⟩ : Fin (P.d*N))=x := Fin.ext (Nat.mod_eq_of_lt plusLt)
    rw [he]
    have hx : x.val%P.d=P.auxClass a (P.L+z) := by
      change (i.val+z)%P.d=cplus
      rw [plusEq,Nat.mul_add_mod,Nat.mod_eq_of_lt hcplus]
    have hxq : x.val/P.d=q := by
      change (i.val+z)/P.d=q
      rw [plusEq,Nat.mul_add_div hd,Nat.div_eq_of_lt hcplus,Nat.add_zero]
    exact fsLarge_aux_diagonal P ht hK hKN hc hk hn hsplus (by omega) x hx (by rwa [hxq])
  · unfold fsDiagonal
    rw [tape_length,fsPair_actual hn']
    have H : (i.val+P.d*N-z)%(P.d*N)=i.val-z := by
      rw [show i.val+P.d*N-z=P.d*N+(i.val-z) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt minusLt]
    let x : Fin (P.d*N) := ⟨i.val-z,minusLt⟩
    have he : (⟨(i.val+P.d*N-z)%(P.d*N),Nat.mod_lt _ hn'⟩ : Fin (P.d*N))=x := Fin.ext H
    rw [he]
    have hx : x.val%P.d=P.auxClass a (P.L-z) := by
      change (i.val-z)%P.d=cminus
      rw [minusEq,Nat.mul_add_mod,Nat.mod_eq_of_lt hcminus]
    have hxq : x.val/P.d=q := by
      change (i.val-z)/P.d=q
      rw [minusEq,Nat.mul_add_div hd,Nat.div_eq_of_lt hcminus,Nat.add_zero]
    exact fsLarge_aux_diagonal P ht hK hKN hc hk hn hsminus (by omega) x hx (by rwa [hxq])

end LSZTightCycles.GeneralCycle
