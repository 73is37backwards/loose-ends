module
public import Mathlib
@[expose] public section

namespace LSZTightCycles.GeneralCycle

/-- Quotient-level zero-based label. The chosen physical wrap row has level N-1. -/
noncomputable def fsLevelElt (K N phase q : ℕ) : ZMod N :=
  ((q : ZMod N) - (phase : ZMod N)) * (K : ZMod N)⁻¹ - 1

noncomputable def fsLevel (K N phase q : ℕ) : ℕ := (fsLevelElt K N phase q).val

theorem fsLevel_bound {K N phase q : ℕ} (hN : 0<N) : fsLevel K N phase q<N := by
  let _ : NeZero N := ⟨by omega⟩
  exact ZMod.val_lt _

theorem fsLevel_inj {K N phase a b : ℕ} (hN : 0<N) (hc : Nat.Coprime K N)
    (ha : a<N) (hb : b<N) (h : fsLevel K N phase a=fsLevel K N phase b) : a=b := by
  let _ : NeZero N := ⟨by omega⟩
  have he : fsLevelElt K N phase a=fsLevelElt K N phase b := ZMod.val_injective N h
  unfold fsLevelElt at he
  have hm := congrArg (fun x : ZMod N => (x+1)*(K : ZMod N)) he
  simp only [sub_add_cancel,mul_assoc] at hm
  rw [mul_comm (K : ZMod N)⁻¹ (K : ZMod N), ZMod.coe_mul_inv_eq_one K hc] at hm
  simp only [mul_one] at hm
  have hcast : (a : ZMod N) = (b : ZMod N) := sub_left_inj.mp hm
  have H := congrArg ZMod.val hcast
  rwa [ZMod.val_cast_of_lt ha,ZMod.val_cast_of_lt hb] at H

theorem fsLevel_phase {K N phase : ℕ} (hN : 0<N) : fsLevel K N phase phase=N-1 := by
  unfold fsLevel fsLevelElt
  simp only [sub_self,zero_mul,zero_sub]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  simp [ZMod.val_neg_one]

theorem fsLevel_step {K N phase q : ℕ} (hN : 1<N) (hc : Nat.Coprime K N) :
    fsLevel K N phase ((q+K)%N) = (fsLevel K N phase q+1)%N := by
  let _ : NeZero N := ⟨by omega⟩
  have he : fsLevelElt K N phase ((q+K)%N) = fsLevelElt K N phase q+1 := by
    unfold fsLevelElt
    rw [ZMod.natCast_mod,Nat.cast_add]
    calc
      ((q : ZMod N)+(K : ZMod N)-(phase : ZMod N))*(K : ZMod N)⁻¹-1 =
          ((q : ZMod N)-(phase : ZMod N))*(K : ZMod N)⁻¹-1+
            (K : ZMod N)*(K : ZMod N)⁻¹ := by ring
      _ = ((q : ZMod N)-(phase : ZMod N))*(K : ZMod N)⁻¹-1+1 := by
        rw [ZMod.coe_mul_inv_eq_one K hc]
  unfold fsLevel
  rw [he,ZMod.val_add,ZMod.val_one'' (show N≠1 by omega)]

theorem fsLevel_at_wrap {K N phase q : ℕ} (hN : 0<N) (hc : Nat.Coprime K N)
    (hp : phase<N) (hq : q<N) : fsLevel K N phase q=N-1 ↔ q=phase := by
  rw [←fsLevel_phase (K:=K) (phase:=phase) hN]
  exact ⟨fsLevel_inj hN hc hq hp,fun h => congrArg (fsLevel K N phase) h⟩

theorem fsLevel_penultimate {K N : ℕ} (hK : 2≤K) (hKN : K<N) (hc : Nat.Coprime K N) :
    fsLevel K N 0 (N-K)=N-2 := by
  have hstep := fsLevel_step (K:=K) (N:=N) (phase:=0) (q:=N-K) (by omega) hc
  rw [show N-K+K=N by omega,Nat.mod_self,fsLevel_phase (K:=K) (phase:=0) (show 0<N by omega)] at hstep
  have h := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=N-K) (by omega)
  by_cases H : fsLevel K N 0 (N-K)+1<N
  · rw [Nat.mod_eq_of_lt H] at hstep
    omega
  · have H' : fsLevel K N 0 (N-K)+1=N := by omega
    rw [H',Nat.mod_self] at hstep
    omega

theorem fsLevel_antepenultimate {K N : ℕ} (hK : 2≤K) (hKN : K<N) (hNK : N<2*K)
    (hc : Nat.Coprime K N) : fsLevel K N 0 (2*(N-K))=N-3 := by
  have hstep := fsLevel_step (K:=K) (N:=N) (phase:=0) (q:=2*(N-K)) (by omega) hc
  have H : 2*(N-K)+K=N+(N-K) := by omega
  rw [H,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : N-K<N),fsLevel_penultimate hK hKN hc] at hstep
  have h := fsLevel_bound (K:=K) (N:=N) (phase:=0) (q:=2*(N-K)) (by omega)
  by_cases H : fsLevel K N 0 (2*(N-K))+1<N
  · rw [Nat.mod_eq_of_lt H] at hstep
    omega
  · have H' : fsLevel K N 0 (2*(N-K))+1=N := by omega
    rw [H',Nat.mod_self] at hstep
    omega

end LSZTightCycles.GeneralCycle
