module

public import problems.erdos_gpf_exponent_irrationality.lean.PrimeEstimates
public import Mathlib.Data.Nat.ModEq

@[expose] public section

noncomputable section

namespace ErdosGPF
open Finset

def apSet (M r Y : ℕ) : Finset ℕ := (Ico 1 (Y+1)).filter (fun a => a%M=r)

@[simp] theorem mem_apSet {M r Y a : ℕ} : a ∈ apSet M r Y ↔ 1≤a ∧ a≤Y ∧ a%M=r := by
  simp [apSet, and_assoc]

theorem ap_count_bounds {M r : ℕ} (hM : 0 < M) (hr : r < M) (Y : ℕ) :
    Y/M ≤ (apSet M r Y).card ∧ (apSet M r Y).card ≤ Y/M+1 := by
  constructor
  · let b := if r=0 then M else r
    have hb : 1≤b ∧ b≤M ∧ b%M=r := by
      by_cases h : r=0 <;> simp [b,h,Nat.mod_eq_of_lt hr] <;> omega
    rw [← card_range (Y/M)]
    apply card_le_card_of_injOn (fun i : ℕ => b+M*i)
    · intro i hi
      have hi' := mem_range.mp hi
      have hmul := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi')
      have hdiv := Nat.mul_div_le Y M
      change b+M*i ∈ apSet M r Y
      rw [mem_apSet]
      refine ⟨by omega,?_,by rw [Nat.add_mul_mod_self_left, hb.2.2]⟩
      rw [Nat.mul_succ] at hmul
      omega
    · intro i hi j hj h
      change b+M*i=b+M*j at h
      have : M*i=M*j := by omega
      exact Nat.eq_of_mul_eq_mul_left hM this
  · rw [← card_range (Y/M+1)]
    apply card_le_card_of_injOn (fun a : ℕ => a/M)
    · intro a ha
      have h := (mem_apSet.mp ha).2.1
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right h))
    · intro a ha b hb h
      have ha' := (mem_apSet.mp ha).2.2
      have hb' := (mem_apSet.mp hb).2.2
      have h1 := Nat.mod_add_div a M
      have h2 := Nat.mod_add_div b M
      change a/M=b/M at h
      rw [ha',h] at h1
      rw [hb'] at h2
      omega

theorem nat_div_real_bounds {d : ℕ} (hd : 0<d) (Y : ℕ) :
    ((Y/d : ℕ) : ℝ) ≤ (Y:ℝ)/d ∧ (Y:ℝ)/d < ((Y/d : ℕ):ℝ)+1 := by
  refine ⟨Nat.cast_div_le,?_⟩
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  apply (div_lt_iff₀ hd').2
  exact_mod_cast Nat.lt_mul_div_succ Y hd |>.trans_eq (Nat.mul_comm _ _)

theorem ap_count_real {M r : ℕ} (hM : 0<M) (hr : r<M) (Y : ℕ) :
    |((apSet M r Y).card : ℝ) - (Y:ℝ)/M| ≤ 1 := by
  obtain ⟨hl,hu⟩ := ap_count_bounds hM hr Y
  obtain ⟨h1,h2⟩ := nat_div_real_bounds hM Y
  have hl' : ((Y/M:ℕ):ℝ) ≤ (apSet M r Y).card := by exact_mod_cast hl
  have hu' : ((apSet M r Y).card:ℝ) ≤ ((Y/M:ℕ):ℝ)+1 := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith

/-- Multiplication by a unit, followed by any fixed input translation, permutes residues. -/
theorem affine_residue {M d r : ℕ} (hM : 0<M) (hc : M.Coprime d) (hr : r<M) (c : ℕ) :
    ∃ b : ℕ, b<M ∧ ∀ a : ℕ, d*(a+c)%M=r ↔ a%M=b := by
  let f : Fin M → Fin M := fun i => ⟨d*(i.val+c)%M,Nat.mod_lt _ hM⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have h' : d*(i.val+c) ≡ d*(j.val+c) [MOD M] := congrArg Fin.val h
    have h'' := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_iff_gcd_eq_one.mp hc) h'
    have he := Nat.ModEq.add_right_cancel' c h''
    change i.val%M=j.val%M at he
    simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using he
  obtain ⟨b,hb⟩ := (Finite.injective_iff_surjective.mp hf) ⟨r,hr⟩
  refine ⟨b.val,b.isLt,?_⟩
  intro a
  have hb' : d*(b.val+c)%M=r := congrArg Fin.val hb
  constructor
  · intro h
    have hh : d*(a+c) ≡ d*(b.val+c) [MOD M] := h.trans hb'.symm
    have h2 := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_iff_gcd_eq_one.mp hc) hh
    have h3 := Nat.ModEq.add_right_cancel' c h2
    change a%M=b.val%M at h3
    simpa [Nat.mod_eq_of_lt b.isLt] using h3
  · intro h
    have h' : a ≡ b.val [MOD M] := by
      change a%M=b.val%M
      simpa only [Nat.mod_eq_of_lt b.isLt] using h
    have hh := (h'.add_right c).mul_left d
    change d*(a+c)%M=d*(b.val+c)%M at hh
    exact hh.trans hb'

/-- Count a fixed residue among multiples of d in [1,Y]. -/
theorem multiples_ap_bounds {M d r : ℕ} (hM : 0<M) (hd : 0<d) (hc : M.Coprime d)
    (hr : r<M) (Y : ℕ) :
    Y/(d*M) ≤ ((apSet M r Y).filter (fun a => d∣a)).card ∧
      ((apSet M r Y).filter (fun a => d∣a)).card ≤ Y/(d*M)+1 := by
  obtain ⟨b,hb,hres⟩ := affine_residue hM hc hr 0
  have he : ((apSet M r Y).filter (fun a => d∣a)).card = (apSet M b (Y/d)).card := by
    symm
    apply card_bij (fun a _ => d*a)
    · intro a ha
      obtain ⟨ha',ha'',ham⟩ := mem_apSet.mp ha
      simp only [mem_filter,mem_apSet]
      refine ⟨⟨by have hh := Nat.mul_pos hd (show 0<a by omega); omega,?_,?_⟩,dvd_mul_right d a⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp ha''
      · simpa using (hres a).mpr ham
    · intro a ha b hb h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro a ha
      obtain ⟨ha1,hda⟩ := mem_filter.mp ha
      obtain ⟨ha',ha'',ham⟩ := mem_apSet.mp ha1
      obtain ⟨v,hv⟩ := hda
      refine ⟨v,?_,hv.symm⟩
      rw [mem_apSet]
      refine ⟨?_,?_,?_⟩
      · by_contra hh
        have hv0 : v=0 := by omega
        rw [hv,hv0,Nat.mul_zero] at ha'
        omega
      · rw [Nat.le_div_iff_mul_le hd, mul_comm,←hv]
        exact ha''
      · apply (hres v).mp
        simpa [←hv] using ham
  rw [he, ← Nat.div_div_eq_div_mul]
  exact ap_count_bounds hM hb _

theorem multiples_ap_real {M d r : ℕ} (hM : 0<M) (hd : 0<d) (hc : M.Coprime d)
    (hr : r<M) (Y : ℕ) :
    |(((apSet M r Y).filter (fun a => d∣a)).card : ℝ) - (Y:ℝ)/(d*M)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := multiples_ap_bounds hM hd hc hr Y
  obtain ⟨h1,h2⟩ := nat_div_real_bounds (Nat.mul_pos hd hM) Y
  have hl' : ((Y/(d*M):ℕ):ℝ) ≤ ((apSet M r Y).filter (fun a => d∣a)).card := by exact_mod_cast hl
  have hu' : (((apSet M r Y).filter (fun a => d∣a)).card:ℝ) ≤ ((Y/(d*M):ℕ):ℝ)+1 := by exact_mod_cast hu
  rw [Nat.cast_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem multiples_count_real {d : ℕ} (hd : 0<d) (Y : ℕ) :
    |(((Ico 1 (Y+1)).filter (fun a => d∣a)).card : ℝ) - (Y:ℝ)/d| ≤ 1 := by
  have hs : apSet 1 0 Y = Ico 1 (Y+1) := by
    ext a
    simp [mem_apSet,Nat.mod_one]
  simpa [hs] using multiples_ap_real (M:=1) (r:=0) (by decide) hd (Nat.coprime_one_left d) (by decide) Y

end ErdosGPF
