module

public import problems.rainbow_ap_supersaturation.lean.main

@[expose] public section

namespace RainbowAmplification
open Finset
lemma good_bounded_rainbows (H : finiteRainbowTheorem) (s : Finset ℕ) (n Q L : ℕ)
    (c : ℕ → Fin 3)
    (hs : ∀ p∈s, 0<p ∧ Q≤p ∧ 10*p<3*n)
    (hL : 3*n≤Q*L) :
    ∑ p ∈ s, (good 0 (3*n) n p c).card ≤ (rainbows 0 (3*n) c).card*L := by
  classical
  let S := s.sigma (fun p => good 0 (3*n) n p c)
  have hex (z : Σ p : ℕ, ℕ) (hz : z∈S) :
      ∃ w ∈ rainbows 0 (3*n) c, z.1∣w.2 ∧ w.1%z.1=z.2 := by
    obtain ⟨hp,hr⟩ := mem_sigma.mp hz
    exact rainbow_from_good H 0 (3*n) n z.1 z.2 c (by simp) (hs z.1 hp).1 (hs z.1 hp).2.2 hr
  let F := fun (z : S) => Classical.choose (hex z.val z.property)
  have hF (z : S) : F z∈rainbows 0 (3*n) c ∧ z.val.1∣(F z).2 ∧ (F z).1%z.val.1=z.val.2 :=
    Classical.choose_spec (hex z.val z.property)
  let G := fun (z : S) => (F z,(F z).2/z.val.1)
  have hpos (z : S) : 0<(F z).2/z.val.1 := by
    have hh := (mem_filter.mp (hF z).1).2.1
    have hd := Nat.le_of_dvd hh (hF z).2.1
    exact Nat.div_pos hd (hs z.val.1 (mem_sigma.mp z.property).1).1
  have hlt (z : S) : (F z).2/z.val.1<L := by
    have hh := (mem_filter.mp (hF z).1).2.2.1
    have hz := hs z.val.1 (mem_sigma.mp z.property).1
    apply (Nat.div_lt_iff_lt_mul hz.1).mpr
    have hmul := Nat.mul_le_mul_right L hz.2.1
    rw [Nat.mul_comm z.val.1 L] at hmul
    omega
  have hG (z : S) : G z ∈ (rainbows 0 (3*n) c) ×ˢ range L :=
    mem_product.mpr ⟨(hF z).1,mem_range.mpr (hlt z)⟩
  have hinj : Function.Injective G := by
    intro z w he
    have h1 := hF z
    have h2 := hF w
    have hpz := (hs z.val.1 (mem_sigma.mp z.property).1).1
    have hpw := (hs w.val.1 (mem_sigma.mp w.property).1).1
    have hEq : F z=F w := congrArg Prod.fst he
    have hquot : (F z).2/z.val.1=(F w).2/w.val.1 := congrArg Prod.snd he
    have hzdiv := Nat.div_mul_cancel h1.2.1
    have hwdiv := Nat.div_mul_cancel h2.2.1
    have hp : z.val.1=w.val.1 := by
      rw [←hquot,←hEq] at hwdiv
      exact Nat.eq_of_mul_eq_mul_left (hpos z) (hzdiv.trans hwdiv.symm)
    have hres : z.val.2=w.val.2 := by rw [←h1.2.2,←h2.2.2,hEq,hp]
    apply Subtype.ext
    cases z with | mk za hz =>
      cases w with | mk wb hw =>
        cases za with | mk p r =>
          cases wb with | mk q s =>
            simp at hp hres
            subst q
            subst s
            rfl
  have hh : Fintype.card S ≤ Fintype.card ((rainbows 0 (3*n) c) ×ˢ range L) :=
    Fintype.card_le_of_injective (fun z : S => (⟨G z,hG z⟩ : ((rainbows 0 (3*n) c) ×ˢ range L)))
      (fun z w hh => hinj (congrArg Subtype.val hh))
  simpa [S,card_sigma] using hh
end RainbowAmplification
