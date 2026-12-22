module

public import problems.rainbow_ap_supersaturation.lean.BadBound

@[expose] public section

namespace RainbowAmplification
open Finset
def balanced (n : ℕ) (c : ℕ → Fin 3) : Prop :=
  ∀ i, ((range (3*n)).filter fun x => c x=i).card=n

lemma shift_balanced (n t : ℕ) (c : ℕ → Fin 3) (hc : balanced n c) :
    ∀ i, (colorSet t (t+3*n) (fun x => c (x-t)) i).card=n := by
  intro i
  suffices hh : ((range (3*n)).filter fun x => c x=i).card = (colorSet t (t+3*n) (fun x => c (x-t)) i).card by rw [←hh]; exact hc i
  unfold colorSet
  apply card_bij (fun x _ => t+x)
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by have := mem_range.mp h1; omega⟩,
      by simpa using h2⟩
  · intro x hx y hy he
    omega
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    obtain ⟨hl,hu⟩ := mem_Ico.mp h1
    exact ⟨y-t,mem_filter.mpr ⟨mem_range.mpr (by omega),h2⟩,by omega⟩

lemma shift_rainbows_le (n t : ℕ) (c : ℕ → Fin 3) :
    (rainbows t (t+3*n) (fun x => c (x-t))).card≤(rainbows 0 (3*n) c).card := by
  let S := rainbows t (t+3*n) (fun x => c (x-t))
  let T := rainbows 0 (3*n) c
  let F : ℕ×ℕ→ℕ×ℕ := fun z => (z.1-t,z.2)
  have hmap : ∀ z∈S,F z∈T := by
    intro z hz
    obtain ⟨hz',hp,hlt,hr⟩ := mem_filter.mp hz
    obtain ⟨ha,hd⟩ := mem_product.mp hz'
    obtain ⟨hal,hau⟩ := mem_Ico.mp ha
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp [F]; omega,by dsimp [F]; omega⟩,
      mem_range.mpr (by have := mem_range.mp hd; dsimp [F]; omega)⟩,hp,?_,?_⟩
    · dsimp [F]
      omega
    · unfold isRainbow at hr ⊢
      dsimp [F] at *
      rw [show z.1+z.2-t=z.1-t+z.2 by omega,
          show z.1+2*z.2-t=z.1-t+2*z.2 by omega] at hr
      exact hr
  have hInj : ∀ x∈S,∀ y∈S,F x=F y→x=y := by
    intro x hx y hy he
    have hx' := (mem_Ico.mp (mem_product.mp (mem_filter.mp hx).1).1).1
    have hy' := (mem_Ico.mp (mem_product.mp (mem_filter.mp hy).1).1).1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change x.1-t=y.1-t at h1
    change x.2=y.2 at h2
    exact Prod.ext (by omega) h2
  have hS : (S.image F).card=S.card := card_image_of_injOn hInj
  rw [←hS]
  exact card_le_card (fun z hz => by obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact hmap x hx)
end RainbowAmplification
