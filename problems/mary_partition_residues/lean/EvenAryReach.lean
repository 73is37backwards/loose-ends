module

public import problems.mary_partition_residues.lean.EvenAryCore

@[expose] public section
open Finset
namespace EvenAry
variable {B : ℕ → ℕ} {v : ℕ}
variable (h0 : B 0 = 1)
variable (hv:1≤v) (hev:∀ t,B (t+1)=B t+B ((t+1)/(2*v)))

/-- A state is positively reachable when its index is strictly positive. -/
def Reach (v : ℕ) (B : ℕ→ℕ) (a s : ℕ) : Prop :=
  ∃ t, 0<t ∧ State v B t a s

theorem reach_reduce {a s a' s' : ℕ} (h : Reach v B a s)
    (ha : a ≡ a' [MOD 4*v]) (hs : s ≡ s' [MOD 2]) : Reach v B a' s' := by
  obtain ⟨t,ht,hh⟩ := h
  exact ⟨t,ht,state_reduce hh ha hs⟩

include hv hev

theorem reach_digit {a s j : ℕ} (h : Reach v B a s) (hj : 1≤j ∧ j≤2*v) :
    Reach v B (j*a+2*v*s) (v*s+tri (j-1)*a) := by
  obtain ⟨t,ht,hstate⟩ := h
  refine ⟨2*v*t+(j-1),?_,state_digit hv hev hstate hj⟩
  have hp : 0<2*v*t := Nat.mul_pos (by omega) ht
  omega

include h0
theorem first_digit {a : ℕ} (ha : 1≤a ∧ a≤2*v) :
    State v B (a-1) a (tri (a-1)) := by
  have hinit : State v B 0 1 0 := by
    simp [State,h0,Prefix,Nat.ModEq]
  have h := state_digit hv hev hinit ha
  simpa using h

theorem first_reach {a : ℕ} (ha : 2≤a ∧ a≤2*v) :
    Reach v B a (tri (a-1)) := by
  exact ⟨a-1,by omega,first_digit h0 hv hev ⟨by omega,ha.2⟩⟩

theorem first_reach_three {a : ℕ} (ha : 2≤a ∧ a≤2*v) (h4:a%4=3) :
    Reach v B a 1 := by
  apply reach_reduce (first_reach h0 hv hev ha) (Nat.ModEq.refl a)
  unfold Nat.ModEq
  rw [tri_mod]
  split_ifs <;> omega

theorem first_reach_one {a : ℕ} (ha : 2≤a ∧ a≤2*v) (h4:a%4=1) :
    Reach v B a 0 := by
  apply reach_reduce (first_reach h0 hv hev ha) (Nat.ModEq.refl a)
  unfold Nat.ModEq
  rw [tri_mod]
  split_ifs <;> omega

theorem reach_two : Reach v B 2 1 := by
  apply reach_reduce (first_reach h0 hv hev ⟨by decide,by omega⟩) (Nat.ModEq.refl 2)
  decide

theorem high_even {a : ℕ} (ha : 1≤a ∧ a≤2*v) (hea : a%2=0) :
    Reach v B (a+2*v) (v%2) := by
  have hj : 1≤a/2 ∧ a/2≤2*v := by omega
  have h := reach_digit hv hev (reach_two h0 hv hev) hj
  apply reach_reduce h
  · have hh : a/2*2+2*v*1=a+2*v := by omega
    rw [hh]
  · unfold Nat.ModEq
    simp [Nat.add_mul_mod_self_right]

theorem low_even {a : ℕ} (ha : 1≤a ∧ a≤2*v) (hea : a%2=0) :
    Reach v B a (v%2) := by
  have hj : 1≤a/2+v ∧ a/2+v≤2*v := by omega
  have h := reach_digit hv hev (reach_two h0 hv hev) hj
  apply reach_reduce h
  · have hh : (a/2+v)*2+2*v*1=a+4*v := by omega
    rw [hh]
    simp [Nat.ModEq]
  · unfold Nat.ModEq
    simp [Nat.add_mul_mod_self_right]

omit h0 hv hev

theorem high_mod {v a k : ℕ} (hk:k%2=1) :
    a+2*v*k ≡ a+2*v [MOD 4*v] := by
  have heq : k=2*(k/2)+1 := by omega
  rw [heq,show a+2*v*(2*(k/2)+1)=a+2*v+4*v*(k/2) by ring]
  simp [Nat.ModEq]



/-- Odd-digit auxiliary arithmetic, proved independently. -/
def OddUnitWitness (v : ℕ) : Prop :=
  ∀ a, 1≤a → a≤2*v → a%2=1 →
    ∃ u j k : ℕ, 2≤u ∧ u≤2*v ∧ u%4=3 ∧
      1≤j ∧ j≤2*v ∧ j%2=1 ∧ u*j=a+2*v*k

theorem odd_step_parity {v a j : ℕ} (hve:v%2=0) (hao:a%2=1) (hj:j%4=3) :
    v*1+tri (j-1)*a ≡ 1 [MOD 2] := by
  unfold Nat.ModEq
  rw [mul_one,Nat.add_mod,Nat.mul_mod,tri_mod]
  have hr : (j-1)%4=2 := by omega
  simp [hr,hao,hve]

theorem square_mod (v : ℕ) (hv:1≤v) :
    (2*v-1)*(2*v-1) ≡ 1 [MOD 4*v] := by
  have heq : (2*v-1)*(2*v-1)=1+4*v*(v-1) := by
    obtain ⟨w,hw⟩ : ∃ w:ℕ, v=w+1 := ⟨v-1,by omega⟩
    rw [hw,show 2*(w+1)-1=2*w+1 by omega,show w+1-1=w by omega]
    ring
  rw [heq]
  simp [Nat.ModEq]

include h0 hv hev

theorem high_odd_even {a : ℕ} (hv2 : 2≤v) (hve:v%2=0)
    (ha : 1≤a ∧ a≤2*v) (hao : a%2=1) :
    Reach v B (a+2*v) (v+tri (2*v-a-1)*(2*v-1)) := by
  let u := 2*v-1
  let j := 2*v-a
  have hu : 2≤u ∧ u≤2*v := by dsimp [u]; omega
  have h4 : u%4=3 := by dsimp [u]; omega
  have hj : 1≤j ∧ j≤2*v := by dsimp [j]; omega
  have hjo : j%2=1 := by dsimp [j]; omega
  have h := reach_digit hv hev (first_reach_three h0 hv hev hu h4) hj
  apply reach_reduce h
  · have hJ : j+a=2*v := by dsimp [j]; omega
    have hu1 : u+1=2*v := by dsimp [u]; omega
    have hmul : j*u+2*v*1=a+2*v*j := calc
      _ = j*u+(j+a) := by rw [hJ,mul_one]
      _ = j*(u+1)+a := by ring
      _ = _ := by rw [hu1]; ring
    rw [hmul]
    exact high_mod hjo
  · simp [j,u,Nat.ModEq]

theorem high_odd_odd {a : ℕ} (hvo:v%2=1) (hw:OddUnitWitness v)
    (ha : 1≤a ∧ a≤2*v) (hao:a%2=1) :
    ∃ s, Reach v B (a+2*v) s := by
  obtain ⟨u,j,k,hu1,hu2,hu3,hj1,hj2,hjo,heq⟩ := hw a ha.1 ha.2 hao
  have hu := first_reach_three h0 hv hev ⟨hu1,hu2⟩ hu3
  by_cases hk : k%2=0
  · have h := reach_digit hv hev hu ⟨hj1,hj2⟩
    refine ⟨_,reach_reduce h ?_ (Nat.ModEq.refl _)⟩
    rw [mul_comm j u,heq,mul_one,show a+2*v*k+2*v=a+2*v*(k+1) by ring]
    exact high_mod (by omega)
  · have h := reach_digit hv hev hu (j:=1) ⟨by decide,by omega⟩
    have hu' : Reach v B (u+2*v) 1 := by
      apply reach_reduce h
      · simp [Nat.ModEq]
      · simp [tri,Nat.ModEq,hvo]
    have h := reach_digit hv hev hu' ⟨hj1,hj2⟩
    refine ⟨_,reach_reduce h ?_ (Nat.ModEq.refl _)⟩
    rw [mul_add,mul_comm j u,heq,mul_one,
      show a+2*v*k+j*(2*v)+2*v=a+2*v*(k+j+1) by ring]
    exact high_mod (by omega)

theorem low_one (hv2:2≤v) : Reach v B 1 0 := by
  let u := 2*v-1
  have hu : 2≤u ∧ u≤2*v := by dsimp [u]; omega
  by_cases hve : v%2=0
  · have h := high_odd_even h0 hv hev hv2 hve (a:=1) ⟨by decide,by omega⟩ (by decide)
    have h2 : Reach v B (1+2*v) 1 := by
      apply reach_reduce h (Nat.ModEq.refl _)
      have huo : u%2=1 := by dsimp [u]; omega
      have hu4 : u%4=3 := by dsimp [u]; omega
      simpa [mul_one,u] using odd_step_parity hve huo hu4
    have h3 := reach_digit hv hev h2 (j:=1) ⟨by decide,by omega⟩
    apply reach_reduce h3
    · norm_num
      rw [show 1+2*v+2*v=1+4*v by ring]
      simp [Nat.ModEq]
    · simp [tri,Nat.ModEq,hve]
  · have hu4 : u%4=1 := by dsimp [u]; omega
    have h := reach_digit hv hev (first_reach_one h0 hv hev hu hu4) (j:=u) ⟨by omega,hu.2⟩
    apply reach_reduce h
    · simpa [u] using square_mod v hv
    · have htri : tri (u-1)%2=0 := by
        rw [tri_mod]
        split_ifs <;> omega
      simp [Nat.ModEq,Nat.mul_mod,htri]



/-- For even v, an even first component needs even prefix parity to grow
using the simple zero-digit transition. -/
def Suitable (v a s : ℕ) : Prop :=
  v%2=0 ∧ a%2=0 → s%2=0

theorem reach_low (hv2:2≤v) {a : ℕ} (ha : 1≤a ∧ a≤2*v) :
    ∃ s, Reach v B a s ∧ Suitable v a s := by
  by_cases hea : a%2=0
  · exact ⟨v%2,low_even h0 hv hev ha hea,by unfold Suitable; omega⟩
  · by_cases ha1 : a=1
    · subst a
      exact ⟨0,low_one h0 hv hev hv2,by simp [Suitable]⟩
    · have ha2 : 2≤a := by omega
      exact ⟨tri (a-1),first_reach h0 hv hev ⟨ha2,ha.2⟩,by unfold Suitable; omega⟩

theorem reach_high (hv2:2≤v) (hw:v%2=1 → OddUnitWitness v)
    {a : ℕ} (ha : 1≤a ∧ a≤2*v) :
    ∃ s, Reach v B (a+2*v) s ∧ Suitable v (a+2*v) s := by
  by_cases hea : a%2=0
  · exact ⟨v%2,high_even h0 hv hev ha hea,by unfold Suitable; omega⟩
  · have hao : a%2=1 := by omega
    by_cases hve : v%2=0
    · exact ⟨_,high_odd_even h0 hv hev hv2 hve ha hao,
        by unfold Suitable; omega⟩
    · have hvo : v%2=1 := by omega
      obtain ⟨s,hs⟩ := high_odd_odd h0 hv hev hvo (hw hvo) ha hao
      exact ⟨s,hs,by unfold Suitable; omega⟩

theorem reach_all (hv2:2≤v) (hw:v%2=1 → OddUnitWitness v) {r : ℕ} (hr:r<4*v) :
    ∃ s, Reach v B r s ∧ Suitable v r s := by
  by_cases hr0 : r=0
  · subst r
    have ha : 1≤2*v ∧ 2*v≤2*v := by omega
    have he : (2*v)%2=0 := by omega
    have h := high_even h0 hv hev ha he
    refine ⟨v%2,reach_reduce h ?_ (Nat.ModEq.refl _),by unfold Suitable; omega⟩
    rw [show 2*v+2*v=4*v by ring]
    unfold Nat.ModEq
    simp
  · by_cases hlow : r≤2*v
    · exact reach_low h0 hv hev hv2 ⟨by omega,hlow⟩
    · obtain ⟨s,hs,hsuit⟩ := reach_high h0 hv hev hv2 hw (a:=r-2*v) ⟨by omega,by omega⟩
      rw [show r-2*v+2*v=r by omega] at hs hsuit
      exact ⟨s,hs,hsuit⟩

end EvenAry
