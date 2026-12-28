module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSScale
@[expose] public section
namespace LSZTightCycles.GeneralCycle

/-- Two independent remainders realize prescribed extreme ranks, leaving positive
middle and both extreme block sizes. The parameter extra is zero or one. -/
theorem fs_two_divisions (d K k W ov low high baseL baseH extra : ℕ)
    (hK : 0<K) (hdk : d*K=k) (hW : 0<W)
    (hover : K*ov<W) (hextra : extra≤1)
    (hlo : baseL+K≤low) (hhi : high+baseH+K≤k+extra)
    (hsep : low+4*W<high) :
    ∃ g1 g2 g3 z1 z2 : ℕ, 0<g1 ∧ 0<g2 ∧ 0<g3 ∧ g1+g2+g3+ov=d ∧
      z1<K ∧ z2<K ∧ low=baseL+K*g1+z1 ∧ high=k+extra-baseH-K*g3-z2 := by
  let A := low-baseL
  let B := k+extra-baseH-high
  let g1 := A/K
  let g3 := B/K
  let z1 := A%K
  let z2 := B%K
  have hA : K≤A := by dsimp [A]; omega
  have hB : K≤B := by dsimp [B]; omega
  have H1 : K*g1+z1=A := Nat.div_add_mod A K
  have H3 : K*g3+z2=B := Nat.div_add_mod B K
  have h1 : 0<g1 := Nat.div_pos hA hK
  have h3 : 0<g3 := Nat.div_pos hB hK
  have hz1 : z1<K := Nat.mod_lt A hK
  have hz2 : z2<K := Nat.mod_lt B hK
  have hlow : low=baseL+K*g1+z1 := by dsimp [A] at H1; omega
  have hhigh : high=k+extra-baseH-K*g3-z2 := by dsimp [B] at H3; omega
  have hsum : K*g1+K*g3+K*ov<k := by
    dsimp [A] at H1
    dsimp [B] at H3
    omega
  have hsum' : K*(g1+g3+ov)<K*d := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm K d,hdk]
    exact hsum
  have hsd := Nat.lt_of_mul_lt_mul_left hsum'
  let g2 := d-(g1+g3+ov)
  have h2 : 0<g2 := by dsimp [g2]; omega
  refine ⟨g1,g2,g3,z1,z2,h1,h2,h3,?_,hz1,hz2,hlow,hhigh⟩
  dsimp [g2]
  omega

theorem fs_large_divisions (d K k W t L j u : ℕ)
    (hdk : d*K=k) (hK : 2≤K)
    (hj0 : 2*W<j) (hj1 : j+2*W<k)
    (hu0 : 2*W<u) (hu1 : u+2*W<k)
    (hsep : j+4*W<u ∨ u+4*W<j)
    (hgap : K*((2*t+2)*(2*L+1)+4*t+10)<W/10) :
    ∃ g1 g2 g3 z1 z2 : ℕ, 0<g1 ∧ 0<g2 ∧ 0<g3 ∧
      g1+g2+g3+(2*t+2)*(2*L+1)=d ∧ z1<K ∧ z2<K ∧
      (if j<u then j=1+3*t/2+K*g1+z1 ∧ u=k-t/2-K*g3-z2
        else u=K*t+K*g1+z1 ∧ j=k-K*t+1-K*g3-z2) := by
  let ov := (2*t+2)*(2*L+1)
  have hkpos : 0<K := by omega
  have H : K*(ov+4*t+10)<W := by change K*(ov+4*t+10)<W/10 at hgap; omega
  have H2 : K*ov+4*(K*t)+10*K<W := by
    convert H using 1; ring
  have hW : 0<W := by omega
  have hover : K*ov<W := by omega
  have htK : t≤K*t := by nlinarith
  have hbase1 : 1+3*t/2+K<W := by omega
  have hbase2 : t/2+K<W := by omega
  have hbase3 : K*t+K<W := by omega
  rcases hsep with hsep|hsep
  · have hjlt : j<u := by omega
    obtain ⟨g1,g2,g3,z1,z2,h1,h2,h3,hsum,hz1,hz2,hlow,hhigh⟩ :=
      fs_two_divisions d K k W ov j u (1+3*t/2) (t/2) 0 hkpos hdk hW hover
        (by omega) (by omega) (by omega) hsep
    refine ⟨g1,g2,g3,z1,z2,h1,h2,h3,hsum,hz1,hz2,?_⟩
    simp only [hjlt, ite_true]
    exact ⟨hlow,by simpa using hhigh⟩
  · have hjlt : ¬j<u := by omega
    obtain ⟨g1,g2,g3,z1,z2,h1,h2,h3,hsum,hz1,hz2,hlow,hhigh⟩ :=
      fs_two_divisions d K k W ov u j (K*t) (K*t) 1 hkpos hdk hW hover
        (by omega) (by omega) (by omega) hsep
    refine ⟨g1,g2,g3,z1,z2,h1,h2,h3,hsum,hz1,hz2,?_⟩
    simp only [hjlt, ite_false]
    exact ⟨hlow,by omega⟩

end LSZTightCycles.GeneralCycle
