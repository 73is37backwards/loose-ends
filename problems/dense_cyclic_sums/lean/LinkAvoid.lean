module
public import problems.dense_cyclic_sums.lean.CommonLink

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev CoreEdge (G : Type*) := G × G × G

def forbiddenPreimage (F : Finset (CoreEdge G)) (f : G → CoreEdge G) : Finset G :=
  Finset.univ.filter (fun x => f x ∈ F)

omit [AddCommGroup G] in
@[simp] theorem mem_forbiddenPreimage (F : Finset (CoreEdge G)) (f : G → CoreEdge G) (x : G) :
    x ∈ forbiddenPreimage F f ↔ f x ∈ F := by simp [forbiddenPreimage]

omit [AddCommGroup G] in
theorem card_forbiddenPreimage (F : Finset (CoreEdge G)) (f : G → CoreEdge G)
    (hf : Function.Injective f) : (forbiddenPreimage F f).card ≤ F.card := by
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (mem_forbiddenPreimage F f x).mp hx
  · exact hf.injOn

def badZ (F : Finset (CoreEdge G)) (g s : G) : Finset G :=
  forbiddenPreimage F (fun u => (u,s-u,-s)) ∪
  forbiddenPreimage F (fun u => (u-g,s-u,g-s))

def badX (F : Finset (CoreEdge G)) (g r : G) : Finset G :=
  forbiddenPreimage F (fun v => (r,v-r,-v)) ∪
  forbiddenPreimage F (fun v => (r-g,v-r,g-v))

theorem card_badZ (F : Finset (CoreEdge G)) (g s : G) (D : ℕ)
    (hD : ∀ z, (F.filter fun e => e.2.2 = z).card ≤ D) :
    (badZ F g s).card ≤ 2*D := by
  have h₀ : forbiddenPreimage F (fun u => (u,s-u,-s)) =
      forbiddenPreimage (F.filter fun e => e.2.2 = -s) (fun u => (u,s-u,-s)) := by
    ext x; simp
  have h₁ : forbiddenPreimage F (fun u => (u-g,s-u,g-s)) =
      forbiddenPreimage (F.filter fun e => e.2.2 = g-s) (fun u => (u-g,s-u,g-s)) := by
    ext x; simp
  have H0 := (card_forbiddenPreimage (F.filter fun e => e.2.2 = -s)
      (fun u => (u,s-u,-s)) (fun a b h => congrArg Prod.fst h)).trans (hD (-s))
  have H1 := (card_forbiddenPreimage (F.filter fun e => e.2.2 = g-s)
      (fun u => (u-g,s-u,g-s)) (fun a b h => sub_left_inj.mp (congrArg Prod.fst h))).trans (hD (g-s))
  unfold badZ
  rw [h₀,h₁]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem card_badX (F : Finset (CoreEdge G)) (g r : G) (D : ℕ)
    (hD : ∀ x, (F.filter fun e => e.1 = x).card ≤ D) :
    (badX F g r).card ≤ 2*D := by
  have h₀ : forbiddenPreimage F (fun v => (r,v-r,-v)) =
      forbiddenPreimage (F.filter fun e => e.1 = r) (fun v => (r,v-r,-v)) := by
    ext x; simp
  have h₁ : forbiddenPreimage F (fun v => (r-g,v-r,g-v)) =
      forbiddenPreimage (F.filter fun e => e.1 = r-g) (fun v => (r-g,v-r,g-v)) := by
    ext x; simp
  have H0 := (card_forbiddenPreimage (F.filter fun e => e.1 = r)
      (fun v => (r,v-r,-v)) (fun a b h => sub_left_inj.mp
        (congrArg (fun e : CoreEdge G => e.2.1) h))).trans (hD r)
  have H1 := (card_forbiddenPreimage (F.filter fun e => e.1 = r-g)
      (fun v => (r-g,v-r,g-v)) (fun a b h => sub_left_inj.mp
        (congrArg (fun e : CoreEdge G => e.2.1) h))).trans (hD (r-g))
  unfold badX
  rw [h₀,h₁]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- Explicit excluded internal left and right labels in a common-link path.
These sets enforce distinct host vertices, avoidance and all six edges
outside the deleted-edge family. -/
def linkBadU (BX BY : Finset G) (F : Finset (CoreEdge G)) (g r s : G) : Finset G :=
  BX ∪ pullPerm (Equiv.subRight g) BX ∪ {r,r-g,r+g} ∪
    pullPerm (Equiv.subLeft s) BY ∪ badZ F g s

def linkBadV (BY BZ : Finset G) (F : Finset (CoreEdge G)) (g r s u : G) : Finset G :=
  pullPerm (Equiv.subLeft (0:G)) BZ ∪ pullPerm (Equiv.subLeft g) BZ ∪
    {s,s-g,s+g,r+s-u} ∪ pullPerm (Equiv.subRight r) BY ∪
    pullPerm (Equiv.subRight u) BY ∪ badX F g r ∪ badX F g u

theorem card_linkBadU (BX BY : Finset G) (F : Finset (CoreEdge G)) (g r s : G) (D : ℕ)
    (hD : ∀ z, (F.filter fun e => e.2.2 = z).card ≤ D) :
    (linkBadU BX BY F g r s).card ≤ 2*BX.card+BY.card+3+2*D := by
  unfold linkBadU
  have h0 := Finset.card_union_le BX (pullPerm (Equiv.subRight g) BX)
  have h1 := Finset.card_union_le (BX ∪ pullPerm (Equiv.subRight g) BX)
    ({r,r-g,r+g}:Finset G)
  have h2 := Finset.card_union_le (BX ∪ pullPerm (Equiv.subRight g) BX ∪
    {r,r-g,r+g}) (pullPerm (Equiv.subLeft s) BY)
  have h3 := Finset.card_union_le
    (BX ∪ pullPerm (Equiv.subRight g) BX ∪ {r,r-g,r+g} ∪ pullPerm (Equiv.subLeft s) BY)
    (badZ F g s)
  have h4 : ({r,r-g,r+g}:Finset G).card ≤ 3 := by
    calc
      _ ≤ ({r-g,r+g}:Finset G).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({r+g}:Finset G).card+1)+1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  have h5 := card_badZ F g s D hD
  simp only [card_pullPerm] at h0 h2
  omega

theorem card_linkBadV (BY BZ : Finset G) (F : Finset (CoreEdge G)) (g r s u : G) (D : ℕ)
    (hD : ∀ x, (F.filter fun e => e.1 = x).card ≤ D) :
    (linkBadV BY BZ F g r s u).card ≤ 2*BZ.card+2*BY.card+4+4*D := by
  let A := pullPerm (Equiv.subLeft (0:G)) BZ
  let B := pullPerm (Equiv.subLeft g) BZ
  let C := ({s,s-g,s+g,r+s-u}:Finset G)
  let D1 := pullPerm (Equiv.subRight r) BY
  let D2 := pullPerm (Equiv.subRight u) BY
  let E := badX F g r
  let K := badX F g u
  change (A∪B∪C∪D1∪D2∪E∪K).card ≤ _
  have h0 := Finset.card_union_le A B
  have h1 := Finset.card_union_le (A∪B) C
  have h2 := Finset.card_union_le (A∪B∪C) D1
  have h3 := Finset.card_union_le (A∪B∪C∪D1) D2
  have h4 := Finset.card_union_le (A∪B∪C∪D1∪D2) E
  have h5 := Finset.card_union_le (A∪B∪C∪D1∪D2∪E) K
  have hA : A.card=BZ.card := by simp [A]
  have hB : B.card=BZ.card := by simp [B]
  have hD1 : D1.card=BY.card := by simp [D1]
  have hD2 : D2.card=BY.card := by simp [D2]
  have hC : C.card≤4 := by
    unfold C
    calc
      _ ≤ ({s-g,s+g,r+s-u}:Finset G).card+1 := Finset.card_insert_le _ _
      _ ≤ ((({s+g,r+s-u}:Finset G).card+1)+1) := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ (((({r+s-u}:Finset G).card+1)+1)+1) := by gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  have hE : E.card≤2*D := card_badX F g r D hD
  have hK : K.card≤2*D := card_badX F g u D hD
  omega

/-- All host distinctness and core edge restrictions are encoded by
the explicit excluded labels; no existence of a switch is assumed. -/
theorem link_clean_choice (X Y Z BX BY BZ : Finset G) (F : Finset (CoreEdge G))
    (g r s : G) (D : ℕ)
    (hDX : ∀ x, (F.filter fun e => e.1 = x).card ≤ D)
    (hDZ : ∀ z, (F.filter fun e => e.2.2 = z).card ≤ D)
    (hu : (Fintype.card G-Y.card)+2*BX.card+BY.card+3+2*D+Fintype.card G<2*X.card)
    (hv : 2*(Fintype.card G-Y.card)+2*BZ.card+2*BY.card+4+4*D+Fintype.card G<2*Z.card) :
    ∃ u v, u ∈ X ∧ u-g∈X ∧ -v∈Z ∧ g-v∈Z ∧
      u ∉ linkBadU BX BY F g r s ∧ v ∉ linkBadV BY BZ F g r s u ∧
      s-u∈Y ∧ v-r∈Y ∧ v-u∈Y := by
  apply common_link_from_core X Y Z (linkBadU BX BY F g r s) (linkBadV BY BZ F g r s) g r s
  · have H := card_linkBadU BX BY F g r s D hDZ
    omega
  · intro u
    have H := card_linkBadV BY BZ F g r s u D hDX
    omega


/-- Three edges of each of the two matchings associated with a length-three
host-distinct common-link path.  Third coordinate is the NEGATED output
label of the original distinct-sums problem. -/
def linkBefore (g r s u v : G) : Fin 3 → CoreEdge G :=
  ![(r,v-r,-v),(u-g,v-u,g-v),(u,s-u,-s)]

def linkAfter (g r s u v : G) : Fin 3 → CoreEdge G :=
  ![(r-g,v-r,g-v),(u,v-u,-v),(u-g,s-u,g-s)]

omit [Fintype G] [DecidableEq G] in
theorem link_before_zero (g r s u v : G) (i : Fin 3) :
    let e := linkBefore g r s u v i
    e.1 + e.2.1 + e.2.2 = 0 := by
  fin_cases i <;> simp [linkBefore]

omit [Fintype G] [DecidableEq G] in
theorem link_after_zero (g r s u v : G) (i : Fin 3) :
    let e := linkAfter g r s u v i
    e.1 + e.2.1 + e.2.2 = 0 := by
  fin_cases i <;> simp [linkAfter]

theorem badU_facts {BX BY : Finset G} {F : Finset (CoreEdge G)} {g r s u : G}
    (hu : u ∉ linkBadU BX BY F g r s) :
    u ∉ BX ∧ u-g ∉ BX ∧ u≠r ∧ u≠r-g ∧ u≠r+g ∧
    s-u ∉ BY ∧ (u,s-u,-s)∉F ∧ (u-g,s-u,g-s)∉F := by
  simp [linkBadU,badZ,Equiv.subRight_apply,Equiv.subLeft_apply] at hu
  tauto

theorem badV_facts {BY BZ : Finset G} {F : Finset (CoreEdge G)} {g r s u v : G}
    (hv : v ∉ linkBadV BY BZ F g r s u) :
    -v∉BZ ∧ g-v∉BZ ∧ v≠s ∧ v≠s-g ∧ v≠s+g ∧ v≠r+s-u ∧
    v-r∉BY ∧ v-u∉BY ∧ (r,v-r,-v)∉F ∧ (r-g,v-r,g-v)∉F ∧
    (u,v-u,-v)∉F ∧ (u-g,v-u,g-v)∉F := by
  simp [linkBadV,badX,Equiv.subRight_apply,Equiv.subLeft_apply] at hv
  tauto

theorem three_injective {T : Type*} (f : Fin 3 → T)
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) :
    Function.Injective f := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 h).elim
    | exact (h02 h).elim
    | exact (h12 h).elim
    | exact (h01 h.symm).elim
    | exact (h02 h.symm).elim
    | exact (h12 h.symm).elim

omit [Fintype G] [DecidableEq G] in
/-- Pairwise projection injectivity of both switch matchings. -/
theorem link_injective {g r s u v : G}
    (hg : g≠0) (hu : u≠r) (hu₁ : u≠r-g) (hu₂ : u≠r+g)
    (hv : v≠s) (hv₁ : v≠s-g) (hv₂ : v≠s+g) (hv₃ : v≠r+s-u) :
    Function.Injective (fun i => (linkBefore g r s u v i).1) ∧
    Function.Injective (fun i => (linkBefore g r s u v i).2.1) ∧
    Function.Injective (fun i => (linkBefore g r s u v i).2.2) ∧
    Function.Injective (fun i => (linkAfter g r s u v i).1) ∧
    Function.Injective (fun i => (linkAfter g r s u v i).2.1) ∧
    Function.Injective (fun i => (linkAfter g r s u v i).2.2) := by
  have hx1 : r≠u := Ne.symm hu
  have hx2 : r≠u-g := by
    intro h
    exact hu₂ (sub_eq_iff_eq_add.mp h.symm)
  have hx3 : r-g≠u := Ne.symm hu₁
  have hx4 : r-g≠u-g := by simpa
  have hx5 : u≠u-g := by
    intro h
    exact hg (sub_eq_self.mp h.symm)
  have hy1 : v-r≠v-u := by simpa
  have hy2 : v-r≠s-u := by
    intro h
    apply hv₃
    calc
      v = (v-r)+r := by abel
      _ = (s-u)+r := by rw [h]
      _ = r+s-u := by abel
  have hy3 : v-u≠s-u := by simpa
  have hz1 : -v≠g-v := by
    intro h
    apply hg
    have H : 0-v=g-v := by simpa using h
    exact (sub_left_inj.mp H).symm
  have hz2 : -v≠-s := by simpa
  have hz3 : g-v≠-s := by
    intro h
    apply hv₂
    calc
      v = g-(g-v) := by abel
      _ = g-(-s) := by rw [h]
      _ = s+g := by abel
  have hz4 : g-v≠g-s := by simpa
  have hz5 : -v≠g-s := by
    intro h
    apply hv₁
    calc
      v = -(-v) := by abel
      _ = -(g-s) := by rw [h]
      _ = s-g := by abel
  exact ⟨three_injective _ hx2 hx1 (Ne.symm hx5),
    three_injective _ hy1 hy2 hy3, three_injective _ hz1 hz2 hz3,
    three_injective _ hx3 hx4 hx5, three_injective _ hy1 hy2 hy3,
    three_injective _ (Ne.symm hz1) hz4 hz5⟩

omit [Fintype G] in
/-- The projections covered by the two perfect matchings differ only in
the two endpoints, and share the seven support vertices. -/
theorem link_projections (g r s u v : G) :
    (Finset.univ.image (fun i => (linkBefore g r s u v i).1) = {r,u-g,u}) ∧
    (Finset.univ.image (fun i => (linkBefore g r s u v i).2.1) = {v-r,v-u,s-u}) ∧
    (Finset.univ.image (fun i => (linkBefore g r s u v i).2.2) = {-v,g-v,-s}) ∧
    (Finset.univ.image (fun i => (linkAfter g r s u v i).1) = {r-g,u,u-g}) ∧
    (Finset.univ.image (fun i => (linkAfter g r s u v i).2.1) = {v-r,v-u,s-u}) ∧
    (Finset.univ.image (fun i => (linkAfter g r s u v i).2.2) = {g-v,-v,g-s}) := by
  have H : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp [H,linkBefore,linkAfter]

/-- Every length-three switch supplied by the explicit counting lemma
is a pair of honest, label-valid matchings on the seven helper vertices
plus one of the two opposite endpoint pairs. -/
theorem link_switch_witness (X Y Z BX BY BZ : Finset G) (F : Finset (CoreEdge G))
    (g r s : G) (D : ℕ) (hg : g≠0)
    (hr : r∈X) (hrg : r-g∈X) (hs : -s∈Z) (hsg : g-s∈Z)
    (hDX : ∀ x, (F.filter fun e => e.1 = x).card ≤ D)
    (hDZ : ∀ z, (F.filter fun e => e.2.2 = z).card ≤ D)
    (hu : (Fintype.card G-Y.card)+2*BX.card+BY.card+3+2*D+Fintype.card G<2*X.card)
    (hv : 2*(Fintype.card G-Y.card)+2*BZ.card+2*BY.card+4+4*D+Fintype.card G<2*Z.card) :
    ∃ u v,
    (∀ i, let e := linkBefore g r s u v i
      e.1∈X ∧ e.2.1∈Y ∧ e.2.2∈Z ∧ e.1+e.2.1+e.2.2=0 ∧ e∉F) ∧
    (∀ i, let e := linkAfter g r s u v i
      e.1∈X ∧ e.2.1∈Y ∧ e.2.2∈Z ∧ e.1+e.2.1+e.2.2=0 ∧ e∉F) ∧
    (Function.Injective (fun i => (linkBefore g r s u v i).1) ∧
      Function.Injective (fun i => (linkBefore g r s u v i).2.1) ∧
      Function.Injective (fun i => (linkBefore g r s u v i).2.2) ∧
      Function.Injective (fun i => (linkAfter g r s u v i).1) ∧
      Function.Injective (fun i => (linkAfter g r s u v i).2.1) ∧
      Function.Injective (fun i => (linkAfter g r s u v i).2.2)) ∧
    u∉BX ∧ u-g∉BX ∧ -v∉BZ ∧ g-v∉BZ ∧ v-r∉BY ∧ v-u∉BY ∧ s-u∉BY ∧
    u≠r ∧ u≠r-g ∧ u≠r+g ∧ v≠s ∧ v≠s-g ∧ v≠s+g := by
  obtain ⟨u,v,huX,hugX,hvZ,hvgZ,huBad,hvBad,hsu,hvr,hvu⟩ :=
    link_clean_choice X Y Z BX BY BZ F g r s D hDX hDZ hu hv
  obtain ⟨hbu,hbug,hun,hun1,hun2,hbys,he30,he31⟩ := badU_facts huBad
  obtain ⟨hbv,hbvg,hvn,hvn1,hvn2,hvn3,hbyr,hbyu,he10,he11,he20,he21⟩ :=
    badV_facts hvBad
  refine ⟨u,v,?_,?_,link_injective hg hun hun1 hun2 hvn hvn1 hvn2 hvn3,
    hbu,hbug,hbv,hbvg,hbyr,hbyu,hbys,hun,hun1,hun2,hvn,hvn1,hvn2⟩
  · intro i
    fin_cases i
    · exact ⟨hr,hvr,hvZ,link_before_zero g r s u v 0,he10⟩
    · exact ⟨hugX,hvu,hvgZ,link_before_zero g r s u v 1,he21⟩
    · exact ⟨huX,hsu,hs,link_before_zero g r s u v 2,he30⟩
  · intro i
    fin_cases i
    · exact ⟨hrg,hvr,hvgZ,link_after_zero g r s u v 0,he11⟩
    · exact ⟨huX,hvu,hvZ,link_after_zero g r s u v 1,he20⟩
    · exact ⟨hugX,hsu,hsg,link_after_zero g r s u v 2,he31⟩

end DenseCyclicSums
