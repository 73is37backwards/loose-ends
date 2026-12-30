module
public import problems.dense_cyclic_sums.lean.LinkAvoid

@[expose] public section

noncomputable section

namespace DenseCyclicSums

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The selected replacement pairs and intermediate endpoint pair for a
formal edge with labels a,b,c. The third class uses negative outputs. -/
structure TripleSelection (X Y Z BX BY BZ : Finset G) (F : Finset (CoreEdge G))
    (a b c u0 v0 w0 : G) where
  u : G
  v : G
  w : G
  vu : v∈Z
  vx : -v-b∈X
  wx : w∈X
  wy : -w-c∈Y
  rx : c-v+w∈X
  uy : u∈Y
  uz : -u-a∈Z
  sz : v+b-u∈Z
  v_ne : v≠c
  u_ne : u≠u0
  vv_ne : v≠v0
  w_ne : w≠w0
  forbX1 : -v-b∉BX
  forbX2 : w∉BX
  forbX3 : c-v+w∉BX
  forbY1 : u∉BY
  forbY2 : -w-c∉BY
  forbZ1 : -u-a∉BZ
  forbZ2 : v∉BZ
  forbZ3 : v+b-u∉BZ
  x12 : -v-b≠w
  x13 : -v-b≠c-v+w
  x23 : w≠c-v+w
  y12 : u≠-w-c
  z12 : -u-a≠v
  z13 : -u-a≠v+b-u
  z23 : v≠v+b-u
  edge1 : (c-v+w,-w-c,v)∉F
  edge2 : (-v-b,u,v+b-u)∉F
  edge3 : (a,u,-u-a)∉F

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem choose_after_exclusion (A B : Finset G) (h : B.card<A.card) :
    ∃ a∈A, a∉B := Finset.exists_mem_notMem_of_card_lt_card h

omit [AddCommGroup G] in
private theorem three_inter_lower (A B C : Finset G) :
    A.card+B.card+C.card ≤ 2*Fintype.card G+(A∩B∩C).card := by
  have H := card_inter_lower A B
  have H' := card_inter_lower (A∩B) C
  omega

private theorem forbidden_fixed_z (F : Finset (CoreEdge G)) (v c : G) (D : ℕ)
    (hDZ : ∀ z, (F.filter fun e => e.2.2=z).card≤D) :
    (forbiddenPreimage F (fun w => (c-v+w,-w-c,v))).card≤D := by
  have he : forbiddenPreimage F (fun w => (c-v+w,-w-c,v)) =
      forbiddenPreimage (F.filter fun e => e.2.2=v) (fun w => (c-v+w,-w-c,v)) := by ext t; simp
  rw [he]
  apply le_trans (card_forbiddenPreimage _ _ ?_) (hDZ v)
  intro x y h
  exact add_left_cancel (congrArg Prod.fst h)

private theorem forbidden_fixed_x (F : Finset (CoreEdge G)) (x a : G) (D : ℕ)
    (hDX : ∀ x, (F.filter fun e => e.1=x).card≤D) :
    (forbiddenPreimage F (fun u => (x,u,a-u))).card≤D := by
  have he : forbiddenPreimage F (fun u => (x,u,a-u)) =
      forbiddenPreimage (F.filter fun e => e.1=x) (fun u => (x,u,a-u)) := by ext t; simp
  rw [he]
  exact (card_forbiddenPreimage _ _ (fun u v h => congrArg (fun e : CoreEdge G => e.2.1) h)).trans (hDX x)

/-- In the near-full regime each of the three choices can be made
successively. We use explicit intersections and bounded exclusions rather
than assuming a switch or a suitable tuple exists. -/
theorem choose_triple_selection (X Y Z BX BY BZ : Finset G) (F : Finset (CoreEdge G))
    (a b c u0 v0 w0 : G) (D : ℕ) (hzero : a+b+c=0)
    (hDX : ∀ x, (F.filter fun e => e.1=x).card≤D)
    (hDZ : ∀ z, (F.filter fun e => e.2.2=z).card≤D)
    (hv : Fintype.card G+BX.card+BZ.card+2 < X.card+Z.card)
    (hw : 2*Fintype.card G+2*BX.card+BY.card+3+D < 2*X.card+Y.card)
    (hu : 2*Fintype.card G+BY.card+2*BZ.card+4+2*D < Y.card+2*Z.card) :
    Nonempty (TripleSelection X Y Z BX BY BZ F a b c u0 v0 w0) := by
  classical
  let V := Z∩pullPerm (Equiv.subLeft (-b)) X
  let BV := BZ∪pullPerm (Equiv.subLeft (-b)) BX∪{c,v0}
  have hV : X.card+Z.card≤Fintype.card G+V.card := by
    have H := card_inter_lower Z (pullPerm (Equiv.subLeft (-b)) X)
    simp only [card_pullPerm] at H
    unfold V
    omega
  have hBV : BV.card≤BX.card+BZ.card+2 := by
    have H := Finset.card_union_le BZ (pullPerm (Equiv.subLeft (-b)) BX)
    have H' := Finset.card_union_le (BZ∪pullPerm (Equiv.subLeft (-b)) BX) ({c,v0}:Finset G)
    have H'' : ({c,v0}:Finset G).card≤2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    simp only [card_pullPerm] at H
    unfold BV
    omega
  obtain ⟨v,hvV,hvBad⟩ := choose_after_exclusion V BV (by omega)
  have hvFacts : v∈Z ∧ -v-b∈X := by
    have H : v∈Z ∧ -b-v∈X := by simpa [V, Equiv.subLeft_apply] using hvV
    exact ⟨H.1, by simpa only [show -v-b = -b-v by abel] using H.2⟩
  have hvBan : v∉BZ ∧ -v-b∉BX ∧ v≠c ∧ v≠v0 := by
    have H : v∉BZ ∧ -b-v∉BX ∧ v≠c ∧ v≠v0 := by
      simp [BV,Equiv.subLeft_apply,not_or] at hvBad
      tauto
    exact ⟨H.1, by simpa only [show -v-b = -b-v by abel] using H.2.1,H.2.2⟩
  let W := X∩pullPerm (Equiv.subLeft (-c)) Y∩pullPerm (Equiv.addLeft (c-v)) X
  let BW := BX∪pullPerm (Equiv.subLeft (-c)) BY∪pullPerm (Equiv.addLeft (c-v)) BX∪
    {-v-b,a,w0}∪forbiddenPreimage F (fun w => (c-v+w,-w-c,v))
  have hW : 2*X.card+Y.card≤2*Fintype.card G+W.card := by
    have H := three_inter_lower X (pullPerm (Equiv.subLeft (-c)) Y)
      (pullPerm (Equiv.addLeft (c-v)) X)
    simp only [card_pullPerm] at H
    unfold W
    omega
  have hBW : BW.card≤2*BX.card+BY.card+3+D := by
    let A1 := pullPerm (Equiv.subLeft (-c)) BY
    let A2 := pullPerm (Equiv.addLeft (c-v)) BX
    let A3 := ({-v-b,a,w0}:Finset G)
    let A4 := forbiddenPreimage F (fun w => (c-v+w,-w-c,v))
    change (BX∪A1∪A2∪A3∪A4).card≤_
    have H1 := Finset.card_union_le BX A1
    have H2 := Finset.card_union_le (BX∪A1) A2
    have H3 := Finset.card_union_le (BX∪A1∪A2) A3
    have H4 := Finset.card_union_le (BX∪A1∪A2∪A3) A4
    have h1 : A1.card=BY.card := by simp [A1]
    have h2 : A2.card=BX.card := by simp [A2]
    have h3 : A3.card≤3 := by
      unfold A3
      calc
        _ ≤ ({a,w0}:Finset G).card+1 := Finset.card_insert_le _ _
        _ ≤ (({w0}:Finset G).card+1)+1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have h4 : A4.card≤D := forbidden_fixed_z F v c D hDZ
    omega
  obtain ⟨w,hwW,hwBad⟩ := choose_after_exclusion W BW (by omega)
  have hwFacts : w∈X ∧ -w-c∈Y ∧ c-v+w∈X := by
    have H : w∈X ∧ -c-w∈Y ∧ c-v+w∈X := by
      simpa [W,Equiv.subLeft_apply] using hwW
    exact ⟨H.1, by simpa only [show -w-c = -c-w by abel] using H.2.1,H.2.2⟩
  have hwBan : w∉BX ∧ -w-c∉BY ∧ c-v+w∉BX ∧ w≠-v-b ∧ w≠a ∧ w≠w0 ∧
      (c-v+w,-w-c,v)∉F := by
    have H : w∉BX ∧ -c-w∉BY ∧ c-v+w∉BX ∧ w≠-v-b ∧ w≠a ∧ w≠w0 ∧
        (c-v+w,-w-c,v)∉F := by
      simp [BW,Equiv.subLeft_apply,not_or] at hwBad
      tauto
    exact ⟨H.1, by simpa only [show -w-c = -c-w by abel] using H.2.1,H.2.2⟩
  let U := Y∩pullPerm (Equiv.subLeft (-a)) Z∩pullPerm (Equiv.subLeft (v+b)) Z
  let BU := BY∪pullPerm (Equiv.subLeft (-a)) BZ∪pullPerm (Equiv.subLeft (v+b)) BZ∪
    {-w-c,-a-v,b,u0}∪forbiddenPreimage F (fun u => (-v-b,u,v+b-u))∪
    forbiddenPreimage F (fun u => (a,u,-u-a))
  have hU : Y.card+2*Z.card≤2*Fintype.card G+U.card := by
    have H := three_inter_lower Y (pullPerm (Equiv.subLeft (-a)) Z)
      (pullPerm (Equiv.subLeft (v+b)) Z)
    simp only [card_pullPerm] at H
    unfold U
    omega
  have hBU : BU.card≤BY.card+2*BZ.card+4+2*D := by
    let A1 := pullPerm (Equiv.subLeft (-a)) BZ
    let A2 := pullPerm (Equiv.subLeft (v+b)) BZ
    let A3 := ({-w-c,-a-v,b,u0}:Finset G)
    let A4 := forbiddenPreimage F (fun u => (-v-b,u,v+b-u))
    let A5 := forbiddenPreimage F (fun u => (a,u,-u-a))
    change (BY∪A1∪A2∪A3∪A4∪A5).card≤_
    have H1 := Finset.card_union_le BY A1
    have H2 := Finset.card_union_le (BY∪A1) A2
    have H3 := Finset.card_union_le (BY∪A1∪A2) A3
    have H4 := Finset.card_union_le (BY∪A1∪A2∪A3) A4
    have H5 := Finset.card_union_le (BY∪A1∪A2∪A3∪A4) A5
    have h1 : A1.card=BZ.card := by simp [A1]
    have h2 : A2.card=BZ.card := by simp [A2]
    have h3 : A3.card≤4 := by
      unfold A3
      calc
        _ ≤ ({-a-v,b,u0}:Finset G).card+1 := Finset.card_insert_le _ _
        _ ≤ ((({b,u0}:Finset G).card+1)+1) := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ (((({u0}:Finset G).card+1)+1)+1) := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have h4 : A4.card≤D := forbidden_fixed_x F (-v-b) (v+b) D hDX
    have h5 : A5.card≤D := by
      have he : (fun u : G => (a,u,-u-a)) = fun u => (a,u,-a-u) := by
        funext u; congr 1; abel_nf
      unfold A5
      rw [he]
      exact forbidden_fixed_x F a (-a) D hDX
    omega
  obtain ⟨u,huU,huBad⟩ := choose_after_exclusion U BU (by omega)
  have huFacts : u∈Y ∧ -u-a∈Z ∧ v+b-u∈Z := by
    have H : u∈Y ∧ -a-u∈Z ∧ v+b-u∈Z := by
      simpa [U,Equiv.subLeft_apply] using huU
    exact ⟨H.1,by simpa only [show -u-a = -a-u by abel] using H.2.1,H.2.2⟩
  have huBan : u∉BY ∧ -u-a∉BZ ∧ v+b-u∉BZ ∧ u≠-w-c ∧ u≠-a-v ∧ u≠b ∧ u≠u0 ∧
      (-v-b,u,v+b-u)∉F ∧ (a,u,-u-a)∉F := by
    have H : u∉BY ∧ -a-u∉BZ ∧ v+b-u∉BZ ∧ u≠-w-c ∧ u≠-a-v ∧ u≠b ∧ u≠u0 ∧
        (-v-b,u,v+b-u)∉F ∧ (a,u,-u-a)∉F := by
      simp [BU,Equiv.subLeft_apply,not_or] at huBad
      tauto
    exact ⟨H.1,by simpa only [show -u-a = -a-u by abel] using H.2.1,H.2.2⟩
  refine ⟨⟨u,v,w,hvFacts.1,hvFacts.2,hwFacts.1,hwFacts.2.1,hwFacts.2.2,
    huFacts.1,huFacts.2.1,huFacts.2.2,hvBan.2.2.1,huBan.2.2.2.2.2.2.1,
    hvBan.2.2.2,hwBan.2.2.2.2.2.1,hvBan.2.1,hwBan.1,hwBan.2.2.1,
    huBan.1,hwBan.2.1,huBan.2.1,hvBan.1,huBan.2.2.1,
    Ne.symm hwBan.2.2.2.1,?_,?_,huBan.2.2.2.1,?_,?_,?_,
    hwBan.2.2.2.2.2.2,huBan.2.2.2.2.2.2.2.1,huBan.2.2.2.2.2.2.2.2⟩⟩
  · intro h
    apply hwBan.2.2.2.2.1
    calc
      w = (-v-b) - (c-v) := by rw [h]; abel
      _ = a := by
        have h' : a = -(b+c) := by
          calc
            a = (a+b+c)-(b+c) := by abel
            _ = -(b+c) := by rw [hzero,zero_sub]
        rw [h']
        abel
  · intro h
    apply hvBan.2.2.1
    have hh : c-v=0 := by
      calc
        c-v = (c-v+w)-w := by abel
        _ = 0 := by rw [← h,sub_self]
    exact (sub_eq_zero.mp hh).symm
  · intro h
    apply huBan.2.2.2.2.1
    calc
      u = -(-u-a)-a := by abel
      _ = -a-v := by rw [h]; abel
  · intro h
    apply hvBan.2.2.1
    calc
      v = (v+b-u)-b+u := by abel
      _ = -a-b := by rw [← h]; abel
      _ = c := by
        calc
          -a-b = c-(a+b+c) := by abel
          _ = c := by rw [hzero,sub_zero]
  · intro h
    apply huBan.2.2.2.2.2.1
    calc
      u = v+b-(v+b-u) := by abel
      _ = b := by rw [← h]; abel

end DenseCyclicSums
