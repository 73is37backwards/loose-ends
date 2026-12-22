module


public import problems.nathanson_product_intersections.lean.Padding
public import problems.nathanson_product_intersections.lean.Supports

@[expose] public section
namespace ProductIntersection
variable {α : Type}

def HasOnList (mul : α→α→α) (h : Nat) (z : α) (W : List α) : Prop :=
  HasProduct mul h z (fun a => a ∈ W)

theorem witness_iff (mul : α→α→α) (h : Nat) (z : α) (A : α→Prop) :
    Supports.Witness (HasOnList mul h z) A ↔ HasProduct mul h z A := by
  constructor
  · rintro ⟨W,⟨t,ht,htp,htW⟩,hWA⟩
    exact ⟨t,ht,htp,fun x hx => hWA x (htW x hx)⟩
  · rintro ⟨t,ht,htp,htA⟩
    exact ⟨t,⟨t,ht,htp,fun _ hx => hx⟩,htA⟩

theorem all_comm_of_strict (mul : α→α→α) (h : Nat) (hc : CommAt mul h) (z : α) :
    Supports.Comm (HasOnList mul h z) := by
  classical
  intro A hd hw
  have hm : Descending A := fun m n hmn x hx => Supports.descending hd m n hmn x hx
  have hW (n : Nat) := (witness_iff mul h z (A n)).mp (hw n)
  apply (witness_iff mul h z _).mpr
  by_cases hs : AsymStrict A
  · exact hc A hm hs z hW
  · have hen : ∃ n, ∀ m, n<m → ∀ x, A n x → A m x := by
      apply Classical.byContradiction
      intro hn
      apply hs
      intro n
      apply Classical.byContradiction
      intro hx
      apply hn
      refine ⟨n,?_⟩
      intro m hnm x hnx
      apply Classical.byContradiction
      intro he
      exact hx ⟨m,hnm,x,hnx,he⟩
    obtain ⟨n,hen⟩ := hen
    obtain ⟨l,hl,hlp,hlA⟩ := hW n
    exact ⟨l,hl,hlp,fun x hx m =>
      if hm' : m≤n then hm m n hm' x (hlA x hx)
      else hen m (by omega) x (hlA x hx)⟩

theorem comm_iff_minimal (mul : α→α→α) (h : Nat) :
    CommAt mul h ↔ ∀ z, FinSupp (MinSupp (Valid mul h z)) := by
  constructor
  · intro hc z
    let F := HasOnList mul h z
    let M := MinSupp (Valid mul h z)
    have hbound : ∀ L, M L → L.length≤h := by
      intro L hL
      exact Nat.le_of_eq hL.1.1
    have hcontained : ∀ L, M L → F L := by
      intro L hL
      exact ⟨L,hL.1.1,hL.1.2,fun _ hx => hx⟩
    have hminimal : ∀ L W, M L → F W → Supports.Sub W L → Supports.Sub L W := by
      intro L W hL hW hWL x hx
      obtain ⟨t,ht,htp,htW⟩ := hW
      exact htW x (hL.2 t ⟨ht,htp⟩ (fun u hu => hWL u (htW u hu)) x hx)
    have hsame : ∀ L W, F L → Supports.Sub L W → Supports.Sub W L → F W := by
      rintro L W ⟨t,ht,htp,htL⟩ hLW _
      exact ⟨t,ht,htp,fun x hx => hLW x (htL x hx)⟩
    have hexists : ∀ W, F W → ∃ L, M L ∧ Supports.Sub L W := by
      rintro W ⟨t,ht,htp,htW⟩
      exact minimal_exists (Valid mul h z) W ⟨t,⟨ht,htp⟩,htW⟩
    have hpool := (Supports.minimal_iff h hbound hcontained hminimal hsame hexists).mp
      (all_comm_of_strict mul h hc z)
    obtain ⟨pool,hp⟩ := hpool
    exact ⟨pool,fun l hl => ⟨l,hp l hl,fun _ hx => hx,fun _ hx => hx⟩⟩
  · exact finite_support_comm mul h

def Problem8 (mul : α→α→α) : Prop :=
  (∃ h0, ∀ h, h0≤h → ∃ z, ¬TupleFinite mul h z) ∧
  ∀ h, 0<h → CommAt mul h

theorem problem8_characterization (mul : α→α→α) :
    Problem8 mul ↔
      (∃ z, ¬PairFinite mul z) ∧
      ∀ h, 0<h → ∀ z, FinSupp (MinSupp (Valid mul h z)) := by
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(eventual_infinite_iff_pair mul).mp h1,
      fun h hh => (comm_iff_minimal mul h).mp (h2 h hh)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(eventual_infinite_iff_pair mul).mpr h1,
      fun h hh => (comm_iff_minimal mul h).mpr (h2 h hh)⟩

theorem no_cancellative_problem8 (mul : α→α→α) (hl : LeftCancel mul) (hr : RightCancel mul) :
    ¬Problem8 mul := by
  intro hp
  obtain ⟨z,hz⟩ := (problem8_characterization mul).mp hp |>.1
  exact hz (pairs_finite_of_comm2 mul hl hr (hp.2 2 (by decide)) z)

end ProductIntersection
