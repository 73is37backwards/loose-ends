module

public import problems.ivan_jaffe_fork_isolate.lean.basic

/-! Choosing a cover with witnesses for every new coordinate. -/

@[expose] public section


namespace VHat
variable {α : Type*} [DecidableEq α]

/-- Every new coordinate of a step is isolated by an old row inside the upper endpoint. -/
def Good (F : Finset (Finset α)) (B D : Finset α) : Prop :=
  ∀ t ∈ D, t ∉ B → ∃ W ∈ F, t ∈ W ∧ W ≤ insert t B

omit [DecidableEq α] in
private theorem below_cover {F : Finset (Finset α)} {B D T U : Finset α}
    (h : Cov F B D) (hT : T ∈ F) (hBT : B ≤ T) (hX : B ≤ U) (hX' : U ≤ D)
    (hi : Inc T U) : Inc T D := by
  constructor
  · intro ht
    have hbt : B < T := lt_of_le_not_ge hBT (fun hh => hi.1 (hh.trans hX))
    have htd : T < D := lt_of_le_not_ge ht (fun hh => hi.2 (hX'.trans hh))
    exact h.2 T hT hbt htd
  · exact fun hh => hi.2 (hX'.trans hh)

/-- Select a maximal proper subrow under D containing a prescribed row. -/
theorem exists_child {F : Finset (Finset α)} {T D : Finset α}
    (ht : T ∈ F) (h : T < D) : ∃ B ∈ F, T ≤ B ∧ Cov F B D := by
  classical
  let G := F.filter fun X => T ≤ X ∧ X < D
  have htG : T ∈ G := Finset.mem_filter.mpr ⟨ht,le_rfl,h⟩
  obtain ⟨B,hBG,hmax⟩ := Finset.exists_max_image G Finset.card ⟨_,htG⟩
  obtain ⟨hb,htb,hbd⟩ := Finset.mem_filter.mp hBG
  refine ⟨B,hb,htb,hbd,?_⟩
  intro Z hz hbz hzd
  have hzG : Z ∈ G := Finset.mem_filter.mpr ⟨hz,htb.trans hbz.le,hzd⟩
  exact (not_lt_of_ge (hmax _ hzG)) (Finset.card_lt_card hbz)

/-- A bad step has a crossing row above its bottom, and another child escaping it. -/
theorem bad_cross {F : Finset (Finset α)} {L H B D : Finset α}
    (sat : Sat L H F) (anti : AntiLaw L F)
    (hb : B ∈ F) (hd : D ∈ F) (hLB : L < B) (hBD : Cov F B D)
    (hbad : ¬ Good F B D) :
    ∃ T ∈ F, B ≤ T ∧ Inc T D ∧ ∃ B' ∈ F, Cov F B' D ∧ ¬ B' ≤ T ∧ L < B' := by
  classical
  simp only [Good, not_forall, not_exists, not_and] at hbad
  obtain ⟨t,htD,htB,hno⟩ := hbad
  let X := insert t B
  have hBX : B ≤ X := Finset.subset_insert t B
  have hXD : X ≤ D := Finset.insert_subset htD hBD.1.le
  have htX : t ∈ X := Finset.mem_insert_self _ _
  have hxF : X ∉ F := fun hx => hno X hx htX le_rfl
  have hBLX := hLB.le.trans hBX
  have huX := hXD.trans (sat.bounds D hd).2
  have pick : ∀ {R T : Finset α}, R ∈ F → R < D → T ∈ F → B ≤ T → Inc T D →
      ¬ R ≤ T → L < R →
      ∃ U ∈ F, B ≤ U ∧ Inc U D ∧ ∃ B' ∈ F, Cov F B' D ∧ ¬ B' ≤ U ∧ L < B' := by
    intro R T hr hrd ht hbt hi hrt hlr
    obtain ⟨B',hb',hrb',hc⟩ := exists_child hr hrd
    exact ⟨T,ht,hbt,hi,B',hb',hc,fun hh => hrt (hrb'.trans hh),hlr.trans_le hrb'⟩
  rcases sat.new_roles hBLX huX hxF with h0 | h1 | h2
  · obtain ⟨P,hP,Q,hQ,Z,hZ,hXP,hXQ,hiPQ,hiZX,hiZP,hiZQ⟩ := h0
    exact False.elim (anti B hb hLB P hP Q hQ Z hZ hiPQ hiZP.symm hiZQ.symm
      (hBX.trans hXP.le) (hBX.trans hXQ.le))
  · obtain ⟨R,hR,T,hT,Z,hZ,hRX,hRT,hiXT,hiZR,hiZX,hiZT⟩ := h1
    have hrb : R ≤ B := by
      intro i hi
      have hh := Finset.mem_insert.mp (hRX.le hi)
      rcases hh with rfl | hh
      · exact False.elim (hno R hR hi hRX.le)
      · exact hh
    have hiZB : Inc Z B := ⟨fun hz => hiZX.1 (hz.trans hBX),
      fun hz => hiZR.2 (hrb.trans hz)⟩
    have hbt : B ≤ T := by
      by_contra hn
      have hiBT : Inc B T := ⟨hn,fun h => hiXT.2 (h.trans hBX)⟩
      have hrB : R < B := lt_of_le_not_ge hrb (fun h => hn (h.trans hRT.le))
      exact sat.free R hR B hb T hT Z hZ ⟨hrB,hRT,hiBT,hiZR,hiZB,hiZT⟩
    have hiTD := below_cover hBD hT hbt hBX hXD hiXT.symm
    have hzd : Z ≤ D := by
      by_contra hn
      have hiZD : Inc Z D := ⟨hn,fun h => hiZX.2 (hXD.trans h)⟩
      exact sat.free B hb D hd T hT Z hZ ⟨hBD.1,
        lt_of_le_not_ge hbt (fun h => hiXT.2 (h.trans hBX)),hiTD.symm,hiZB,hiZD,hiZT⟩
    have hlZ : L < Z := lt_of_le_not_ge (sat.bounds Z hZ).1 (fun h => hiZX.1 (h.trans hBLX))
    exact pick hZ (lt_of_le_not_ge hzd (fun h => hiZX.2 (hXD.trans h)))
      hT hbt hiTD hiZT.1 hlZ
  · obtain ⟨R,hR,P,hP,Q,hQ,hRP,hRQ,hiPQ,hiXR,hiXP,hiXQ⟩ := h2
    have hor : B ≤ P ∨ B ≤ Q := by
      by_contra! hn
      have hiBP : Inc B P := ⟨hn.1,fun h => hiXP.2 (h.trans hBX)⟩
      have hiBQ : Inc B Q := ⟨hn.2,fun h => hiXQ.2 (h.trans hBX)⟩
      have hiBR : Inc B R := ⟨fun h => hn.1 (h.trans hRP.le),
        fun h => hiXR.2 (h.trans hBX)⟩
      exact sat.free R hR P hP Q hQ B hb ⟨hRP,hRQ,hiPQ,hiBR,hiBP,hiBQ⟩
    have both : ¬(B ≤ P ∧ B ≤ Q) := by
      rintro ⟨hp,hq⟩
      have hpD := below_cover hBD hP hp hBX hXD hiXP.symm
      have hqD := below_cover hBD hQ hq hBX hXD hiXQ.symm
      exact anti B hb hLB P hP Q hQ D hd hiPQ hpD hqD hp hq
    have orient : ∀ {P Q : Finset α}, P ∈ F → Q ∈ F → Inc P Q →
        Inc X P → Inc X Q → B ≤ P → ¬ B ≤ Q →
        ∃ T ∈ F, B ≤ T ∧ Inc T D ∧ ∃ B' ∈ F, Cov F B' D ∧ ¬ B' ≤ T ∧ L < B' := by
      intro P Q hP hQ hiPQ hiXP hiXQ hbp hn
      have hpD := below_cover hBD hP hbp hBX hXD hiXP.symm
      have hiQB : Inc Q B := ⟨fun h => hiXQ.2 (h.trans hBX),hn⟩
      have hqd : Q ≤ D := by
        by_contra hnq
        have hiQD : Inc Q D := ⟨hnq,fun h => hiXQ.1 (hXD.trans h)⟩
        exact sat.free B hb P hP D hd Q hQ ⟨lt_of_le_not_ge hbp (fun h => hiXP.2 (h.trans hBX)),
          hBD.1,hpD,hiQB,hiPQ.symm,hiQD⟩
      have hlo : L < Q := lt_of_le_not_ge (sat.bounds Q hQ).1 (fun h => hiXQ.2 (h.trans hBLX))
      exact pick hQ (lt_of_le_not_ge hqd (fun h => hiXQ.1 (hXD.trans h)))
        hP hbp hpD hiPQ.2 hlo
    rcases hor with hp | hq
    · exact orient hP hQ hiPQ hiXP hiXQ hp (fun h => both ⟨hp,h⟩)
    · exact orient hQ hP hiPQ.symm hiXQ hiXP hq (fun h => both ⟨h,hq⟩)
/-- No central antichain or external poset result is needed: the crossing rows form a chain. -/
theorem good_child {F : Finset (Finset α)} {L H D : Finset α}
    (sat : Sat L H F) (anti : AntiLaw L F)
    (hd : D ∈ F) (hp : ∃ T ∈ F, L < T ∧ T < D) :
    ∃ B ∈ F, L < B ∧ Cov F B D ∧ Good F B D := by
  classical
  let G := F.filter fun X => L < X ∧ Cov F X D
  let U := F.filter fun T => Inc T D ∧ ∃ R ∈ F, L < R ∧ R ≤ T ∧ R ≤ D
  let C := fun B : Finset α => U.filter fun T => B ≤ T
  have cmp : ∀ T ∈ U, ∀ T' ∈ U, T ≤ T' ∨ T' ≤ T := by
    intro T ht T' ht'
    obtain ⟨htf,hit,R,hr,hlr,hrt,hrd⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'f,hit',_⟩ := Finset.mem_filter.mp ht'
    by_contra! h
    exact anti R hr hlr T htf D hd T' ht'f hit ⟨h.1,h.2⟩ hit'.symm hrt hrd
  obtain ⟨T,ht,hlT,htD⟩ := hp
  obtain ⟨B,hb,htb,hbd⟩ := exists_child ht htD
  have hbg : B ∈ G := Finset.mem_filter.mpr ⟨hb,hlT.trans_le htb,hbd⟩
  obtain ⟨B,hbg,hmin⟩ := Finset.exists_min_image G (fun X => (C X).card) ⟨B,hbg⟩
  obtain ⟨hb,hlb,hbd⟩ := Finset.mem_filter.mp hbg
  refine ⟨B,hb,hlb,hbd,?_⟩
  by_contra hbad
  obtain ⟨T,ht,hbt,hi,B',hb',hc,hB'T,hlB'⟩ := bad_cross sat anti hb hd hlb hbd hbad
  have htU : T ∈ U := Finset.mem_filter.mpr ⟨ht,hi,B,hb,hlb,hbt,hbd.1.le⟩
  have htC : T ∈ C B := Finset.mem_filter.mpr ⟨htU,hbt⟩
  have htC' : T ∉ C B' := fun h => hB'T (Finset.mem_filter.mp h).2
  have hsub : C B' ≤ C B := by
    intro T' ht'
    obtain ⟨ht'U, hh⟩ := Finset.mem_filter.mp ht'
    rcases cmp T htU T' ht'U with h | h
    · exact Finset.mem_filter.mpr ⟨ht'U,hbt.trans h⟩
    · exact False.elim (hB'T (hh.trans h))
  have hs : C B' < C B := lt_of_le_not_ge hsub (fun h => htC' (h htC))
  have hh := hmin B' (Finset.mem_filter.mpr ⟨hb',hlB',hc⟩)
  exact (not_lt_of_ge hh) (Finset.card_lt_card hs)

end VHat
