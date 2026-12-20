module

public import problems.ddzs_transitive_saturation.lean.seed

/-! The nineteen-vertex colouring and its finite saturation certificates. -/

@[expose] public section

namespace TransitiveSaturation
/-- Bit position choose(c,3)+choose(b,2)+a of an explicit integer. -/
def witness (a b c : Nat) : Bool :=
  Nat.testBit 4036371488267068224624443091610547801594878590730309317177850791222792586860139015600709882205575755877644905915859800788883884453446506894998487226871230825366027364849342434362083188145569036492376322364970304243118671098025258924704864119556381477713127915723396782581261940691480525922305 ((c*(c-1)*(c-2))/6 + (b*(b-1))/2+a)

private theorem witness_tr_finite :
    ∀ d : Fin 19, ∀ c : Fin d.val, ∀ b : Fin c.val, ∀ a : Fin b.val,
      witness a b c = witness b c d →
        witness a b d = witness a b c ∧ witness a c d = witness a b c := by decide +kernel
private theorem witness_free_finite :
    ∀ e : Fin 19, ∀ d : Fin e.val, ∀ c : Fin d.val, ∀ b : Fin c.val, ∀ a : Fin b.val,
      ¬ (witness a b c = witness b c d ∧ witness b c d = witness c d e) := by decide +kernel
private theorem witness_tr : Tr 19 witness := by
  intro a b c d hab hbc hcd hd
  exact witness_tr_finite ⟨d,hd⟩ ⟨c,hcd⟩ ⟨b,hbc⟩ ⟨a,hab⟩
private theorem witness_free : Free5 19 witness := by
  intro a b c d e hab hbc hcd hde he
  exact witness_free_finite ⟨e,he⟩ ⟨d,hde⟩ ⟨c,hcd⟩ ⟨b,hbc⟩ ⟨a,hab⟩

private theorem pX11_00 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → w = true → x = true → v = false := by decide +kernel
private theorem p000_bad : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = false → w = false → x = false → False := by decide +kernel
private theorem pX00_01 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → w = false → x = false → v = true := by decide +kernel
private theorem p1X1_10 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = true → x = true → w = false := by decide +kernel
private theorem p0X0_11 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = false → x = false → w = true := by decide +kernel
private theorem p00X_21 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = false → w = false → x = true := by decide +kernel
private theorem p111_bad : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = true → w = true → x = true → False := by decide +kernel
private theorem t1XX1_21 : ∀ v w x y : Bool, (v = y → w = v ∧ x = v) → v = true → y = true → x = true := by decide +kernel
private theorem t01XX_31 : ∀ v w x y : Bool, (v = y → w = v ∧ x = v) → v = false → w = true → y = true := by decide +kernel
private theorem t10X1_bad : ∀ v w x y : Bool, (v = y → w = v ∧ x = v) → v = true → w = false → y = true → False := by decide +kernel
private theorem p11X_20 : ∀ v w x : Bool, (¬ (v = w ∧ w = x)) → v = true → w = true → x = false := by decide +kernel
private theorem t0XX0_20 : ∀ v w x y : Bool, (v = y → w = v ∧ x = v) → v = false → y = false → x = false := by decide +kernel

private theorem gap0 (D : Coloring) (hE : EmbedsAt 19 0 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_1_2 : D 1 2 3 = true := (hE 0 1 2 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_2_9 : D 2 3 10 = true := (hE 1 2 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 0 1 2 = false := pX11_00 _ _ _ (hP 0 1 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_2 o1_2_9
  have o0_1_3 : D 1 2 4 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_3_4 : D 2 4 5 = false := (hE 1 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p000_bad _ _ _ (hP 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o0_1_3 o1_3_4

private theorem gap1 (D : Coloring) (hE : EmbedsAt 19 1 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o1_2_3 : D 2 3 4 = false := (hE 1 2 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o2_3_4 : D 3 4 5 = false := (hE 2 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 1 2 3 = true := pX00_01 _ _ _ (hP 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_2_3 o2_3_4
  have o1_2_9 : D 2 3 10 = true := (hE 1 2 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 0 1 2 = false := pX11_00 _ _ _ (hP 0 1 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o1_2_9
  have o1_3_5 : D 2 4 6 = true := (hE 1 3 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_5_9 : D 4 6 10 = true := (hE 3 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 1 2 4 = false := pX11_00 _ _ _ (hP 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_3_5 o3_5_9
  have o1_3_4 : D 2 4 5 = false := (hE 1 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p000_bad _ _ _ (hP 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 h2 o1_3_4

private theorem gap2 (D : Coloring) (hE : EmbedsAt 19 2 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o2_3_5 : D 3 4 6 = true := (hE 2 3 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_5_9 : D 4 6 10 = true := (hE 3 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 2 3 4 = false := pX11_00 _ _ _ (hP 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_3_5 o3_5_9
  have o2_3_4 : D 3 4 5 = false := (hE 2 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 1 2 3 = true := pX00_01 _ _ _ (hP 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o2_3_4
  have o2_9_10 : D 3 10 11 = false := (hE 2 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 2 3 10 = true := pX00_01 _ _ _ (hP 2 3 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_9_10 o9_10_11
  have h3 : D 0 1 2 = false := pX11_00 _ _ _ (hP 0 1 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 h2
  have o3_5_12 : D 4 6 13 = false := (hE 3 5 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o5_12_13 : D 6 13 14 = false := (hE 5 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 2 4 6 = true := pX00_01 _ _ _ (hP 2 4 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o3_5_12 o5_12_13
  have h5 : D 1 2 4 = false := pX11_00 _ _ _ (hP 1 2 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h4 o3_5_9
  have o3_4_5 : D 4 5 6 = true := (hE 3 4 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_5_9 : D 5 6 10 = true := (hE 4 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 2 4 5 = false := pX11_00 _ _ _ (hP 2 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o3_4_5 o4_5_9
  exact p000_bad _ _ _ (hP 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 h5 h6

private theorem gap3 (D : Coloring) (hE : EmbedsAt 19 3 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 3 10 11 = false := pX11_00 _ _ _ (hP 3 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 2 3 10 = true := pX00_01 _ _ _ (hP 2 3 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o9_10_11
  have o0_1_2 : D 0 1 2 = true := (hE 0 1 2 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 1 2 3 = false := p1X1_10 _ _ _ (hP 0 1 2 3 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_2 h1
  have o3_5_12 : D 4 6 13 = false := (hE 3 5 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o5_12_13 : D 6 13 14 = false := (hE 5 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 3 4 6 = true := pX00_01 _ _ _ (hP 3 4 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o3_5_12 o5_12_13
  have o3_5_9 : D 4 6 10 = true := (hE 3 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 2 3 4 = false := pX11_00 _ _ _ (hP 2 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o3_5_9
  have o3_4_5 : D 4 5 6 = true := (hE 3 4 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_5_9 : D 5 6 10 = true := (hE 4 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 3 4 5 = false := pX11_00 _ _ _ (hP 3 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o3_4_5 o4_5_9
  exact p000_bad _ _ _ (hP 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h4 h5

private theorem gap4 (D : Coloring) (hE : EmbedsAt 19 4 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o4_5_12 : D 5 6 13 = false := (hE 4 5 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o5_12_13 : D 6 13 14 = false := (hE 5 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 4 5 6 = true := pX00_01 _ _ _ (hP 4 5 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o4_5_12 o5_12_13
  have o4_5_9 : D 5 6 10 = true := (hE 4 5 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 3 4 5 = false := pX11_00 _ _ _ (hP 3 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o4_5_9
  have o0_1_3 : D 0 1 3 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 1 3 4 = true := p0X0_11 _ _ _ (hP 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_3 h1
  have o5_9_10 : D 6 10 11 = false := (hE 5 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 4 6 10 = true := pX00_01 _ _ _ (hP 4 6 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o5_9_10 o9_10_11
  have h4 : D 3 4 6 = false := p1X1_10 _ _ _ (hP 1 3 4 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h3
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 4 10 11 = false := pX11_00 _ _ _ (hP 4 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  have h6 : D 2 4 10 = true := pX00_01 _ _ _ (hP 2 4 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 o9_10_11
  have o0_1_2 : D 0 1 2 = true := (hE 0 1 2 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 1 2 4 = false := p1X1_10 _ _ _ (hP 0 1 2 4 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_2 h6
  have o5_6_7 : D 6 7 8 = true := (hE 5 6 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o6_7_9 : D 7 8 10 = true := (hE 6 7 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 4 6 7 = false := pX11_00 _ _ _ (hP 4 6 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o5_6_7 o6_7_9
  have h9 : D 2 4 6 = true := p0X0_11 _ _ _ (hP 1 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)) h7 h8
  have o5_12_15 : D 6 13 16 = true := (hE 5 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h10 : D 4 6 13 = false := p1X1_10 _ _ _ (hP 2 4 6 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h9 o5_12_15
  exact p000_bad _ _ _ (hP 3 4 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h4 h10 o5_12_13

private theorem gap5 (D : Coloring) (hE : EmbedsAt 19 5 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 5 10 11 = false := pX11_00 _ _ _ (hP 5 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 2 5 10 = true := pX00_01 _ _ _ (hP 2 5 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o9_10_11
  have o0_1_2 : D 0 1 2 = true := (hE 0 1 2 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 1 2 5 = false := p1X1_10 _ _ _ (hP 0 1 2 5 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_2 h1
  have o5_6_7 : D 6 7 8 = true := (hE 5 6 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o6_7_9 : D 7 8 10 = true := (hE 6 7 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 5 6 7 = false := pX11_00 _ _ _ (hP 5 6 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o5_6_7 o6_7_9
  have h4 : D 2 5 6 = true := p0X0_11 _ _ _ (hP 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h3
  have o0_1_3 : D 0 1 3 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_3_4 : D 1 3 4 = false := (hE 1 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 3 4 5 = true := p00X_21 _ _ _ (hP 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_3 o1_3_4
  have o5_9_10 : D 6 10 11 = false := (hE 5 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 5 6 10 = true := pX00_01 _ _ _ (hP 5 6 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o5_9_10 o9_10_11
  have h7 : D 4 5 6 = false := p1X1_10 _ _ _ (hP 3 4 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 h6
  have o5_12_13 : D 6 13 14 = false := (hE 5 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 5 6 13 = true := p0X0_11 _ _ _ (hP 4 5 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h7 o5_12_13
  have o5_12_15 : D 6 13 16 = true := (hE 5 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p111_bad _ _ _ (hP 2 5 6 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h4 h8 o5_12_15

private theorem gap6 (D : Coloring) (hE : EmbedsAt 19 6 witness D) (hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 6 10 11 = false := pX11_00 _ _ _ (hP 6 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 5 6 10 = true := pX00_01 _ _ _ (hP 5 6 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o9_10_11
  have o0_3_5 : D 0 3 5 = true := (hE 0 3 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 3 5 6 = false := p1X1_10 _ _ _ (hP 0 3 5 6 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_5 h1
  have o0_1_3 : D 0 1 3 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_3_4 : D 1 3 4 = false := (hE 1 3 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 3 4 6 = true := p00X_21 _ _ _ (hP 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_3 o1_3_4
  have o6_9_10 : D 7 10 11 = false := (hE 6 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 6 7 10 = true := pX00_01 _ _ _ (hP 6 7 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o6_9_10 o9_10_11
  have h5 : D 4 6 7 = false := p1X1_10 _ _ _ (hP 3 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 h4
  have o6_7_8 : D 7 8 9 = false := (hE 6 7 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 6 7 8 = true := p0X0_11 _ _ _ (hP 4 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 o6_7_8
  have o6_7_9 : D 7 8 10 = true := (hE 6 7 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 5 6 7 = false := pX11_00 _ _ _ (hP 5 6 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h6 o6_7_9
  have o0_1_5 : D 0 1 5 = false := (hE 0 1 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 1 5 6 = true := p0X0_11 _ _ _ (hP 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_5 h7
  have o6_12_13 : D 7 13 14 = false := (hE 6 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h9 : D 6 7 13 = true := p0X0_11 _ _ _ (hP 4 6 7 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 o6_12_13
  have o6_12_15 : D 7 13 16 = true := (hE 6 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h10 : D 6 13 16 = true := t1XX1_21 _ _ _ _ (hT 6 7 13 16 (by decide) (by decide) (by decide) (by decide)) h9 o6_12_15
  have h11 : D 5 6 13 = false := p1X1_10 _ _ _ (hP 1 5 6 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h8 h10
  have o12_13_14 : D 13 14 15 = true := (hE 12 13 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o13_14_15 : D 14 15 16 = true := (hE 13 14 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h12 : D 6 13 14 = false := pX11_00 _ _ _ (hP 6 13 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o12_13_14 o13_14_15
  exact p000_bad _ _ _ (hP 3 5 6 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h11 h12

private theorem gap7 (D : Coloring) (hE : EmbedsAt 19 7 witness D) (hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 7 10 11 = false := pX11_00 _ _ _ (hP 7 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 6 7 10 = true := pX00_01 _ _ _ (hP 6 7 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 o9_10_11
  have o0_4_6 : D 0 4 6 = true := (hE 0 4 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 4 6 7 = false := p1X1_10 _ _ _ (hP 0 4 6 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_6 h1
  have o0_1_3 : D 0 1 3 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_3_6 : D 1 3 6 = false := (hE 1 3 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 3 6 7 = true := p00X_21 _ _ _ (hP 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_3 o1_3_6
  have o7_9_10 : D 8 10 11 = false := (hE 7 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 7 8 10 = true := pX00_01 _ _ _ (hP 7 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o7_9_10 o9_10_11
  have h5 : D 6 7 8 = false := p1X1_10 _ _ _ (hP 3 6 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 h4
  have h6 : D 7 8 9 = true := p00X_21 _ _ _ (hP 4 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h5
  have o7_8_9 : D 8 9 10 = true := (hE 7 8 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 5 7 8 = false := pX11_00 _ _ _ (hP 5 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h6 o7_8_9
  have o0_1_5 : D 0 1 5 = false := (hE 0 1 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 1 5 7 = true := p0X0_11 _ _ _ (hP 0 1 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_5 h7
  have o1_5_6 : D 1 5 6 = false := (hE 1 5 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h9 : D 5 6 7 = true := p00X_21 _ _ _ (hP 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_5 o1_5_6
  have o4_6_11 : D 4 6 12 = true := (hE 4 6 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h10 : D 6 7 12 = true := t01XX_31 _ _ _ _ (hT 4 6 7 12 (by decide) (by decide) (by decide) (by decide)) h2 o4_6_11
  have h11 : D 5 7 12 = true := t1XX1_21 _ _ _ _ (hT 5 6 7 12 (by decide) (by decide) (by decide) (by decide)) h9 h10
  have o1_5_11 : D 1 5 12 = false := (hE 1 5 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact t10X1_bad _ _ _ _ (hT 1 5 7 12 (by decide) (by decide) (by decide) (by decide)) h8 o1_5_11 h11

private theorem gap8 (D : Coloring) (hE : EmbedsAt 19 8 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_1_3 : D 0 1 3 = false := (hE 0 1 3 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_3_7 : D 1 3 7 = false := (hE 1 3 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 3 7 8 = true := p00X_21 _ _ _ (hP 0 1 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_3 o1_3_7
  have o8_9_10 : D 9 10 11 = false := (hE 8 9 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 8 9 10 = true := pX00_01 _ _ _ (hP 8 9 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o8_9_10 o9_10_11
  have h2 : D 7 8 9 = false := p1X1_10 _ _ _ (hP 3 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h1
  have o4_6_7 : D 4 6 7 = false := (hE 4 6 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 6 7 8 = true := p0X0_11 _ _ _ (hP 4 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)) o4_6_7 h2
  have o5_6_7 : D 5 6 7 = true := (hE 5 6 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 7 8 10 = false := p11X_20 _ _ _ (hP 5 6 7 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o5_6_7 h3
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 8 10 11 = false := pX11_00 _ _ _ (hP 8 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 o10_12_15
  exact p000_bad _ _ _ (hP 7 8 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h4 h5 o9_10_11

private theorem gap9 (D : Coloring) (hE : EmbedsAt 19 9 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 6 8 9 = true := p00X_21 _ _ _ (hP 0 1 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 8 9 10 = false := p11X_20 _ _ _ (hP 2 6 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h0
  have o9_10_11 : D 10 11 12 = false := (hE 9 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 9 10 11 = true := p0X0_11 _ _ _ (hP 8 9 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 o9_10_11
  have o9_10_12 : D 10 11 13 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p111_bad _ _ _ (hP 9 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 o9_10_12 o10_12_15

private theorem gap10 (D : Coloring) (hE : EmbedsAt 19 10 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_1_2 : D 0 1 2 = true := (hE 0 1 2 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_2_9 : D 1 2 9 = true := (hE 1 2 9 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 2 9 10 = false := p11X_20 _ _ _ (hP 0 1 2 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_2 o1_2_9
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 6 8 10 = true := p00X_21 _ _ _ (hP 0 1 6 8 10 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 8 10 11 = false := p11X_20 _ _ _ (hP 2 6 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h1
  have o10_12_13 : D 11 13 14 = false := (hE 10 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 10 11 13 = true := p0X0_11 _ _ _ (hP 8 10 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 o10_12_13
  have o10_12_15 : D 11 13 16 = true := (hE 10 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 9 10 11 = false := pX11_00 _ _ _ (hP 9 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o10_12_15
  have o10_11_12 : D 11 12 13 = true := (hE 10 11 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o11_12_15 : D 12 13 16 = true := (hE 11 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 10 11 12 = false := pX11_00 _ _ _ (hP 10 11 12 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o10_11_12 o11_12_15
  exact p000_bad _ _ _ (hP 2 9 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h4 h5

private theorem gap11 (D : Coloring) (hE : EmbedsAt 19 11 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_3_5 : D 0 3 5 = true := (hE 0 3 5 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_5_10 : D 3 5 10 = true := (hE 3 5 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 5 10 11 = false := p11X_20 _ _ _ (hP 0 3 5 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_5 o3_5_10
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 6 8 11 = true := p00X_21 _ _ _ (hP 0 1 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 8 11 12 = false := p11X_20 _ _ _ (hP 2 6 8 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h1
  have o11_12_13 : D 12 13 14 = false := (hE 11 12 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 11 12 13 = true := p0X0_11 _ _ _ (hP 8 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 o11_12_13
  have o11_12_15 : D 12 13 16 = true := (hE 11 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 10 11 12 = false := pX11_00 _ _ _ (hP 10 11 12 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o11_12_15
  have o0_1_10 : D 0 1 10 = false := (hE 0 1 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 1 10 11 = true := p0X0_11 _ _ _ (hP 0 1 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_10 h4
  have h6 : D 8 11 13 = false := p11X_20 _ _ _ (hP 2 6 8 11 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h1
  have o12_15_16 : D 13 16 17 = false := (hE 12 15 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 11 13 16 = true := p0X0_11 _ _ _ (hP 8 11 13 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h6 o12_15_16
  have h8 : D 10 11 13 = false := p1X1_10 _ _ _ (hP 1 10 11 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 h7
  have o12_13_14 : D 13 14 15 = true := (hE 12 13 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o13_14_15 : D 14 15 16 = true := (hE 13 14 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h9 : D 11 13 14 = false := pX11_00 _ _ _ (hP 11 13 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o12_13_14 o13_14_15
  exact p000_bad _ _ _ (hP 5 10 11 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h8 h9

private theorem gap12 (D : Coloring) (hE : EmbedsAt 19 12 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_4_6 : D 0 4 6 = true := (hE 0 4 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_6_11 : D 4 6 11 = true := (hE 4 6 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 6 11 12 = false := p11X_20 _ _ _ (hP 0 4 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_6 o4_6_11
  have o0_1_10 : D 0 1 10 = false := (hE 0 1 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_10_11 : D 1 10 11 = false := (hE 1 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 10 11 12 = true := p00X_21 _ _ _ (hP 0 1 10 11 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_10 o1_10_11
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 6 8 12 = true := p00X_21 _ _ _ (hP 0 1 6 8 12 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 8 12 13 = false := p11X_20 _ _ _ (hP 2 6 8 12 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h2
  have o12_15_16 : D 13 16 17 = false := (hE 12 15 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 12 13 16 = true := p0X0_11 _ _ _ (hP 8 12 13 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o12_15_16
  have h5 : D 11 12 13 = false := p1X1_10 _ _ _ (hP 10 11 12 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 h4
  have o12_13_14 : D 13 14 15 = true := (hE 12 13 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o13_14_15 : D 14 15 16 = true := (hE 13 14 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 12 13 14 = false := pX11_00 _ _ _ (hP 12 13 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o12_13_14 o13_14_15
  exact p000_bad _ _ _ (hP 6 11 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h5 h6

private theorem gap13 (D : Coloring) (hE : EmbedsAt 19 13 witness D) (hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_4_7 : D 0 4 7 = true := (hE 0 4 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_7_12 : D 4 7 12 = true := (hE 4 7 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 7 12 13 = false := p11X_20 _ _ _ (hP 0 4 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_7 o4_7_12
  have o15_16_17 : D 16 17 18 = true := (hE 15 16 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o16_17_18 : D 17 18 19 = true := (hE 16 17 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 13 16 17 = false := pX11_00 _ _ _ (hP 13 16 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o15_16_17 o16_17_18
  have h2 : D 12 13 16 = true := p0X0_11 _ _ _ (hP 7 12 13 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h1
  have o9_10_12 : D 9 10 12 = true := (hE 9 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 10 12 13 = false := p1X1_10 _ _ _ (hP 9 10 12 13 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o9_10_12 h2
  have o3_10_12 : D 3 10 12 = false := (hE 3 10 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 3 12 13 = false := t0XX0_20 _ _ _ _ (hT 3 10 12 13 (by decide) (by decide) (by decide) (by decide)) o3_10_12 h3
  have o0_4_6 : D 0 4 6 = true := (hE 0 4 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_6_11 : D 4 6 11 = true := (hE 4 6 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 6 11 13 = false := p11X_20 _ _ _ (hP 0 4 6 11 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_6 o4_6_11
  have o0_1_10 : D 0 1 10 = false := (hE 0 1 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_10_11 : D 1 10 11 = false := (hE 1 10 11 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 10 11 13 = true := p00X_21 _ _ _ (hP 0 1 10 11 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_10 o1_10_11
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 6 8 13 = true := p00X_21 _ _ _ (hP 0 1 6 8 13 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 8 13 14 = false := p11X_20 _ _ _ (hP 2 6 8 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h7
  have o13_15_16 : D 14 16 17 = false := (hE 13 15 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h9 : D 13 14 16 = true := p0X0_11 _ _ _ (hP 8 13 14 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h8 o13_15_16
  have h10 : D 11 13 14 = false := p1X1_10 _ _ _ (hP 10 11 13 14 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h6 h9
  have h11 : D 13 14 15 = true := p00X_21 _ _ _ (hP 6 11 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)) h5 h10
  have o13_14_15 : D 14 15 16 = true := (hE 13 14 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h12 : D 12 13 14 = false := pX11_00 _ _ _ (hP 12 13 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h11 o13_14_15
  have o0_3_12 : D 0 3 12 = false := (hE 0 3 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p000_bad _ _ _ (hP 0 3 12 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_12 h4 h12

private theorem gap14 (D : Coloring) (hE : EmbedsAt 19 14 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_4_7 : D 0 4 7 = true := (hE 0 4 7 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_7_13 : D 4 7 13 = true := (hE 4 7 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 7 13 14 = false := p11X_20 _ _ _ (hP 0 4 7 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_7 o4_7_13
  have o0_1_10 : D 0 1 10 = false := (hE 0 1 10 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_10_13 : D 1 10 13 = false := (hE 1 10 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 10 13 14 = true := p00X_21 _ _ _ (hP 0 1 10 13 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_10 o1_10_13
  have o0_1_6 : D 0 1 6 = false := (hE 0 1 6 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_6_8 : D 1 6 8 = false := (hE 1 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 6 8 14 = true := p00X_21 _ _ _ (hP 0 1 6 8 14 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_6 o1_6_8
  have o2_6_8 : D 2 6 8 = true := (hE 2 6 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 8 14 15 = false := p11X_20 _ _ _ (hP 2 6 8 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_6_8 h2
  have o14_15_16 : D 15 16 17 = false := (hE 14 15 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 14 15 16 = true := p0X0_11 _ _ _ (hP 8 14 15 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o14_15_16
  have h5 : D 13 14 15 = false := p1X1_10 _ _ _ (hP 10 13 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 h4
  have o0_3_13 : D 0 3 13 = false := (hE 0 3 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h6 : D 3 13 14 = true := p0X0_11 _ _ _ (hP 0 3 13 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_13 h5
  have o1_3_13 : D 1 3 13 = true := (hE 1 3 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h7 : D 13 14 16 = false := p11X_20 _ _ _ (hP 1 3 13 14 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_3_13 h6
  have o15_16_17 : D 16 17 18 = true := (hE 15 16 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o16_17_18 : D 17 18 19 = true := (hE 16 17 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h8 : D 14 16 17 = false := pX11_00 _ _ _ (hP 14 16 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o15_16_17 o16_17_18
  exact p000_bad _ _ _ (hP 7 13 14 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h7 h8

private theorem gap15 (D : Coloring) (hE : EmbedsAt 19 15 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o1_3_8 : D 1 3 8 = true := (hE 1 3 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_8_14 : D 3 8 14 = true := (hE 3 8 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 8 14 15 = false := p11X_20 _ _ _ (hP 1 3 8 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_3_8 o3_8_14
  have o0_1_4 : D 0 1 4 = false := (hE 0 1 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_4_14 : D 1 4 14 = false := (hE 1 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 4 14 15 = true := p00X_21 _ _ _ (hP 0 1 4 14 15 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_4 o1_4_14
  have o2_4_14 : D 2 4 14 = true := (hE 2 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 14 15 16 = false := p11X_20 _ _ _ (hP 2 4 14 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_4_14 h1
  have h3 : D 15 16 17 = true := p00X_21 _ _ _ (hP 8 14 15 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h2
  have o15_16_17 : D 16 17 18 = true := (hE 15 16 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o16_17_18 : D 17 18 19 = true := (hE 16 17 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p111_bad _ _ _ (hP 15 16 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 o15_16_17 o16_17_18

private theorem gap16 (D : Coloring) (hE : EmbedsAt 19 16 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_4_12 : D 0 4 12 = true := (hE 0 4 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o4_12_15 : D 4 12 15 = true := (hE 4 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 12 15 16 = false := p11X_20 _ _ _ (hP 0 4 12 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_4_12 o4_12_15
  have o7_12_15 : D 7 12 15 = false := (hE 7 12 15 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 15 16 17 = true := p00X_21 _ _ _ (hP 7 12 15 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o7_12_15 h0
  have o1_3_8 : D 1 3 8 = true := (hE 1 3 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_8_14 : D 3 8 14 = true := (hE 3 8 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 8 14 16 = false := p11X_20 _ _ _ (hP 1 3 8 14 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_3_8 o3_8_14
  have o0_1_4 : D 0 1 4 = false := (hE 0 1 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_4_14 : D 1 4 14 = false := (hE 1 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 4 14 16 = true := p00X_21 _ _ _ (hP 0 1 4 14 16 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_4 o1_4_14
  have o2_4_14 : D 2 4 14 = true := (hE 2 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 14 16 17 = false := p11X_20 _ _ _ (hP 2 4 14 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_4_14 h3
  have h5 : D 16 17 18 = true := p00X_21 _ _ _ (hP 8 14 16 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)) h2 h4
  have o16_17_18 : D 17 18 19 = true := (hE 16 17 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p111_bad _ _ _ (hP 15 16 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) h1 h5 o16_17_18

private theorem gap17 (D : Coloring) (hE : EmbedsAt 19 17 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_1_12 : D 0 1 12 = false := (hE 0 1 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_12_16 : D 1 12 16 = false := (hE 1 12 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 12 16 17 = true := p00X_21 _ _ _ (hP 0 1 12 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_12 o1_12_16
  have o0_6_13 : D 0 6 13 = true := (hE 0 6 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o6_13_16 : D 6 13 16 = true := (hE 6 13 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 13 16 17 = false := p11X_20 _ _ _ (hP 0 6 13 16 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_6_13 o6_13_16
  have o4_13_16 : D 4 13 16 = false := (hE 4 13 16 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 16 17 18 = true := p00X_21 _ _ _ (hP 4 13 16 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)) o4_13_16 h1
  have o1_3_8 : D 1 3 8 = true := (hE 1 3 8 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_8_14 : D 3 8 14 = true := (hE 3 8 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h3 : D 8 14 17 = false := p11X_20 _ _ _ (hP 1 3 8 14 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_3_8 o3_8_14
  have o0_1_4 : D 0 1 4 = false := (hE 0 1 4 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o1_4_14 : D 1 4 14 = false := (hE 1 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h4 : D 4 14 17 = true := p00X_21 _ _ _ (hP 0 1 4 14 17 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_1_4 o1_4_14
  have o2_4_14 : D 2 4 14 = true := (hE 2 4 14 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h5 : D 14 17 18 = false := p11X_20 _ _ _ (hP 2 4 14 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)) o2_4_14 h4
  have h6 : D 17 18 19 = true := p00X_21 _ _ _ (hP 8 14 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) h3 h5
  exact p111_bad _ _ _ (hP 12 16 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) h0 h2 h6

private theorem gap18 (D : Coloring) (hE : EmbedsAt 19 18 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_6_13 : D 0 6 13 = true := (hE 0 6 13 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o6_13_17 : D 6 13 17 = true := (hE 6 13 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 13 17 18 = false := p11X_20 _ _ _ (hP 0 6 13 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_6_13 o6_13_17
  have o0_3_12 : D 0 3 12 = false := (hE 0 3 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_12_17 : D 3 12 17 = false := (hE 3 12 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h1 : D 12 17 18 = true := p00X_21 _ _ _ (hP 0 3 12 17 18 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_12 o3_12_17
  have o1_12_17 : D 1 12 17 = true := (hE 1 12 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h2 : D 17 18 19 = false := p11X_20 _ _ _ (hP 1 12 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_12_17 h1
  have o4_13_17 : D 4 13 17 = false := (hE 4 13 17 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p000_bad _ _ _ (hP 4 13 17 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o4_13_17 h0 h2

private theorem gap19 (D : Coloring) (hE : EmbedsAt 19 19 witness D) (_hT : Tr 20 D) (hP : Free5 20 D) : False := by
  have o0_3_12 : D 0 3 12 = false := (hE 0 3 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o3_12_18 : D 3 12 18 = false := (hE 3 12 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have h0 : D 12 18 19 = true := p00X_21 _ _ _ (hP 0 3 12 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o0_3_12 o3_12_18
  have o1_5_12 : D 1 5 12 = true := (hE 1 5 12 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  have o5_12_18 : D 5 12 18 = true := (hE 5 12 18 (by decide) (by decide) (by decide)).trans (by decide +kernel)
  exact p111_bad _ _ _ (hP 1 5 12 18 19 (by decide) (by decide) (by decide) (by decide) (by decide)) o1_5_12 o5_12_18 h0

/-- A 19-vertex transitive colouring with no monochromatic monotone 5-vertex path and no one-vertex extension with those properties. -/
theorem witness_saturated : Saturated5 19 witness := by
  refine ⟨witness_tr, witness_free, ?_⟩
  intro g hg
  by_cases e0 : g = 0
  · subst g
    exact gap0
  by_cases e1 : g = 1
  · subst g
    exact gap1
  by_cases e2 : g = 2
  · subst g
    exact gap2
  by_cases e3 : g = 3
  · subst g
    exact gap3
  by_cases e4 : g = 4
  · subst g
    exact gap4
  by_cases e5 : g = 5
  · subst g
    exact gap5
  by_cases e6 : g = 6
  · subst g
    exact gap6
  by_cases e7 : g = 7
  · subst g
    exact gap7
  by_cases e8 : g = 8
  · subst g
    exact gap8
  by_cases e9 : g = 9
  · subst g
    exact gap9
  by_cases e10 : g = 10
  · subst g
    exact gap10
  by_cases e11 : g = 11
  · subst g
    exact gap11
  by_cases e12 : g = 12
  · subst g
    exact gap12
  by_cases e13 : g = 13
  · subst g
    exact gap13
  by_cases e14 : g = 14
  · subst g
    exact gap14
  by_cases e15 : g = 15
  · subst g
    exact gap15
  by_cases e16 : g = 16
  · subst g
    exact gap16
  by_cases e17 : g = 17
  · subst g
    exact gap17
  by_cases e18 : g = 18
  · subst g
    exact gap18
  by_cases e19 : g = 19
  · subst g
    exact gap19
  omega

theorem strict_gap : ∃ n < 20, ∃ C : Coloring, Saturated5 n C :=
  ⟨19, by decide, witness, witness_saturated⟩

end TransitiveSaturation
