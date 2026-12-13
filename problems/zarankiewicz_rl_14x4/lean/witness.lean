module

public import problems.zarankiewicz_rl_14x4.lean.skeleton
public import problems.zarankiewicz_rl_14x4.lean.checker

/-!
# The 37-edge display

The table in §3, using 0 for holes, 1 for dots and k+1 for the printed label k.
-/

@[expose] public section

namespace ZarankiewiczRL

def witness : Board 14 := fun p =>
  let table : List (List ℕ) :=
    [[1, 1, 2, 3],
     [1, 4, 1, 5],
     [1, 6, 6, 1],
     [7, 1, 1, 8],
     [9, 1, 3, 1],
     [4, 10, 1, 1],
     [8, 11, 9, 1],
     [14, 1, 15, 16],
     [17, 11, 1, 17],
     [0, 7, 1, 10],
     [2, 1, 14, 0],
     [5, 1, 16, 15],
     [18, 18, 1, 19],
     [19, 20, 1, 20]]
  (table.getD p.1.val []).getD p.2.val 0

theorem witness_dots : dotCount witness = 20 := by decide +kernel
theorem witness_edges : edgeCount witness = 37 := by decide +kernel
theorem witness_simple : Simple witness := by
  unfold Simple
  decide +kernel
theorem witness_free : C4Free witness := by
  unfold C4Free
  decide +kernel

open Certificate

/-- Zero-based row-major addresses, as in the trace in the supplement. -/
private def at14 (x : ℕ) : Cell 14 := (Fin.ofNat 14 (x / 4), Fin.ofNat 4 x)
private def h (x z : ℕ) : Step 14 := .hole (at14 x) (at14 z)
private def b (x z : ℕ) : Step 14 := .block (at14 x) (at14 z)
private def t (x y z : ℕ) : Step 14 := .via (at14 x) (at14 y) (at14 z)

/-- First the 78 seeded rectangles, then the 468 substitutions from
`data/proof37.json`. All three addresses of every substitution, including
the intermediate endpoint, are checked by the kernel. -/
private def trace : List (Step 14) :=
  [h 36 1, h 36 2, h 36 3, h 43 0, h 43 1,
   h 43 2, h 36 5, h 36 6, h 36 7, h 43 4,
   h 43 5, h 43 6, h 36 9, h 36 10, h 36 11,
   h 43 8, h 43 9, h 43 10, h 36 13, h 36 14,
   h 36 15, h 43 12, h 43 13, h 43 14, h 36 17,
   h 36 18, h 36 19, h 43 16, h 43 17, h 43 18,
   h 36 21, h 36 22, h 36 23, h 43 20, h 43 21,
   h 43 22, h 36 25, h 36 26, h 36 27, h 43 24,
   h 43 25, h 43 26, h 36 29, h 36 30, h 36 31,
   h 43 28, h 43 29, h 43 30, b 30 47, h 36 33,
   h 36 34, h 36 35, h 43 32, h 43 33, h 43 34,
   h 36 41, h 36 42, h 36 43, h 43 37, h 43 38,
   h 36 45, h 36 46, h 36 47, h 36 49, h 36 50,
   h 36 51, h 36 53, h 36 54, h 36 55, h 43 44,
   h 43 45, h 43 46, h 43 48, h 43 49, h 43 50,
   h 43 52, h 43 53, h 43 54, t 10 9 1, t 12 37 1,
   t 31 46 2, t 35 32 0, t 47 30 2, t 49 48 0, t 55 53 1,
   t 10 9 5, t 12 37 5, t 31 46 6, t 35 32 4, t 47 30 6,
   t 49 48 4, t 55 53 5, t 12 37 9, t 10 9 12, t 9 10 14,
   t 9 10 18, t 9 10 22, t 9 10 26, t 9 10 30, t 31 46 10,
   t 35 32 8, t 9 10 34, t 9 10 38, t 9 10 42, t 9 10 46,
   t 47 30 9, t 10 9 47, t 49 48 8, t 10 9 48, t 9 10 50,
   t 9 10 54, t 55 53 9, t 10 9 55, t 12 37 17, t 12 37 21,
   t 12 37 25, t 12 37 29, t 31 46 14, t 12 37 33, t 35 32 12,
   t 35 32 13, t 37 12 14, t 37 12 15, t 12 37 41, t 12 37 45,
   t 47 30 14, t 12 37 49, t 12 37 53, t 55 53 12, t 55 53 13,
   t 31 46 18, t 35 32 16, t 47 30 18, t 49 48 16, t 55 53 17,
   t 31 46 22, t 35 32 20, t 47 30 22, t 49 48 20, t 55 53 21,
   t 31 46 26, t 33 25 24, t 35 32 24, t 25 33 34, t 25 33 35,
   t 47 30 26, t 49 48 24, t 55 53 25, t 35 32 28, t 30 47 35,
   t 30 47 39, t 30 47 40, t 42 28 29, t 28 42 46, t 28 42 47,
   t 46 31 29, t 47 30 29, t 49 48 28, t 28 42 50, t 28 42 51,
   t 49 48 30, t 49 48 31, t 30 47 51, t 28 42 54, t 28 42 55,
   t 55 53 29, t 30 47 55, t 35 32 37, t 35 32 38, t 32 35 41,
   t 32 35 42, t 46 31 32, t 32 35 47, t 47 30 34, t 49 48 32,
   t 32 35 51, t 35 32 49, t 32 35 55, t 33 25 55, t 42 28 37,
   t 47 30 38, t 49 48 38, t 49 48 39, t 37 12 55, t 46 31 40,
   t 46 31 41, t 49 48 40, t 42 28 48, t 42 28 49, t 53 55 40,
   t 42 28 52, t 53 55 42, t 49 48 44, t 46 31 48, t 47 30 48,
   t 46 31 49, t 47 30 49, t 46 31 51, t 46 31 52, t 47 30 52,
   t 46 31 53, t 55 53 45, t 46 31 55, t 48 49 53, t 55 53 48,
   t 49 48 55, t 51 52 54, t 28 42 2, t 28 42 3, t 42 28 0,
   t 2 40 41, t 46 31 0, t 47 30 0, t 2 40 48, t 51 52 0,
   t 2 40 49, t 49 48 3, t 2 40 51, t 52 51 1, t 2 40 52,
   t 55 53 0, t 2 40 53, t 2 40 55, t 28 42 6, t 28 42 7,
   t 42 28 4, t 46 31 4, t 47 30 4, t 7 44 45, t 51 52 4,
   t 7 44 49, t 7 44 50, t 52 51 5, t 52 51 6, t 55 53 4,
   t 7 44 54, t 28 42 9, t 10 9 28, t 28 42 11, t 9 10 31,
   t 40 2 9, t 42 28 8, t 46 31 8, t 47 30 8, t 51 52 8,
   t 49 48 11, t 10 9 51, t 52 51 9, t 10 9 52, t 55 53 8,
   t 25 33 15, t 28 42 14, t 28 42 15, t 12 37 42, t 42 28 13,
   t 46 31 12, t 47 30 12, t 12 37 50, t 12 37 51, t 49 48 14,
   t 51 52 13, t 28 42 18, t 28 42 19, t 42 28 16, t 46 31 16,
   t 47 30 16, t 51 52 16, t 49 48 19, t 52 51 17, t 55 53 16,
   t 28 42 22, t 28 42 23, t 42 28 20, t 46 31 20, t 47 30 20,
   t 51 52 20, t 49 48 23, t 52 51 21, t 55 53 20, t 28 42 26,
   t 28 42 27, t 25 33 39, t 25 33 40, t 42 28 24, t 46 31 24,
   t 47 30 24, t 51 52 24, t 25 33 51, t 52 51 25, t 55 53 24,
   t 28 42 34, t 37 12 30, t 37 12 31, t 28 42 41, t 28 42 45,
   t 28 42 53, t 30 47 53, t 32 35 53, t 37 12 46, t 37 12 47,
   t 51 52 38, t 44 7 41, t 44 7 53, t 52 51 50, t 49 48 54,
   t 2 40 4, t 7 44 0, t 2 40 7, t 2 40 8, t 2 40 11,
   t 2 40 12, t 2 40 13, t 2 40 15, t 2 40 16, t 2 40 19,
   t 2 40 20, t 2 40 23, t 2 40 24, t 2 40 25, t 2 40 27,
   t 28 42 1, t 2 40 29, t 2 40 32, t 2 40 33, t 2 40 35,
   t 2 40 37, t 2 40 39, t 40 2 1, t 2 40 45, t 47 30 1,
   t 7 44 8, t 7 44 10, t 7 44 12, t 7 44 13, t 7 44 14,
   t 18 3 4, t 7 44 16, t 7 44 18, t 7 44 20, t 7 44 22,
   t 7 44 24, t 7 44 26, t 30 47 5, t 7 44 29, t 7 44 34,
   t 7 44 37, t 7 44 38, t 44 7 5, t 46 31 5, t 53 55 6,
   t 18 3 11, t 9 10 44, t 18 3 15, t 12 37 27, t 15 24 26,
   t 15 24 38, t 18 3 23, t 24 15 18, t 16 26 27, t 26 16 17,
   t 18 3 27, t 16 26 33, t 16 26 34, t 33 25 18, t 35 32 17,
   t 18 3 35, t 18 3 39, t 18 3 41, t 18 3 45, t 16 26 50,
   t 18 3 49, t 18 3 51, t 16 26 54, t 18 3 53, t 18 3 55,
   t 26 16 20, t 24 15 23, t 26 16 32, t 26 16 35, t 26 16 37,
   t 26 16 39, t 26 16 48, t 26 16 49, t 26 16 51, t 26 16 52,
   t 26 16 53, t 26 16 55, t 33 25 38, t 33 25 50, t 33 25 54,
   t 55 53 34, t 9 10 0, t 3 18 9, t 15 24 0, t 16 26 1,
   t 3 18 16, t 18 3 1, t 3 18 17, t 3 18 24, t 3 18 25,
   t 31 46 1, t 3 18 33, t 37 12 3, t 7 44 9, t 24 15 5,
   t 26 16 4, t 33 25 4, t 32 35 6, t 35 32 5, t 15 24 8,
   t 16 26 9, t 10 9 16, t 9 10 19, t 26 16 8, t 24 15 11,
   t 37 12 11, t 10 9 39, t 18 3 12, t 15 24 16, t 15 24 20,
   t 15 24 22, t 12 37 26, t 26 16 13, t 12 37 34, t 33 25 14,
   t 35 32 14, t 15 24 50, t 52 51 14, t 15 24 54, t 16 26 22,
   t 16 26 25, t 25 33 19, t 28 42 17, t 18 3 29, t 31 46 17,
   t 18 3 37, t 37 12 19, t 40 2 17, t 47 30 17, t 37 12 23,
   t 39 21 22, t 21 39 40, t 21 39 42, t 21 39 44, t 21 39 46,
   t 21 39 47, t 21 39 50, t 26 16 29, t 26 16 41, t 47 30 25,
   t 33 25 30, t 33 25 42, t 44 7 33, t 33 25 47, t 48 49 34,
   t 35 32 50, t 32 35 54, t 37 12 54, t 55 53 38, t 3 18 8,
   t 21 39 0, t 3 18 20, t 2 40 21, t 21 39 3, t 32 35 1,
   t 21 39 4, t 20 5 6, t 5 20 22, t 5 20 23, t 5 20 26,
   t 5 20 27, t 5 20 28, t 33 25 6, t 5 20 38, t 5 20 40,
   t 5 20 42, t 15 24 10, t 21 39 8, t 10 9 20, t 20 5 11,
   t 21 39 11, t 10 9 23, t 9 10 24, t 33 25 8, t 10 9 32,
   t 35 32 9, t 10 9 35, t 15 24 17, t 21 39 14, t 21 39 15,
   t 53 55 14, t 21 39 16, t 18 3 21, t 21 39 19, t 20 5 25,
   t 21 39 26, t 21 39 27, t 20 5 29, t 21 39 30, t 21 39 31,
   t 20 5 33, t 20 5 34, t 21 39 34, t 21 39 35, t 35 32 22,
   t 21 39 38, t 48 49 22, t 20 5 54, t 21 39 54, t 55 53 22,
   t 28 42 25, t 25 33 44, t 28 42 33, t 35 32 29, t 46 31 33,
   t 5 20 0, t 2 40 5, t 5 20 3, t 25 33 0, t 44 7 1,
   t 5 20 8, t 10 9 4, t 12 37 6, t 5 20 16, t 5 20 18,
   t 5 20 50, t 9 10 15, t 25 33 11, t 10 9 27, t 12 37 22,
   t 15 24 29, t 46 31 13, t 15 24 45, t 51 52 22, t 25 33 31,
   t 25 33 46, t 15 24 1, t 5 20 14, t 48 49 6, t 16 26 11,
   t 18 3 13, t 30 47 13, t 16 26 45, t 7 44 17, t 20 5 19,
   t 26 16 23]

/-- Bit (56 i + j) is set precisely for cells i,j in different rows
and different columns. The final coverage check below is separate
from the verification of the trace. -/
private def allRectangles : ℕ := 0x77777777777770bbbbbbbbbbbbb0ddddddddddddd0eeeeeeeeeeeee70777777777777b0bbbbbbbbbbbbd0dddddddddddde0eeeeeeeeeeee77077777777777bb0bbbbbbbbbbbdd0dddddddddddee0eeeeeeeeeee77707777777777bbb0bbbbbbbbbbddd0ddddddddddeee0eeeeeeeeee77770777777777bbbb0bbbbbbbbbdddd0dddddddddeeee0eeeeeeeee77777077777777bbbbb0bbbbbbbbddddd0ddddddddeeeee0eeeeeeee77777707777777bbbbbb0bbbbbbbdddddd0dddddddeeeeee0eeeeeee77777770777777bbbbbbb0bbbbbbddddddd0ddddddeeeeeee0eeeeee77777777077777bbbbbbbb0bbbbbdddddddd0dddddeeeeeeee0eeeee77777777707777bbbbbbbbb0bbbbddddddddd0ddddeeeeeeeee0eeee77777777770777bbbbbbbbbb0bbbdddddddddd0dddeeeeeeeeee0eee77777777777077bbbbbbbbbbb0bbddddddddddd0ddeeeeeeeeeee0ee77777777777707bbbbbbbbbbbb0bdddddddddddd0deeeeeeeeeeee0e77777777777770bbbbbbbbbbbbb0ddddddddddddd0eeeeeeeeeeeee0

private theorem trace_sound : Sound witness allRectangles := by
  have eq : run witness trace 0 = some allRectangles := by decide +kernel
  exact (Sound.zero witness).run eq

theorem witness_rw3 : RW3 witness := by
  apply trace_sound.rw3
  decide +kernel

theorem lower37 : Attains 14 37 := by
  exact ⟨witness, ⟨witness_simple, witness_free, limited_of_count witness_dots, witness_rw3⟩,
    witness_edges⟩

end ZarankiewiczRL
