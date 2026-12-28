module
public import problems.lamaison_sun_zhou_tight_cycles.lean.FSLargePieceSums
@[expose] public section
namespace LSZTightCycles.GeneralCycle

open Finset

theorem fsPiece_partition (D : FSLargeOrderData) (d K N : ℕ)
    (E : Finset (Fin (d*N))) (p : ℕ) :
    (fsLowerPiece D d K N E (p+1)).card+(fsUpperPiece D d K N E p).card=E.card := by
  have H := Finset.card_filter_add_card_filter_not (s:=E) (fun x=>fsLPiece D d K N x.val<p+1)
  have he : E.filter (fun x=>¬fsLPiece D d K N x.val<p+1)=fsUpperPiece D d K N E p := by
    ext x; simp only [mem_filter,fsUpperPiece]; constructor <;> rintro ⟨hx,h⟩ <;> exact ⟨hx,by omega⟩
  rw [he] at H
  exact H

theorem fsLowerPiece_eight (P : FSLargePlan) (K N : ℕ) (E : Finset (Fin (P.d*N))) :
    (fsLowerPiece (P.orderData K N) P.d K N E 8).card=
      E.card-(fsPieceCard (P.orderData K N) P.d K N E 8+
        fsPieceCard (P.orderData K N) P.d K N E 9+
        fsPieceCard (P.orderData K N) P.d K N E 10+
        fsPieceCard (P.orderData K N) P.d K N E 11) := by
  have H := fsPiece_partition (P.orderData K N) P.d K N E 7
  rw [show 7+1=8 by decide,fsUpperPiece_seven] at H
  omega

theorem fsUpperPiece_three (D : FSLargeOrderData) (d K N : ℕ) (E : Finset (Fin (d*N))) :
    (fsUpperPiece D d K N E 3).card=
      E.card-(fsPieceCard D d K N E 0+fsPieceCard D d K N E 1+
        fsPieceCard D d K N E 2+fsPieceCard D d K N E 3) := by
  have H := fsPiece_partition D d K N E 3
  rw [show 3+1=4 by decide,fsLowerPiece_four] at H
  omega
end LSZTightCycles.GeneralCycle
