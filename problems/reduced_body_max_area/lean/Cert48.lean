module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert44

@[expose] public section

/-! Generated certificate: largest gap `g` with `48 ≤ 32 cot (g / 2) ≤ 50`. -/

namespace ReducedBody.Cert48
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 41331950,.negSucc 2159867,.negSucc 28506756,.ofNat 27054521,.negSucc 10479334,.ofNat 2754434],[.negSucc 2345343,.negSucc 6780530,.ofNat 33932866,.negSucc 28029911,.negSucc 1456221,.negSucc 1615534,.ofNat 0],[.ofNat 8993552,.negSucc 35893387,.ofNat 36921536,.ofNat 9423702,.negSucc 2144508,.ofNat 0,.ofNat 0],[.ofNat 7375314,.negSucc 32524667,.ofNat 11043714,.negSucc 1837384,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 2629204⟩
def Lp : Lay := ⟨172,9,4,61⟩
def tp : List (List T) := [[⟨[[[.ofNat 10690582,.negSucc 2913063],[.negSucc 22359992,.ofNat 35974208,.negSucc 8993551],[.negSucc 46705812,.negSucc 88503767,.ofNat 44251884,.negSucc 7375313],[.ofNat 124530637],[.negSucc 10643124],[.ofNat 4062845]],[[.ofNat 53153,.ofNat 0,.negSucc 8993551],[.ofNat 112235269,.negSucc 96266711,.ofNat 91573762,.negSucc 7375313],[.negSucc 130798269,.ofNat 202055601,.negSucc 204141559,.ofNat 32524668],[.negSucc 327768099,.ofNat 140673100],[.ofNat 377654756,.negSucc 202285659],[.negSucc 31929374,.ofNat 12827516],[.ofNat 12188535,.negSucc 2838671]],[[.negSucc 23091964,.ofNat 0,.ofNat 0,.negSucc 7375313],[.ofNat 84689478,.negSucc 40554270,.negSucc 8993551,.ofNat 32524668],[.ofNat 168329782,.negSucc 209079683,.ofNat 140148146,.negSucc 33169655],[.ofNat 418497401,.negSucc 650714905,.ofNat 281352278],[.negSucc 349054349,.ofNat 294173716,.negSucc 105434209],[.ofNat 385780446,.negSucc 407409991,.ofNat 141230832],[.negSucc 31929374,.ofNat 25655032,.negSucc 23707439],[.ofNat 12188535,.negSucc 5677343,.ofNat 3367646]],[[.ofNat 3421477],[.negSucc 130332747,.ofNat 34794356],[.negSucc 183719108,.ofNat 335586098,.negSucc 119968047],[.negSucc 266564215,.ofNat 347306684,.negSucc 211625877,.ofNat 55257084],[.ofNat 399394661,.negSucc 631624614,.ofNat 422583110,.negSucc 103086158],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[.ofNat 8531859],[.ofNat 133776540,.negSucc 63177551],[.ofNat 1466578,.negSucc 165257931,.ofNat 71342242],[.ofNat 399394661,.negSucc 631624614,.ofNat 422583110,.negSucc 103086158],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[.negSucc 2842994],[.negSucc 75449070,.ofNat 50522324],[.negSucc 26584113,.ofNat 166091372,.negSucc 75965795],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[.ofNat 14304431,.negSucc 11416707],[.negSucc 6274342,.negSucc 69174727,.ofNat 42554844],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[],[.ofNat 6511191,.ofNat 7793240,.negSucc 7656663],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[],[],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 47]],[[.ofNat 48],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,8,8,4⟩,⟨1,0,1,8,8,4⟩,⟨1,1,1,4,4,2⟩,⟨2,0,1,8,8,4⟩,⟨2,1,1,4,4,8⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,8⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,4,4,8⟩,⟨4,1,1,4,4,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,32⟩,⟨5,2,1,8,8,32⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,8,8,16⟩,⟨6,2,1,8,8,16⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,16⟩,⟨6,6,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 16 :=
  Upto.step Upto.zero (n := 16) (by decide +kernel)
theorem up1 : Upto Lp tp lp 17 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 20 :=
  Upto.step up1 (n := 3) (by decide +kernel)
theorem up3 : Upto Lp tp lp 25 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 28 :=
  Upto.step up3 (n := 3) (by decide +kernel)
def Lm : Lay := ⟨145,9,4,52⟩
def tm : List (List T) := [[⟨[[[.ofNat 10690582,.negSucc 2913063],[.ofNat 53153,.ofNat 0,.negSucc 8993551],[.negSucc 23091964,.ofNat 0,.ofNat 0,.negSucc 7375313],[.ofNat 3421477],[.ofNat 8531859],[.negSucc 2842994]],[[.negSucc 22359992,.ofNat 35974208,.negSucc 8993551],[.ofNat 112235269,.negSucc 96266711,.ofNat 91573762,.negSucc 7375313],[.ofNat 84689478,.negSucc 40554270,.negSucc 8993551,.ofNat 32524668],[.negSucc 130332747,.ofNat 34794356],[.ofNat 133776540,.negSucc 63177551],[.negSucc 75449070,.ofNat 50522324],[.ofNat 14304431,.negSucc 11416707]],[[.negSucc 46705812,.negSucc 88503767,.ofNat 44251884,.negSucc 7375313],[.negSucc 130798269,.ofNat 202055601,.negSucc 204141559,.ofNat 32524668],[.ofNat 168329782,.negSucc 209079683,.ofNat 140148146,.negSucc 33169655],[.negSucc 183719108,.ofNat 335586098,.negSucc 119968047],[.ofNat 1466578,.negSucc 165257931,.ofNat 71342242],[.negSucc 26584113,.ofNat 166091372,.negSucc 75965795],[.negSucc 6274342,.negSucc 69174727,.ofNat 42554844],[.ofNat 6511191,.ofNat 7793240,.negSucc 7656663]],[[.ofNat 124530637],[.negSucc 327768099,.ofNat 140673100],[.ofNat 418497401,.negSucc 650714905,.ofNat 281352278],[.negSucc 266564215,.ofNat 347306684,.negSucc 211625877,.ofNat 55257084],[.ofNat 399394661,.negSucc 631624614,.ofNat 422583110,.negSucc 103086158],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[.negSucc 10643124],[.ofNat 377654756,.negSucc 202285659],[.negSucc 349054349,.ofNat 294173716,.negSucc 105434209],[.ofNat 399394661,.negSucc 631624614,.ofNat 422583110,.negSucc 103086158],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[.ofNat 4062845],[.negSucc 31929374,.ofNat 12827516],[.ofNat 385780446,.negSucc 407409991,.ofNat 141230832],[.negSucc 137637699,.ofNat 166328132,.negSucc 129141649,.ofNat 40506456],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[.ofNat 12188535,.negSucc 2838671],[.negSucc 31929374,.ofNat 25655032,.negSucc 23707439],[.ofNat 136719172,.negSucc 207963003,.ofNat 144598478,.negSucc 38036822],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[],[.ofNat 12188535,.negSucc 5677343,.ofNat 3367646],[.negSucc 10643124,.ofNat 12827516,.negSucc 23707439,.ofNat 11043714],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]],[[],[],[],[.ofNat 4062845,.negSucc 2838671,.ofNat 3367646,.negSucc 1837384]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 47]],[[.ofNat 48],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,8,8,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,4,4,1⟩,⟨2,0,1,2,2,2⟩,⟨2,1,1,1,1,4⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,1,1,4⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 28 :=
  Upto.step Upto.zero (n := 28) (by decide +kernel)
def Lr : Lay := ⟨79,1,4,33⟩
def tr : List (List T) := [[⟨[[[.ofNat 15381270,.negSucc 2913063]],[[.ofNat 27228430,.ofNat 0,.negSucc 17987103]],[[.negSucc 234634840,.ofNat 53132968,.ofNat 91573762,.negSucc 22125941]],[[.ofNat 525350978,.negSucc 448429245,.ofNat 17987104,.ofNat 65049336]],[[.negSucc 370340599,.ofNat 422019300,.negSucc 197765429,.ofNat 11082228]],[[.ofNat 522499618,.negSucc 809142639,.ofNat 544717452,.negSucc 130098671]],[[.negSucc 53215624,.ofNat 64137580,.negSucc 118537199,.ofNat 55218570]],[[.ofNat 24377070,.negSucc 17032031,.ofNat 20205876,.negSucc 11024309]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,2⟩]
theorem ur0 : Upto Lr tr lr 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def Ls : Lay := ⟨93,1,4,40⟩
def ts : List (List T) := [[⟨[[[.ofNat 5999894,.negSucc 2913063]],[[.negSucc 71842109,.ofNat 71948416,.negSucc 17987103]],[[.ofNat 276747495,.negSucc 411021671,.ofNat 180077530,.negSucc 22125941]],[[.negSucc 272436973,.ofNat 627535074,.negSucc 372308911,.ofNat 65049336]],[[.negSucc 319030535,.ofNat 232359780,.negSucc 65240861,.ofNat 11082228]],[[.ofNat 511144930,.negSucc 782201471,.ofNat 522668832,.negSucc 130098671]],[[.negSucc 53215624,.ofNat 64137580,.negSucc 118537199,.ofNat 55218570]],[[.ofNat 24377070,.negSucc 17032031,.ofNat 20205876,.negSucc 11024309]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,2,1,2⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,16⟩,⟨6,0,1,2,1,16⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 7375313999]],[[.ofNat 23531116000]],[[.negSucc 1101005999]],[[.ofNat 26205554784]],[[.negSucc 84688517999]],[[.ofNat 32334289000]],[[.ofNat 29962979000]],[[.negSucc 25438985999]],[[.ofNat 10479335000]],[[.negSucc 2754433999]]],9,0,0,0⟩
theorem cert : FarCert v 48 50 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 7) (by decide +kernel) up4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 7) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 7) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 7) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨107,1,1,68⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert48
