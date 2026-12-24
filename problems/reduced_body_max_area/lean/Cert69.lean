module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert68

@[expose] public section

/-! Generated certificate: largest gap `g` with `69 ≤ 32 cot (g / 2) ≤ 70`. -/

namespace ReducedBody.Cert69
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36843467,.negSucc 5744729,.ofNat 6643736,.negSucc 27550144,.ofNat 28242762,.negSucc 12028768,.ofNat 1905084],[.negSucc 380136,.ofNat 7219030,.negSucc 55922076,.ofNat 124699230,.negSucc 121307783,.ofNat 54387312,.negSucc 9280178,.ofNat 0],[.negSucc 434011,.ofNat 24513439,.negSucc 87759333,.ofNat 116964742,.negSucc 64171282,.ofNat 12492846,.ofNat 0,.ofNat 0],[.negSucc 7651126,.ofNat 25005506,.negSucc 52045617,.ofNat 34674351,.negSucc 6883606,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1420533⟩
def Lp : Lay := ⟨203,10,4,75⟩
def tp : List (List T) := [[⟨[[[.ofNat 5749964,.negSucc 2460928],[.negSucc 11661723,.negSucc 1736047,.ofNat 434012],[.ofNat 33521363,.ofNat 91813524,.negSucc 45906761,.ofNat 7651127],[.negSucc 265014214],[.ofNat 318560906],[.negSucc 165261714],[.ofNat 30561716]],[[.ofNat 1040288,.ofNat 0,.ofNat 434012],[.ofNat 112400161,.negSucc 105100504,.negSucc 13912387,.ofNat 7651127],[.negSucc 103427434,.ofNat 81519350,.ofNat 150467048,.negSucc 25005505],[.ofNat 602752043,.negSucc 639276457],[.negSucc 960304359,.ofNat 661987347],[.ofNat 986244434,.negSucc 566290813],[.negSucc 495785144,.ofNat 286752931],[.ofNat 91685148,.negSucc 54916691]],[[.negSucc 32416028,.ofNat 0,.ofNat 0,.ofNat 7651127],[.negSucc 23580050,.ofNat 30548086,.ofNat 434012,.negSucc 25005505],[.ofNat 149507987,.negSucc 131973972,.negSucc 16409951,.ofNat 74998999],[.negSucc 1000497675,.ofNat 1428630287,.negSucc 494180051],[.ofNat 1270435571,.negSucc 1844843729,.ofNat 626813679],[.negSucc 1290827789,.ofNat 1610727625,.negSucc 499164523],[.ofNat 1047367866,.negSucc 1187498319,.ofNat 339388930],[.negSucc 495785144,.ofNat 573505862,.negSucc 168194335],[.ofNat 91685148,.negSucc 109833383,.ofNat 33143667]],[[.ofNat 34395257],[.ofNat 21333483,.negSucc 73363733],[.negSucc 55825351,.ofNat 59632547,.ofNat 13932126],[.ofNat 1344054673,.negSucc 2043076132,.ofNat 1028403347,.negSucc 185973841],[.negSucc 1304225561,.ofNat 1994049095,.negSucc 993344575,.ofNat 179039571],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.negSucc 28145897],[.ofNat 7517624,.ofNat 54264879],[.negSucc 132844340,.ofNat 144580634,.negSucc 84942140],[.negSucc 1304225561,.ofNat 1994049095,.negSucc 993344575,.ofNat 179039571],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.ofNat 12861611],[.ofNat 10717374,.negSucc 48460461],[.ofNat 132418386,.negSucc 129245338,.ofNat 66960724],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.negSucc 1765855],[.negSucc 21550764,.ofNat 30067799],[.negSucc 107955045,.ofNat 120086016,.negSucc 55488061],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[.ofNat 4593048,.negSucc 4945307],[.ofNat 77720717,.negSucc 99271481,.ofNat 39851770],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[],[.negSucc 18148235,.ofNat 22741284,.negSucc 8157974],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[],[],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 68]],[[.ofNat 69],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,8,8,4⟩,⟨1,1,1,1,1,2⟩,⟨2,0,1,8,8,16⟩,⟨2,1,1,8,8,32⟩,⟨2,2,1,1,1,1⟩,⟨3,0,2,8,16,16⟩,⟨3,1,4,4,16,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,4,4,16,32⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,8⟩,⟨5,2,1,4,4,8⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,8⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,4,4,32⟩,⟨8,4,1,1,1,16⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,32⟩,⟨8,8,1,4,4,32⟩]
theorem up0 : Upto Lp tp lp 4 :=
  Upto.step Upto.zero (n := 4) (by decide +kernel)
theorem up1 : Upto Lp tp lp 6 :=
  Upto.step up0 (n := 2) (by decide +kernel)
theorem up2 : Upto Lp tp lp 7 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 8 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 9 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 10 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 11 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 15 :=
  Upto.step up6 (n := 4) (by decide +kernel)
theorem up8 : Upto Lp tp lp 16 :=
  Upto.step up7 (n := 1) (by decide +kernel)
theorem up9 : Upto Lp tp lp 17 :=
  Upto.step up8 (n := 1) (by decide +kernel)
theorem up10 : Upto Lp tp lp 18 :=
  Upto.step up9 (n := 1) (by decide +kernel)
theorem up11 : Upto Lp tp lp 23 :=
  Upto.step up10 (n := 5) (by decide +kernel)
theorem up12 : Upto Lp tp lp 52 :=
  Upto.step up11 (n := 29) (by decide +kernel)
def Lm : Lay := ⟨201,10,4,81⟩
def tm : List (List T) := [[⟨[[[.ofNat 5749964,.negSucc 2460928],[.ofNat 1040288,.ofNat 0,.ofNat 434012],[.negSucc 32416028,.ofNat 0,.ofNat 0,.ofNat 7651127],[.ofNat 34395257],[.negSucc 28145897],[.ofNat 12861611],[.negSucc 1765855]],[[.negSucc 11661723,.negSucc 1736047,.ofNat 434012],[.ofNat 112400161,.negSucc 105100504,.negSucc 13912387,.ofNat 7651127],[.negSucc 23580050,.ofNat 30548086,.ofNat 434012,.negSucc 25005505],[.ofNat 21333483,.negSucc 73363733],[.ofNat 7517624,.ofNat 54264879],[.ofNat 10717374,.negSucc 48460461],[.negSucc 21550764,.ofNat 30067799],[.ofNat 4593048,.negSucc 4945307]],[[.ofNat 33521363,.ofNat 91813524,.negSucc 45906761,.ofNat 7651127],[.negSucc 103427434,.ofNat 81519350,.ofNat 150467048,.negSucc 25005505],[.ofNat 149507987,.negSucc 131973972,.negSucc 16409951,.ofNat 74998999],[.negSucc 55825351,.ofNat 59632547,.ofNat 13932126],[.negSucc 132844340,.ofNat 144580634,.negSucc 84942140],[.ofNat 132418386,.negSucc 129245338,.ofNat 66960724],[.negSucc 107955045,.ofNat 120086016,.negSucc 55488061],[.ofNat 77720717,.negSucc 99271481,.ofNat 39851770],[.negSucc 18148235,.ofNat 22741284,.negSucc 8157974]],[[.negSucc 265014214],[.ofNat 602752043,.negSucc 639276457],[.negSucc 1000497675,.ofNat 1428630287,.negSucc 494180051],[.ofNat 1344054673,.negSucc 2043076132,.ofNat 1028403347,.negSucc 185973841],[.negSucc 1304225561,.ofNat 1994049095,.negSucc 993344575,.ofNat 179039571],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.ofNat 318560906],[.negSucc 960304359,.ofNat 661987347],[.ofNat 1270435571,.negSucc 1844843729,.ofNat 626813679],[.negSucc 1304225561,.ofNat 1994049095,.negSucc 993344575,.ofNat 179039571],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.negSucc 165261714],[.ofNat 986244434,.negSucc 566290813],[.negSucc 1290827789,.ofNat 1610727625,.negSucc 499164523],[.ofNat 1142098245,.negSucc 1826774777,.ofNat 966202609,.negSucc 184438801],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[.ofNat 30561716],[.negSucc 495785144,.ofNat 286752931],[.ofNat 1047367866,.negSucc 1187498319,.ofNat 339388930],[.negSucc 760799359,.ofNat 1235493209,.negSucc 667358859,.ofNat 129028559],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[.ofNat 91685148,.negSucc 54916691],[.negSucc 495785144,.ofNat 573505862,.negSucc 168194335],[.ofNat 410246054,.negSucc 676124197,.ofNat 372532597,.negSucc 72696438],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[],[.ofNat 91685148,.negSucc 109833383,.ofNat 33143667],[.negSucc 165261714,.ofNat 286752931,.negSucc 168194335,.ofNat 34674351],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]],[[],[],[],[.ofNat 30561716,.negSucc 54916691,.ofNat 33143667,.negSucc 6883606]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 68]],[[.ofNat 69],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,32,32,1⟩,⟨1,1,1,1,1,2⟩,⟨2,0,1,32,32,1⟩,⟨2,1,1,2,2,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,4⟩,⟨3,1,1,8,8,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,8⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,2⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,4,4,32⟩]
theorem um0 : Upto Lm tm lm 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem um1 : Upto Lm tm lm 11 :=
  Upto.step um0 (n := 5) (by decide +kernel)
theorem um2 : Upto Lm tm lm 16 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 45 :=
  Upto.step um2 (n := 29) (by decide +kernel)
def Lr : Lay := ⟨122,1,4,55⟩
def tr : List (List T) := [[⟨[[[.ofNat 6510238,.negSucc 2460928]],[[.negSucc 26795543,.ofNat 0,.ofNat 868024]],[[.ofNat 357810239,.negSucc 198232402,.negSucc 13912387,.ofNat 22953381]],[[.negSucc 1086852403,.ofNat 766642940,.negSucc 868023,.negSucc 50011011]],[[.ofNat 1876995667,.negSucc 1917829373,.ofNat 415502056,.ofNat 29092237]],[[.negSucc 2051627149,.ofNat 2647949388,.negSucc 987492079,.ofNat 100022024]],[[.ofNat 1806736542,.negSucc 2831454069,.ofNat 1464938981,.negSucc 267111696]],[[.negSucc 991570289,.ofNat 1720517586,.negSucc 1009166015,.ofNat 208046106]],[[.ofNat 213932012,.negSucc 384416843,.ofNat 232005669,.negSucc 48185248]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,2,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,4,1,256⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨121,1,4,60⟩
def ts : List (List T) := [[⟨[[[.ofNat 4989690,.negSucc 2460928]],[[.ofNat 5552672,.negSucc 3472095,.ofNat 868024]],[[.negSucc 153799104,.ofNat 181502157,.negSucc 105725911,.ofNat 22953381]],[[.ofNat 414085260,.negSucc 535563875,.ofNat 299198048,.negSucc 50011011]],[[.negSucc 168500820,.ofNat 266983394,.negSucc 209045359,.ofNat 29092237]],[[.negSucc 904615425,.ofNat 1302394700,.negSucc 571399867,.ofNat 100022024]],[[.ofNat 1587069774,.negSucc 2566304733,.ofNat 1382335697,.negSucc 267111696]],[[.negSucc 991570289,.ofNat 1720517586,.negSucc 1009166015,.ofNat 208046106]],[[.ofNat 213932012,.negSucc 384416843,.ofNat 232005669,.negSucc 48185248]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,16⟩,⟨5,0,1,8,1,64⟩,⟨6,0,1,1,1,64⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,4,1,64⟩]
theorem us0 : Upto Ls ts ls 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 7651127000]],[[.negSucc 24571493999]],[[.negSucc 2801049999]],[[.ofNat 100375127784]],[[.negSucc 91002524999]],[[.negSucc 54783216999]],[[.ofNat 102171202000]],[[.negSucc 26837166999]],[[.negSucc 18962582999]],[[.ofNat 12028769000]],[[.negSucc 1905083999]]],10,0,0,0⟩
theorem cert : FarCert v 69 70 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up12 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,78⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert69
