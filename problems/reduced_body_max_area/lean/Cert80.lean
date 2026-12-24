module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert78

@[expose] public section

/-! Generated certificate: largest gap `g` with `80 ≤ 32 cot (g / 2) ≤ 86`. -/

namespace ReducedBody.Cert80
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36284527,.negSucc 1808243,.negSucc 13728788,.ofNat 9565120,.negSucc 2813672,.ofNat 323144],[.negSucc 503847,.negSucc 1967496,.ofNat 5664671,.negSucc 6484374,.ofNat 3326040,.negSucc 652895,.ofNat 0],[.ofNat 597719,.negSucc 3296761,.ofNat 8306543,.negSucc 5933171,.ofNat 1555069,.ofNat 0,.ofNat 0],[.negSucc 3038958,.negSucc 4905510,.ofNat 4223007,.negSucc 1469006,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 894510⟩
def Lp : Lay := ⟨183,9,4,74⟩
def tp : List (List T) := [[⟨[[[.ofNat 4015267,.negSucc 1285171],[.negSucc 1633903,.ofNat 2390876,.negSucc 597718],[.negSucc 43962934,.ofNat 36467508,.negSucc 18233753,.ofNat 3038959],[.ofNat 29261549],[.negSucc 16295891],[.ofNat 4000116]],[[.negSucc 3178021,.ofNat 0,.negSucc 597718],[.ofNat 85853982,.negSucc 82017805,.ofNat 27734317,.ofNat 3038959],[.negSucc 10102498,.ofNat 20280079,.negSucc 30030784,.ofNat 4905511],[.negSucc 75249680,.ofNat 31002723],[.ofNat 91784763,.negSucc 45984048],[.negSucc 48887675,.ofNat 27861405],[.ofNat 12000348,.negSucc 8170054]],[[.negSucc 14399838,.ofNat 0,.ofNat 0,.ofNat 3038959],[.ofNat 7667473,.negSucc 5359880,.negSucc 597718,.ofNat 4905511],[.ofNat 83532836,.negSucc 93731392,.ofNat 43197320,.ofNat 4893870],[.ofNat 94055679,.negSucc 127937906,.ofNat 52605961],[.negSucc 107841464,.ofNat 89866851,.negSucc 31384270],[.ofNat 99784995,.negSucc 100138152,.ofNat 34947256],[.negSucc 48887675,.ofNat 55722810,.negSucc 18602192],[.ofNat 12000348,.negSucc 16340109,.ofNat 5962090]],[[.ofNat 6481777],[.negSucc 32563288,.negSucc 5917012],[.negSucc 16114550,.ofNat 43039489,.negSucc 15074212],[.negSucc 35709637,.ofNat 23606437,.negSucc 4791801,.ofNat 3552144],[.ofNat 100541967,.negSucc 141115081,.ofNat 87553217,.negSucc 19123553],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[.negSucc 1197797],[.ofNat 32276843,.negSucc 6537600],[.negSucc 27150056,.negSucc 11937544,.ofNat 1058059],[.ofNat 100541967,.negSucc 141115081,.ofNat 87553217,.negSucc 19123553],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[.negSucc 243689],[.negSucc 11850827,.ofNat 4128717],[.ofNat 308647,.ofNat 33430595,.negSucc 12113893],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[.ofNat 3168488,.negSucc 1949778],[.ofNat 6835134,.negSucc 18685961,.ofNat 6735849],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[],[.negSucc 4339761,.ofNat 7508250,.negSucc 2851951],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[],[],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 79]],[[.ofNat 80],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,8,8,16⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,32⟩,⟨2,1,1,8,8,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,32,32,1⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,1⟩,⟨4,2,1,8,8,4⟩,⟨4,3,1,1,1,1⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,8⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,2⟩,⟨6,5,1,1,1,2⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,8,8,8⟩,⟨7,4,1,1,1,2⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,4,4,32⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,8,8,8⟩,⟨9,4,1,8,8,16⟩,⟨9,5,1,1,1,8⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,8,8,32⟩,⟨10,5,1,1,1,16⟩,⟨10,6,1,1,1,8⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩]
theorem up0 : Upto Lp tp lp 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem up1 : Upto Lp tp lp 4 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 17 :=
  Upto.step up1 (n := 13) (by decide +kernel)
theorem up3 : Upto Lp tp lp 48 :=
  Upto.step up2 (n := 31) (by decide +kernel)
theorem up4 : Upto Lp tp lp 59 :=
  Upto.step up3 (n := 11) (by decide +kernel)
theorem up5 : Upto Lp tp lp 61 :=
  Upto.step up4 (n := 2) (by decide +kernel)
theorem up6 : Upto Lp tp lp 66 :=
  Upto.step up5 (n := 5) (by decide +kernel)
def Lm : Lay := ⟨174,9,4,67⟩
def tm : List (List T) := [[⟨[[[.ofNat 4015267,.negSucc 1285171],[.negSucc 3178021,.ofNat 0,.negSucc 597718],[.negSucc 14399838,.ofNat 0,.ofNat 0,.ofNat 3038959],[.ofNat 6481777],[.negSucc 1197797],[.negSucc 243689]],[[.negSucc 1633903,.ofNat 2390876,.negSucc 597718],[.ofNat 85853982,.negSucc 82017805,.ofNat 27734317,.ofNat 3038959],[.ofNat 7667473,.negSucc 5359880,.negSucc 597718,.ofNat 4905511],[.negSucc 32563288,.negSucc 5917012],[.ofNat 32276843,.negSucc 6537600],[.negSucc 11850827,.ofNat 4128717],[.ofNat 3168488,.negSucc 1949778]],[[.negSucc 43962934,.ofNat 36467508,.negSucc 18233753,.ofNat 3038959],[.negSucc 10102498,.ofNat 20280079,.negSucc 30030784,.ofNat 4905511],[.ofNat 83532836,.negSucc 93731392,.ofNat 43197320,.ofNat 4893870],[.negSucc 16114550,.ofNat 43039489,.negSucc 15074212],[.negSucc 27150056,.negSucc 11937544,.ofNat 1058059],[.ofNat 308647,.ofNat 33430595,.negSucc 12113893],[.ofNat 6835134,.negSucc 18685961,.ofNat 6735849],[.negSucc 4339761,.ofNat 7508250,.negSucc 2851951]],[[.ofNat 29261549],[.negSucc 75249680,.ofNat 31002723],[.ofNat 94055679,.negSucc 127937906,.ofNat 52605961],[.negSucc 35709637,.ofNat 23606437,.negSucc 4791801,.ofNat 3552144],[.ofNat 100541967,.negSucc 141115081,.ofNat 87553217,.negSucc 19123553],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[.negSucc 16295891],[.ofNat 91784763,.negSucc 45984048],[.negSucc 107841464,.ofNat 89866851,.negSucc 31384270],[.ofNat 100541967,.negSucc 141115081,.ofNat 87553217,.negSucc 19123553],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[.ofNat 4000116],[.negSucc 48887675,.ofNat 27861405],[.ofNat 99784995,.negSucc 100138152,.ofNat 34947256],[.negSucc 68538938,.ofNat 86725533,.negSucc 49986463,.ofNat 9630062],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[.ofNat 12000348,.negSucc 8170054],[.negSucc 48887675,.ofNat 55722810,.negSucc 18602192],[.ofNat 41261897,.negSucc 62324158,.ofNat 40909346,.negSucc 9312531],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[],[.ofNat 12000348,.negSucc 16340109,.ofNat 5962090],[.negSucc 16295891,.ofNat 27861405,.negSucc 18602192,.ofNat 4223007],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]],[[],[],[],[.ofNat 4000116,.negSucc 8170054,.ofNat 5962090,.negSucc 1469006]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 79]],[[.ofNat 80],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,4⟩,⟨4,2,1,8,8,8⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,8⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,1,1,8⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,4⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,1,1,4⟩,⟨10,5,1,1,1,4⟩,⟨10,6,1,1,1,8⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 23 :=
  Upto.step um0 (n := 12) (by decide +kernel)
theorem um2 : Upto Lm tm lm 63 :=
  Upto.step um1 (n := 40) (by decide +kernel)
theorem um3 : Upto Lm tm lm 66 :=
  Upto.step um2 (n := 3) (by decide +kernel)
def Lr : Lay := ⟨84,1,4,36⟩
def tr : List (List T) := [[⟨[[[.ofNat 5022963,.negSucc 1285171]],[[.ofNat 1513944,.ofNat 0,.negSucc 1195437]],[[.ofNat 13178038,.negSucc 66260413,.ofNat 27734317,.ofNat 9116877]],[[.ofNat 118560140,.negSucc 81953857,.ofNat 1195438,.ofNat 9811022]],[[.negSucc 140433248,.ofNat 93008169,.negSucc 1141847,.negSucc 13339883]],[[.ofNat 141046892,.negSucc 183936195,.ofNat 104016484,.negSucc 19622043]],[[.negSucc 81479459,.ofNat 139307025,.negSucc 93010964,.ofNat 21115035]],[[.ofNat 24000696,.negSucc 49020329,.ofNat 35772540,.negSucc 8814041]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,8⟩,⟨10,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
def Ls : Lay := ⟨114,1,4,54⟩
def ts : List (List T) := [[⟨[[[.ofNat 3007571,.negSucc 1285171]],[[.negSucc 11137795,.ofNat 4781752,.negSucc 1195437]],[[.ofNat 25743310,.negSucc 19699493,.negSucc 8733190,.ofNat 9116877]],[[.negSucc 32695835,.ofNat 102230750,.negSucc 57670693,.ofNat 9811022]],[[.negSucc 28987628,.negSucc 55809374,.ofNat 49534236,.negSucc 13339883]],[[.ofNat 108366672,.negSucc 136239475,.ofNat 86388400,.negSucc 19622043]],[[.negSucc 81479459,.ofNat 139307025,.negSucc 93010964,.ofNat 21115035]],[[.ofNat 24000696,.negSucc 49020329,.ofNat 35772540,.negSucc 8814041]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,2,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,4,1,32⟩,⟨5,0,1,8,1,128⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,2,1,32⟩,⟨8,0,1,1,1,64⟩,⟨9,0,1,1,1,32⟩,⟨10,0,1,1,1,16⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 11 :=
  Upto.step us0 (n := 5) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 3038959000]],[[.ofNat 4307792000]],[[.negSucc 32187808999]],[[.ofNat 49639135784]],[[.negSucc 36016025999]],[[.ofNat 6737550000]],[[.ofNat 10402749000]],[[.negSucc 8912223999]],[[.ofNat 2813673000]],[[.negSucc 323143999]]],9,0,0,0⟩
theorem cert : FarCert v 80 86 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 11) (by decide +kernel) up6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 11) (by decide +kernel) um3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 11) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 11) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨111,1,1,72⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert80
