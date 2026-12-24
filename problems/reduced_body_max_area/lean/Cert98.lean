module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert92

@[expose] public section

/-! Generated certificate: largest gap `g` with `98 ≤ 32 cot (g / 2) ≤ 102`. -/

namespace ReducedBody.Cert98
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36366549,.negSucc 4852803,.negSucc 8338628,.ofNat 5553099,.negSucc 1419690,.ofNat 135860],[.negSucc 374571,.ofNat 418150,.negSucc 1279969,.ofNat 995599,.negSucc 207589,.negSucc 9913,.ofNat 0],[.negSucc 2726346,.ofNat 12445239,.negSucc 12719395,.ofNat 5129839,.negSucc 640173,.ofNat 0,.ofNat 0],[.negSucc 5579209,.ofNat 5072377,.negSucc 3697581,.ofNat 700355,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 641979⟩
def Lp : Lay := ⟨170,9,4,66⟩
def tp : List (List T) := [[⟨[[[.ofNat 3721503,.negSucc 909385],[.ofNat 2908087,.negSucc 10905387,.ofNat 2726347],[.negSucc 33667889,.ofNat 66950520,.negSucc 33475259,.ofNat 5579210],[.negSucc 13234272],[.ofNat 7615320],[.negSucc 1194754]],[[.negSucc 7161000,.ofNat 0,.ofNat 2726347],[.ofNat 62524191,.negSucc 63713287,.ofNat 4371563,.ofNat 5579210],[.ofNat 14258228,.negSucc 24251545,.ofNat 33160609,.negSucc 5072376],[.ofNat 40512690,.negSucc 64468091],[.negSucc 40897573,.ofNat 45023021],[.ofNat 22845960,.negSucc 21560013],[.negSucc 3584264,.ofNat 3371499]],[[.negSucc 2752569,.ofNat 0,.ofNat 0,.ofNat 5579210],[.ofNat 5939888,.negSucc 14260605,.ofNat 2726347,.negSucc 5072376],[.ofNat 41081083,.negSucc 60675441,.ofNat 23378306,.ofNat 20435212],[.negSucc 64889476,.ofNat 140067753,.negSucc 61340639],[.ofNat 55743330,.negSucc 150496197,.ofNat 61628039],[.negSucc 43287083,.ofNat 93417541,.negSucc 33419004],[.ofNat 22845960,.negSucc 43120027,.ofNat 16222585],[.negSucc 3584264,.ofNat 6742998,.negSucc 2741238]],[[.negSucc 1098320],[.negSucc 20117173,.ofNat 5832220],[.ofNat 64201159,.negSucc 51856526,.ofNat 3730014],[.ofNat 127322841,.negSucc 262171669,.ofNat 169770794,.negSucc 27830375],[.negSucc 51284384,.ofNat 140939907,.negSucc 94759644,.ofNat 17318196],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[.negSucc 195023],[.ofNat 13721682,.negSucc 8415258],[.negSucc 94963165,.ofNat 75496602,.negSucc 16218204],[.negSucc 51284384,.ofNat 140939907,.negSucc 94759644,.ofNat 17318196],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[.ofNat 186127],[.ofNat 1496244,.negSucc 1040657],[.ofNat 50980916,.negSucc 37697782,.ofNat 5419517],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[.negSucc 1063224,.ofNat 810803],[.negSucc 20274067,.ofNat 21770312,.negSucc 5962906],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[],[.ofNat 3158733,.negSucc 4221957,.ofNat 1460891],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[],[],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 97]],[[.ofNat 98],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,8,8,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,4⟩,⟨2,1,1,8,8,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,2⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,1⟩,⟨4,2,1,8,8,16⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,1⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,16⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,1⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,1⟩,⟨6,3,1,8,8,8⟩,⟨6,4,1,1,1,2⟩,⟨6,5,1,1,1,1⟩,⟨6,6,1,1,1,2⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,8,8,8⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,1⟩,⟨7,6,1,1,1,2⟩,⟨7,7,1,1,1,2⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,1⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,2⟩,⟨8,6,1,1,1,2⟩,⟨8,7,1,1,1,2⟩,⟨8,8,1,1,1,4⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,2⟩,⟨9,6,1,1,1,2⟩,⟨9,7,1,1,1,4⟩,⟨9,8,1,1,1,4⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,2,2,2⟩,⟨10,5,1,1,1,2⟩,⟨10,6,1,1,1,2⟩,⟨10,7,1,1,1,4⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,1,1,1⟩,⟨11,5,1,1,1,4⟩,⟨11,6,1,1,1,4⟩,⟨11,7,1,1,1,8⟩,⟨11,8,1,1,1,8⟩,⟨11,9,1,1,1,8⟩,⟨11,10,1,1,1,8⟩,⟨11,11,1,1,1,8⟩,⟨12,0,1,1,1,1⟩,⟨12,1,1,1,1,1⟩,⟨12,2,1,1,1,1⟩,⟨12,3,1,1,1,1⟩,⟨12,4,1,1,1,1⟩,⟨12,5,1,1,1,8⟩,⟨12,6,1,1,1,8⟩,⟨12,7,1,1,1,8⟩,⟨12,8,1,1,1,8⟩,⟨12,9,1,1,1,8⟩,⟨12,10,1,1,1,8⟩,⟨12,11,1,1,1,8⟩,⟨12,12,1,1,1,8⟩]
theorem up0 : Upto Lp tp lp 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
theorem up1 : Upto Lp tp lp 24 :=
  Upto.step up0 (n := 12) (by decide +kernel)
theorem up2 : Upto Lp tp lp 64 :=
  Upto.step up1 (n := 40) (by decide +kernel)
theorem up3 : Upto Lp tp lp 91 :=
  Upto.step up2 (n := 27) (by decide +kernel)
def Lm : Lay := ⟨178,9,4,70⟩
def tm : List (List T) := [[⟨[[[.ofNat 3721503,.negSucc 909385],[.negSucc 7161000,.ofNat 0,.ofNat 2726347],[.negSucc 2752569,.ofNat 0,.ofNat 0,.ofNat 5579210],[.negSucc 1098320],[.negSucc 195023],[.ofNat 186127]],[[.ofNat 2908087,.negSucc 10905387,.ofNat 2726347],[.ofNat 62524191,.negSucc 63713287,.ofNat 4371563,.ofNat 5579210],[.ofNat 5939888,.negSucc 14260605,.ofNat 2726347,.negSucc 5072376],[.negSucc 20117173,.ofNat 5832220],[.ofNat 13721682,.negSucc 8415258],[.ofNat 1496244,.negSucc 1040657],[.negSucc 1063224,.ofNat 810803]],[[.negSucc 33667889,.ofNat 66950520,.negSucc 33475259,.ofNat 5579210],[.ofNat 14258228,.negSucc 24251545,.ofNat 33160609,.negSucc 5072376],[.ofNat 41081083,.negSucc 60675441,.ofNat 23378306,.ofNat 20435212],[.ofNat 64201159,.negSucc 51856526,.ofNat 3730014],[.negSucc 94963165,.ofNat 75496602,.negSucc 16218204],[.ofNat 50980916,.negSucc 37697782,.ofNat 5419517],[.negSucc 20274067,.ofNat 21770312,.negSucc 5962906],[.ofNat 3158733,.negSucc 4221957,.ofNat 1460891]],[[.negSucc 13234272],[.ofNat 40512690,.negSucc 64468091],[.negSucc 64889476,.ofNat 140067753,.negSucc 61340639],[.ofNat 127322841,.negSucc 262171669,.ofNat 169770794,.negSucc 27830375],[.negSucc 51284384,.ofNat 140939907,.negSucc 94759644,.ofNat 17318196],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[.ofNat 7615320],[.negSucc 40897573,.ofNat 45023021],[.ofNat 55743330,.negSucc 150496197,.ofNat 61628039],[.negSucc 51284384,.ofNat 140939907,.negSucc 94759644,.ofNat 17318196],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[.negSucc 1194754],[.ofNat 22845960,.negSucc 21560013],[.negSucc 43287083,.ofNat 93417541,.negSucc 33419004],[.ofNat 33811750,.negSucc 107588119,.ofNat 77850624,.negSucc 16671955],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[.negSucc 3584264,.ofNat 3371499],[.ofNat 22845960,.negSucc 43120027,.ofNat 16222585],[.negSucc 16818537,.ofNat 51766019,.negSucc 36160243,.ofNat 7173442],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[],[.negSucc 3584264,.ofNat 6742998,.negSucc 2741238],[.ofNat 7615320,.negSucc 21560013,.ofNat 16222585,.negSucc 3697581],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]],[[],[],[],[.negSucc 1194754,.ofNat 3371499,.negSucc 2741238,.ofNat 700355]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 97]],[[.ofNat 98],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,32,32,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,2⟩,⟨2,1,1,8,8,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,8,8,16⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,1⟩,⟨4,2,1,8,8,8⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,1⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,1⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,1⟩,⟨6,3,1,8,8,16⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,2⟩,⟨6,6,1,1,1,2⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,8,8,16⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,2⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,1⟩,⟨8,4,1,1,1,8⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,4⟩,⟨8,8,1,1,1,4⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,8⟩,⟨9,5,1,1,1,8⟩,⟨9,6,1,1,1,4⟩,⟨9,7,1,1,1,4⟩,⟨9,8,1,1,1,4⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,1,1,8⟩,⟨10,5,1,1,1,8⟩,⟨10,6,1,1,1,4⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,1,1,1⟩,⟨11,5,1,1,1,8⟩,⟨11,6,1,1,1,8⟩,⟨11,7,1,1,1,8⟩,⟨11,8,1,1,1,8⟩,⟨11,9,1,1,1,8⟩,⟨11,10,1,1,1,8⟩,⟨11,11,1,1,1,8⟩,⟨12,0,1,1,1,1⟩,⟨12,1,1,1,1,1⟩,⟨12,2,1,1,1,1⟩,⟨12,3,1,1,1,1⟩,⟨12,4,1,1,1,1⟩,⟨12,5,1,1,1,4⟩,⟨12,6,1,1,1,4⟩,⟨12,7,1,1,1,8⟩,⟨12,8,1,1,1,8⟩,⟨12,9,1,1,1,8⟩,⟨12,10,1,1,1,8⟩,⟨12,11,1,1,1,8⟩,⟨12,12,1,1,1,8⟩]
theorem um0 : Upto Lm tm lm 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem um1 : Upto Lm tm lm 20 :=
  Upto.step um0 (n := 13) (by decide +kernel)
theorem um2 : Upto Lm tm lm 32 :=
  Upto.step um1 (n := 12) (by decide +kernel)
theorem um3 : Upto Lm tm lm 72 :=
  Upto.step um2 (n := 40) (by decide +kernel)
theorem um4 : Upto Lm tm lm 91 :=
  Upto.step um3 (n := 19) (by decide +kernel)
def Lr : Lay := ⟨85,1,4,37⟩
def tr : List (List T) := [[⟨[[[.ofNat 4470647,.negSucc 909385]],[[.negSucc 15994601,.ofNat 0,.ofNat 5452694]],[[.ofNat 104476881,.negSucc 111675471,.ofNat 4371563,.ofNat 16737630]],[[.negSucc 68931693,.ofNat 95044732,.negSucc 5452693,.negSucc 10144753]],[[.ofNat 70973970,.negSucc 193404275,.ofNat 103771192,.negSucc 13040047]],[[.negSucc 60105621,.ofNat 180092084,.negSucc 117228585,.ofNat 20289508]],[[.ofNat 38076600,.negSucc 107800069,.ofNat 81112925,.negSucc 18487909]],[[.negSucc 7168529,.ofNat 20228994,.negSucc 16447433,.ofNat 4202130]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,2⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,4⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,8⟩,⟨10,0,1,1,1,8⟩,⟨11,0,1,1,1,8⟩,⟨12,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)
def Ls : Lay := ⟨85,1,4,37⟩
def ts : List (List T) := [[⟨[[[.ofNat 2972359,.negSucc 909385]],[[.ofNat 7488774,.negSucc 21810775,.ofNat 5452694]],[[.negSucc 67155430,.ofNat 121787480,.negSucc 62578956,.ofNat 16737630]],[[.ofNat 97674394,.negSucc 128447483,.ofNat 55415830,.negSucc 10144753]],[[.negSucc 15266085,.negSucc 63623595,.ofNat 59400208,.negSucc 13040047]],[[.negSucc 46619625,.ofNat 158162172,.negSucc 108824325,.ofNat 20289508]],[[.ofNat 38076600,.negSucc 107800069,.ofNat 81112925,.negSucc 18487909]],[[.negSucc 7168529,.ofNat 20228994,.negSucc 16447433,.ofNat 4202130]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,4⟩,⟨8,0,1,1,1,2⟩,⟨9,0,1,1,1,4⟩,⟨10,0,1,1,1,8⟩,⟨11,0,1,1,1,8⟩,⟨12,0,1,1,1,8⟩]
theorem us0 : Upto Ls ts ls 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 5579210000]],[[.negSucc 2346029999]],[[.negSucc 40643558999]],[[.ofNat 66110065784]],[[.negSucc 40216417999]],[[.ofNat 4497379000]],[[.ofNat 8546219000]],[[.negSucc 5543184999]],[[.ofNat 1419691000]],[[.negSucc 135859999]]],9,0,0,0⟩
theorem cert : FarCert v 98 102 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 13) (by decide +kernel) up3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 13) (by decide +kernel) um4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 13) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 13) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨112,1,1,74⟩) (t := tt) (m := 1) (n := 4) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert98
