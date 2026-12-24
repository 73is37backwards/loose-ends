module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert76

@[expose] public section

/-! Generated certificate: largest gap `g` with `78 ≤ 32 cot (g / 2) ≤ 80`. -/

namespace ReducedBody.Cert78
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36805297,.negSucc 1438354,.negSucc 15339931,.ofNat 10648817,.negSucc 2704962,.negSucc 1624,.ofNat 84230],[.negSucc 924858,.ofNat 4298383,.negSucc 16425732,.ofNat 25692276,.negSucc 19865884,.ofNat 7783561,.negSucc 1282183,.ofNat 0],[.negSucc 2507539,.ofNat 13544675,.negSucc 25750990,.ofNat 25675051,.negSucc 12121744,.ofNat 2358671,.ofNat 0,.ofNat 0],[.negSucc 11291148,.ofNat 24819515,.negSucc 32145053,.ofNat 16080984,.negSucc 2824777,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1125444⟩
def Lp : Lay := ⟨190,10,4,75⟩
def tp : List (List T) := [[⟨[[[.ofNat 4576894,.negSucc 1326028],[.ofNat 1785882,.negSucc 10030159,.ofNat 2507540],[.negSucc 64407566,.ofNat 135493788,.negSucc 67746893,.ofNat 11291149],[.negSucc 65613964],[.ofNat 74981027],[.negSucc 35987914],[.ofNat 6549863]],[[.ofNat 352488,.ofNat 0,.ofNat 2507540],[.ofNat 99596785,.negSucc 96146498,.negSucc 13863689,.ofNat 11291149],[.ofNat 118239481,.negSucc 146898073,.ofNat 151424630,.negSucc 24819514],[.ofNat 152745902,.negSucc 245039678],[.negSucc 232829809,.ofNat 231922806],[.ofNat 231492944,.negSucc 182125008],[.negSucc 107963744,.ofNat 80270003],[.ofNat 19649589,.negSucc 14473859]],[[.negSucc 29512138,.ofNat 0,.ofNat 0,.ofNat 11291149],[.negSucc 59397202,.ofNat 47932142,.ofNat 2507540,.negSucc 24819514],[.negSucc 142439171,.ofNat 169194934,.negSucc 91726912,.ofNat 66018501],[.negSucc 257562643,.ofNat 553855338,.negSucc 263291308],[.ofNat 309257819,.negSucc 672204366,.ofNat 302471553],[.negSucc 304805639,.ofNat 544115615,.negSucc 220938929],[.ofNat 244592670,.negSucc 378723877,.ofNat 143776223],[.negSucc 107963744,.ofNat 160540006,.negSucc 60364696],[.ofNat 19649589,.negSucc 28947719,.ofNat 10833005]],[[.ofNat 35409617],[.ofNat 58744282,.negSucc 88160774],[.ofNat 290550298,.negSucc 347818953,.ofNat 131028775],[.ofNat 382793295,.negSucc 819877507,.ofNat 552972442,.negSucc 133133386],[.negSucc 313049917,.ofNat 705081881,.negSucc 484230238,.ofNat 122701497],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.negSucc 29040850],[.negSucc 42893697,.ofNat 80431862],[.negSucc 356558316,.ofNat 425546957,.negSucc 167964656],[.negSucc 313049917,.ofNat 705081881,.negSucc 484230238,.ofNat 122701497],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.ofNat 11741175],[.ofNat 51193628,.negSucc 69990120],[.ofNat 239958754,.negSucc 291153124,.ofNat 120949968],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.negSucc 1664060],[.negSucc 28342520,.ofNat 31783023],[.negSucc 134041647,.ofNat 186946330,.negSucc 82991436],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[.ofNat 5086169,.negSucc 5039175],[.ofNat 52576261,.negSucc 80918781,.ofNat 36121207],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[],[.negSucc 9298130,.ofNat 14384300,.negSucc 6115662],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[],[],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 77]],[[.ofNat 78],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,4⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,2⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,8,8,4⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,2⟩,⟨4,2,1,8,8,4⟩,⟨4,3,1,1,1,1⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,1⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,2⟩,⟨6,3,1,1,1,1⟩,⟨6,4,1,1,1,2⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,16⟩,⟨8,4,1,1,1,8⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,4,4,32⟩,⟨9,4,1,1,1,32⟩,⟨9,5,1,1,1,16⟩,⟨9,6,1,1,1,16⟩,⟨9,7,1,1,1,32⟩,⟨9,8,1,1,1,32⟩,⟨9,9,1,2,2,32⟩]
theorem up0 : Upto Lp tp lp 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem up1 : Upto Lp tp lp 55 :=
  Upto.step up0 (n := 15) (by decide +kernel)
def Lm : Lay := ⟨181,10,4,70⟩
def tm : List (List T) := [[⟨[[[.ofNat 4576894,.negSucc 1326028],[.ofNat 352488,.ofNat 0,.ofNat 2507540],[.negSucc 29512138,.ofNat 0,.ofNat 0,.ofNat 11291149],[.ofNat 35409617],[.negSucc 29040850],[.ofNat 11741175],[.negSucc 1664060]],[[.ofNat 1785882,.negSucc 10030159,.ofNat 2507540],[.ofNat 99596785,.negSucc 96146498,.negSucc 13863689,.ofNat 11291149],[.negSucc 59397202,.ofNat 47932142,.ofNat 2507540,.negSucc 24819514],[.ofNat 58744282,.negSucc 88160774],[.negSucc 42893697,.ofNat 80431862],[.ofNat 51193628,.negSucc 69990120],[.negSucc 28342520,.ofNat 31783023],[.ofNat 5086169,.negSucc 5039175]],[[.negSucc 64407566,.ofNat 135493788,.negSucc 67746893,.ofNat 11291149],[.ofNat 118239481,.negSucc 146898073,.ofNat 151424630,.negSucc 24819514],[.negSucc 142439171,.ofNat 169194934,.negSucc 91726912,.ofNat 66018501],[.ofNat 290550298,.negSucc 347818953,.ofNat 131028775],[.negSucc 356558316,.ofNat 425546957,.negSucc 167964656],[.ofNat 239958754,.negSucc 291153124,.ofNat 120949968],[.negSucc 134041647,.ofNat 186946330,.negSucc 82991436],[.ofNat 52576261,.negSucc 80918781,.ofNat 36121207],[.negSucc 9298130,.ofNat 14384300,.negSucc 6115662]],[[.negSucc 65613964],[.ofNat 152745902,.negSucc 245039678],[.negSucc 257562643,.ofNat 553855338,.negSucc 263291308],[.ofNat 382793295,.negSucc 819877507,.ofNat 552972442,.negSucc 133133386],[.negSucc 313049917,.ofNat 705081881,.negSucc 484230238,.ofNat 122701497],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.ofNat 74981027],[.negSucc 232829809,.ofNat 231922806],[.ofNat 309257819,.negSucc 672204366,.ofNat 302471553],[.negSucc 313049917,.ofNat 705081881,.negSucc 484230238,.ofNat 122701497],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.negSucc 35987914],[.ofNat 231492944,.negSucc 182125008],[.negSucc 304805639,.ofNat 544115615,.negSucc 220938929],[.ofNat 270514295,.negSucc 623763556,.ofNat 446247776,.negSucc 116200644],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[.ofNat 6549863],[.negSucc 107963744,.ofNat 80270003],[.ofNat 244592670,.negSucc 378723877,.ofNat 143776223],[.negSucc 173577709,.ofNat 392462812,.negSucc 281303626,.ofNat 73062467],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[.ofNat 19649589,.negSucc 14473859],[.negSucc 107963744,.ofNat 160540006,.negSucc 60364696],[.ofNat 94630616,.negSucc 211072728,.ofNat 154609228,.negSucc 40619387],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[],[.ofNat 19649589,.negSucc 28947719,.ofNat 10833005],[.negSucc 35987914,.ofNat 80270003,.negSucc 60364696,.ofNat 16080984],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]],[[],[],[],[.ofNat 6549863,.negSucc 14473859,.ofNat 10833005,.negSucc 2824777]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 77]],[[.ofNat 78],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,16⟩,⟨2,1,1,2,2,16⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,8,8,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,8⟩,⟨4,2,1,8,8,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,4⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,16⟩,⟨9,9,1,2,2,32⟩]
theorem um0 : Upto Lm tm lm 17 :=
  Upto.step Upto.zero (n := 17) (by decide +kernel)
theorem um1 : Upto Lm tm lm 55 :=
  Upto.step um0 (n := 38) (by decide +kernel)
def Lr : Lay := ⟨119,1,4,56⟩
def tr : List (List T) := [[⟨[[[.ofNat 6426612,.negSucc 1326028]],[[.negSucc 16488555,.ofNat 0,.ofNat 5015080]],[[.ofNat 151300351,.negSucc 147673140,.negSucc 13863689,.ofNat 33873447]],[[.negSucc 278944415,.ofNat 321932532,.negSucc 5015079,.negSucc 49639029]],[[.ofNat 452670010,.negSucc 735119036,.ofNat 264364579,.negSucc 1728392]],[[.negSucc 478383349,.ofNat 927691224,.negSucc 521567537,.ofNat 99278060]],[[.ofNat 420754176,.negSucc 910625044,.ofNat 643050080,.negSucc 163550047]],[[.negSucc 215927489,.ofNat 481620018,.negSucc 362188181,.ofNat 96485904]],[[.ofNat 45849041,.negSucc 101317019,.ofNat 75831035,.negSucc 19773445]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,8⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,1,1,16⟩,⟨9,0,1,4,1,128⟩]
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def Ls : Lay := ⟨126,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 2727176,.negSucc 1326028]],[[.ofNat 20765296,.negSucc 20060319,.ofNat 5015080]],[[.negSucc 158253768,.ofNat 231671835,.negSucc 149357477,.ofNat 33873447]],[[.ofNat 327666796,.negSucc 479743755,.ofNat 292819100,.negSucc 49639029]],[[.negSucc 217934585,.ofNat 241762667,.negSucc 121376068,.negSucc 1728392]],[[.negSucc 157303337,.ofNat 444773648,.negSucc 328595729,.ofNat 99278060]],[[.ofNat 362858736,.negSucc 823961004,.ofNat 609152744,.negSucc 163550047]],[[.negSucc 215927489,.ofNat 481620018,.negSucc 362188181,.ofNat 96485904]],[[.ofNat 45849041,.negSucc 101317019,.ofNat 75831035,.negSucc 19773445]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,2,1,128⟩,⟨6,0,1,1,1,8⟩,⟨7,0,1,1,1,16⟩,⟨8,0,1,1,1,32⟩,⟨9,0,1,1,1,64⟩]
theorem us0 : Upto Ls ts ls 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 11291149000]],[[.negSucc 22311974999]],[[.negSucc 11778305999]],[[.ofNat 59880798784]],[[.negSucc 43229836999]],[[.negSucc 12132175999]],[[.ofNat 32847146000]],[[.negSucc 18432377999]],[[.ofNat 3987147000]],[[.ofNat 1625000]],[[.negSucc 84229999]]],10,0,0,0⟩
theorem cert : FarCert v 78 80 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 10) (by decide +kernel) up1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 10) (by decide +kernel) um1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 10) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 10) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,80⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert78
