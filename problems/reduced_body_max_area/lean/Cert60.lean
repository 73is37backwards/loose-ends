module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert59

@[expose] public section

/-! Generated certificate: largest gap `g` with `60 ≤ 32 cot (g / 2) ≤ 62`. -/

namespace ReducedBody.Cert60
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 37961949,.negSucc 13920999,.ofNat 38852572,.negSucc 83192944,.ofNat 75291559,.negSucc 31474012,.ofNat 5096162],[.negSucc 1079279,.ofNat 18957174,.negSucc 121166466,.ofNat 262244413,.negSucc 252467401,.ofNat 112121188,.negSucc 19005315,.ofNat 0],[.negSucc 4852682,.ofNat 60703520,.negSucc 178644701,.ofNat 207967169,.negSucc 99703547,.ofNat 16364254,.ofNat 0,.ofNat 0],[.negSucc 3138291,.ofNat 9593476,.negSucc 27233790,.ofNat 12699145,.ofNat 799493,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1655468⟩
def Lp : Lay := ⟨206,10,4,79⟩
def tp : List (List T) := [[⟨[[[.ofNat 6639173,.negSucc 2231655],[.negSucc 18320124,.negSucc 19410731,.ofNat 4852683],[.ofNat 198754515,.ofNat 37659504,.negSucc 18829751,.ofNat 3138292],[.negSucc 533675535],[.ofNat 562959921],[.negSucc 255997893],[.ofNat 39666239]],[[.ofNat 183491,.ofNat 0,.ofNat 4852683],[.ofNat 82784882,.negSucc 85136694,.negSucc 36563963,.ofNat 3138292],[.negSucc 550709566,.ofNat 542444341,.ofNat 62413539,.negSucc 9593475],[.ofNat 1234542474,.negSucc 1002091495],[.negSucc 1857024501,.ofNat 997939964],[.ofNat 1728546002,.negSucc 799438457],[.negSucc 767993681,.ofNat 349625719],[.ofNat 118998717,.negSucc 49335344]],[[.negSucc 24748666,.ofNat 0,.ofNat 0,.ofNat 3138292],[.ofNat 124576225,.negSucc 57012754,.ofNat 4852683,.negSucc 9593475],[.ofNat 894650929,.negSucc 1006359497,.ofNat 225833552,.ofNat 36648667],[.negSucc 1970217072,.ofNat 2351893534,.negSucc 557503925],[.ofNat 2400128555,.negSucc 2803621449,.ofNat 663421255],[.negSucc 2369020289,.ofNat 2345505647,.negSucc 483027095],[.ofNat 1807878480,.negSucc 1648212260,.ofNat 317600092],[.negSucc 767993681,.ofNat 699251438,.negSucc 137800982],[.ofNat 118998717,.negSucc 98670689,.ofNat 13965775]],[[.ofNat 10000242],[.negSucc 215870985,.ofNat 72591260],[.negSucc 981598312,.ofNat 1235270830,.negSucc 366187343],[.ofNat 2476035152,.negSucc 3127108912,.ofNat 1126881021,.negSucc 90316755],[.negSucc 2406751146,.ofNat 3022482432,.negSucc 1040531021,.ofNat 66877863],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.ofNat 3557535],[.ofNat 254549570,.negSucc 115453035],[.ofNat 743873565,.negSucc 1047262121,.ofNat 322582969],[.negSucc 2406751146,.ofNat 3022482432,.negSucc 1040531021,.ofNat 66877863],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.negSucc 6357227],[.negSucc 181847269,.ofNat 97887234],[.negSucc 521187867,.ofNat 812211455,.negSucc 273076499],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.ofNat 3254593],[.ofNat 79305262,.negSucc 49188472],[.ofNat 251809154,.negSucc 443268908,.ofNat 163791262],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[.negSucc 22479562,.ofNat 16121671],[.negSucc 68742243,.ofNat 148047506,.negSucc 61606112],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[],[.ofNat 20328027,.negSucc 42807589,.ofNat 18762733],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[],[],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 59]],[[.ofNat 60],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,8,8,1⟩,⟨1,0,1,8,8,8⟩,⟨1,1,1,8,8,16⟩,⟨2,0,1,8,8,16⟩,⟨2,1,1,8,8,16⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,16⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,16⟩,⟨5,5,1,1,1,16⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,8⟩,⟨6,3,1,1,1,16⟩,⟨6,4,1,1,1,32⟩,⟨6,5,1,2,2,16⟩,⟨6,6,1,2,2,32⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,2,8,16,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,1,1,32⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,32⟩,⟨7,7,1,4,4,32⟩]
theorem up0 : Upto Lp tp lp 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem up1 : Upto Lp tp lp 6 :=
  Upto.step up0 (n := 3) (by decide +kernel)
theorem up2 : Upto Lp tp lp 7 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 11 :=
  Upto.step up2 (n := 4) (by decide +kernel)
theorem up4 : Upto Lp tp lp 16 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 30 :=
  Upto.step up4 (n := 14) (by decide +kernel)
theorem up6 : Upto Lp tp lp 31 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 33 :=
  Upto.step up6 (n := 2) (by decide +kernel)
theorem up8 : Upto Lp tp lp 37 :=
  Upto.step up7 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨183,10,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 6639173,.negSucc 2231655],[.ofNat 183491,.ofNat 0,.ofNat 4852683],[.negSucc 24748666,.ofNat 0,.ofNat 0,.ofNat 3138292],[.ofNat 10000242],[.ofNat 3557535],[.negSucc 6357227],[.ofNat 3254593]],[[.negSucc 18320124,.negSucc 19410731,.ofNat 4852683],[.ofNat 82784882,.negSucc 85136694,.negSucc 36563963,.ofNat 3138292],[.ofNat 124576225,.negSucc 57012754,.ofNat 4852683,.negSucc 9593475],[.negSucc 215870985,.ofNat 72591260],[.ofNat 254549570,.negSucc 115453035],[.negSucc 181847269,.ofNat 97887234],[.ofNat 79305262,.negSucc 49188472],[.negSucc 22479562,.ofNat 16121671]],[[.ofNat 198754515,.ofNat 37659504,.negSucc 18829751,.ofNat 3138292],[.negSucc 550709566,.ofNat 542444341,.ofNat 62413539,.negSucc 9593475],[.ofNat 894650929,.negSucc 1006359497,.ofNat 225833552,.ofNat 36648667],[.negSucc 981598312,.ofNat 1235270830,.negSucc 366187343],[.ofNat 743873565,.negSucc 1047262121,.ofNat 322582969],[.negSucc 521187867,.ofNat 812211455,.negSucc 273076499],[.ofNat 251809154,.negSucc 443268908,.ofNat 163791262],[.negSucc 68742243,.ofNat 148047506,.negSucc 61606112],[.ofNat 20328027,.negSucc 42807589,.ofNat 18762733]],[[.negSucc 533675535],[.ofNat 1234542474,.negSucc 1002091495],[.negSucc 1970217072,.ofNat 2351893534,.negSucc 557503925],[.ofNat 2476035152,.negSucc 3127108912,.ofNat 1126881021,.negSucc 90316755],[.negSucc 2406751146,.ofNat 3022482432,.negSucc 1040531021,.ofNat 66877863],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.ofNat 562959921],[.negSucc 1857024501,.ofNat 997939964],[.ofNat 2400128555,.negSucc 2803621449,.ofNat 663421255],[.negSucc 2406751146,.ofNat 3022482432,.negSucc 1040531021,.ofNat 66877863],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.negSucc 255997893],[.ofNat 1728546002,.negSucc 799438457],[.negSucc 2369020289,.ofNat 2345505647,.negSucc 483027095],[.ofNat 2031739331,.negSucc 2650303756,.ofNat 981021347,.negSucc 82441185],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[.ofNat 39666239],[.negSucc 767993681,.ofNat 349625719],[.ofNat 1807878480,.negSucc 1648212260,.ofNat 317600092],[.negSucc 1301669217,.ofNat 1697191402,.negSucc 620828078,.ofNat 47690911],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[.ofNat 118998717,.negSucc 49335344],[.negSucc 767993681,.ofNat 699251438,.negSucc 137800982],[.ofNat 681958638,.negSucc 898109147,.ofNat 331565867,.negSucc 24835311],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[],[.ofNat 118998717,.negSucc 98670689,.ofNat 13965775],[.negSucc 255997893,.ofNat 349625719,.negSucc 137800982,.ofNat 12699145],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]],[[],[],[],[.ofNat 39666239,.negSucc 49335344,.ofNat 13965775,.ofNat 799493]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 59]],[[.ofNat 60],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,8,8,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,4,4,4⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,4⟩,⟨3,1,1,1,1,8⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,2,2,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,4⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,16⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,16⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,2,2,8⟩,⟨6,6,1,2,2,32⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,4,4,32⟩]
theorem um0 : Upto Lm tm lm 36 :=
  Upto.step Upto.zero (n := 36) (by decide +kernel)
def Lr : Lay := ⟨127,1,4,62⟩
def tr : List (List T) := [[⟨[[[.ofNat 8797733,.negSucc 2231655]],[[.negSucc 75461713,.ofNat 0,.ofNat 9705366]],[[.ofNat 747489150,.negSucc 323487462,.negSucc 36563963,.ofNat 9414876]],[[.negSucc 2210163857,.ofNat 1353953570,.negSucc 9705365,.negSucc 19186951]],[[.ofNat 3486382158,.negSucc 3006274487,.ofNat 500023730,.ofNat 17818915]],[[.negSucc 3670689507,.ofNat 3991759856,.negSucc 1105302485,.ofNat 38373904]],[[.ofNat 3092463278,.negSucc 3997192289,.ofNat 1490240035,.negSucc 135369461]],[[.negSucc 1535987363,.ofNat 2097754314,.negSucc 826805897,.ofNat 76194870]],[[.ofNat 277663673,.negSucc 345347414,.ofNat 97760425,.ofNat 5596451]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,2,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,2,1,32⟩,⟨7,0,1,8,1,128⟩]
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def Ls : Lay := ⟨130,1,4,69⟩
def ts : List (List T) := [[⟨[[[.ofNat 4480613,.negSucc 2231655]],[[.ofNat 39188446,.negSucc 38821463,.ofNat 9705366]],[[.negSucc 260464381,.ofNat 237459705,.negSucc 74223467,.ofNat 9414876]],[[.ofNat 383093122,.negSucc 305447469,.ofNat 105416346,.negSucc 19186951]],[[.ofNat 485969706,.negSucc 688926151,.ofNat 173218238,.ofNat 17818915]],[[.negSucc 2272186631,.ofNat 2889351992,.negSucc 952912745,.ofNat 38373904]],[[.ofNat 2895121898,.negSucc 3885466089,.ofNat 1499833951,.negSucc 135369461]],[[.negSucc 1535987363,.ofNat 2097754314,.negSucc 826805897,.ofNat 76194870]],[[.ofNat 277663673,.negSucc 345347414,.ofNat 97760425,.ofNat 5596451]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,4,1,4⟩,⟨3,0,1,8,1,64⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,8,1,32⟩,⟨6,0,1,16,1,64⟩,⟨7,0,1,8,1,256⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem us1 : Upto Ls ts ls 8 :=
  Upto.step us0 (n := 1) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 3138292000]],[[.negSucc 4740792999]],[[.negSucc 62633944999]],[[.ofNat 201497557784]],[[.negSucc 125562143999]],[[.negSucc 148619864999]],[[.ofNat 197250576000]],[[.negSucc 28928242999]],[[.negSucc 56286242999]],[[.ofNat 31474013000]],[[.negSucc 5096161999]]],10,0,0,0⟩
theorem cert : FarCert v 60 62 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 8) (by decide +kernel) up8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 8) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 8) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 8) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,77⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert60
