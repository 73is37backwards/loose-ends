module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert71

@[expose] public section

/-! Generated certificate: largest gap `g` with `72 ≤ 32 cot (g / 2) ≤ 73`. -/

namespace ReducedBody.Cert72
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36435841,.negSucc 1003819,.negSucc 8399073,.negSucc 6109768,.ofNat 12513866,.negSucc 6205107,.ofNat 1039460],[.negSucc 88941,.ofNat 3344354,.negSucc 37190621,.ofNat 87597094,.negSucc 86046097,.ofNat 38252979,.negSucc 6415686,.ofNat 0],[.negSucc 1763275,.ofNat 25481243,.negSucc 79587666,.ofNat 99609865,.negSucc 51639294,.ofNat 9485961,.ofNat 0,.ofNat 0],[.negSucc 8795517,.ofNat 22552247,.negSucc 38230628,.ofNat 20862512,.negSucc 3052725,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1384933⟩
def Lp : Lay := ⟨212,10,4,81⟩
def tp : List (List T) := [[⟨[[[.ofNat 5562333,.negSucc 2680923],[.ofNat 941654,.negSucc 7053103,.ofNat 1763276],[.negSucc 7295834,.ofNat 105546216,.negSucc 52773107,.ofNat 8795518],[.negSucc 195846776],[.ofNat 236400458],[.negSucc 116959893],[.ofNat 19993834]],[[.ofNat 577258,.ofNat 0,.ofNat 1763276],[.ofNat 80299156,.negSucc 87944209,.negSucc 18313364,.ofNat 8795518],[.negSucc 26710046,.ofNat 43620007,.ofNat 137076758,.negSucc 22552246],[.ofNat 425605385,.negSucc 514497376],[.negSucc 704500224,.ofNat 518548274],[.ofNat 729195208,.negSucc 434503501],[.negSucc 350879681,.ofNat 204119105],[.ofNat 59981502,.negSucc 34545786]],[[.negSucc 28903970,.ofNat 0,.ofNat 0,.ofNat 8795518],[.ofNat 34391073,.negSucc 4103696,.ofNat 1763276,.negSucc 22552246],[.ofNat 63549660,.negSucc 114408016,.negSucc 1651576,.ofNat 64617183],[.negSucc 722834574,.ofNat 1161148424,.negSucc 410478922],[.ofNat 918400135,.negSucc 1463498255,.ofNat 499115440],[.negSucc 938420012,.ofNat 1241215653,.negSucc 375698069],[.ofNat 769182876,.negSucc 903552790,.ofNat 251590030],[.negSucc 350879681,.ofNat 408238210,.negSucc 114226830],[.ofNat 59981502,.negSucc 69091573,.ofNat 18644139]],[[.ofNat 24451905],[.negSucc 70599018,.negSucc 14132944],[.ofNat 46784965,.ofNat 44140580,.negSucc 14676886],[.ofNat 991249216,.negSucc 1648005589,.ofNat 850707218,.negSucc 144131166],[.negSucc 944531462,.ofNat 1562515728,.negSucc 786176992,.ofNat 130244277],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.negSucc 12152995],[.ofNat 87345951,.negSucc 6359573],[.negSucc 192308004,.ofNat 96580200,.negSucc 30741571],[.negSucc 944531462,.ofNat 1562515728,.negSucc 786176992,.ofNat 130244277],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.ofNat 1271088],[.negSucc 39161583,.ofNat 1879802],[.ofNat 147345649,.negSucc 55019446,.ofNat 9965556],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.ofNat 1057008],[.ofNat 8689414,.negSucc 2438074],[.negSucc 105309109,.ofNat 64863485,.negSucc 14426455],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[.negSucc 3625089,.ofNat 3398057],[.ofNat 57358528,.negSucc 48669113,.ofNat 10948241],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[],[.negSucc 9110071,.ofNat 5484982,.ofNat 327783],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[],[],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 71]],[[.ofNat 72],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,8⟩,⟨2,1,1,8,8,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,2⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,4,4,1⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,8⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,32⟩,⟨8,4,1,1,1,32⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,4,4,16,32⟩,⟨9,4,1,2,2,32⟩,⟨9,5,1,1,1,16⟩,⟨9,6,1,1,1,16⟩,⟨9,7,1,1,1,16⟩,⟨9,8,1,1,1,16⟩,⟨9,9,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 48 :=
  Upto.step up1 (n := 37) (by decide +kernel)
theorem up3 : Upto Lp tp lp 49 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 50 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 51 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 52 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 58 :=
  Upto.step up6 (n := 6) (by decide +kernel)
def Lm : Lay := ⟨182,10,4,70⟩
def tm : List (List T) := [[⟨[[[.ofNat 5562333,.negSucc 2680923],[.ofNat 577258,.ofNat 0,.ofNat 1763276],[.negSucc 28903970,.ofNat 0,.ofNat 0,.ofNat 8795518],[.ofNat 24451905],[.negSucc 12152995],[.ofNat 1271088],[.ofNat 1057008]],[[.ofNat 941654,.negSucc 7053103,.ofNat 1763276],[.ofNat 80299156,.negSucc 87944209,.negSucc 18313364,.ofNat 8795518],[.ofNat 34391073,.negSucc 4103696,.ofNat 1763276,.negSucc 22552246],[.negSucc 70599018,.negSucc 14132944],[.ofNat 87345951,.negSucc 6359573],[.negSucc 39161583,.ofNat 1879802],[.ofNat 8689414,.negSucc 2438074],[.negSucc 3625089,.ofNat 3398057]],[[.negSucc 7295834,.ofNat 105546216,.negSucc 52773107,.ofNat 8795518],[.negSucc 26710046,.ofNat 43620007,.ofNat 137076758,.negSucc 22552246],[.ofNat 63549660,.negSucc 114408016,.negSucc 1651576,.ofNat 64617183],[.ofNat 46784965,.ofNat 44140580,.negSucc 14676886],[.negSucc 192308004,.ofNat 96580200,.negSucc 30741571],[.ofNat 147345649,.negSucc 55019446,.ofNat 9965556],[.negSucc 105309109,.ofNat 64863485,.negSucc 14426455],[.ofNat 57358528,.negSucc 48669113,.ofNat 10948241],[.negSucc 9110071,.ofNat 5484982,.ofNat 327783]],[[.negSucc 195846776],[.ofNat 425605385,.negSucc 514497376],[.negSucc 722834574,.ofNat 1161148424,.negSucc 410478922],[.ofNat 991249216,.negSucc 1648005589,.ofNat 850707218,.negSucc 144131166],[.negSucc 944531462,.ofNat 1562515728,.negSucc 786176992,.ofNat 130244277],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.ofNat 236400458],[.negSucc 704500224,.ofNat 518548274],[.ofNat 918400135,.negSucc 1463498255,.ofNat 499115440],[.negSucc 944531462,.ofNat 1562515728,.negSucc 786176992,.ofNat 130244277],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.negSucc 116959893],[.ofNat 729195208,.negSucc 434503501],[.negSucc 938420012,.ofNat 1241215653,.negSucc 375698069],[.ofNat 832251185,.negSucc 1418050167,.ofNat 750705470,.negSucc 132645582],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[.ofNat 19993834],[.negSucc 350879681,.ofNat 204119105],[.ofNat 769182876,.negSucc 903552790,.ofNat 251590030],[.negSucc 546726458,.ofNat 926786484,.negSucc 489924900,.ofNat 85139783],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[.ofNat 59981502,.negSucc 34545786],[.negSucc 350879681,.ofNat 408238210,.negSucc 114226830],[.ofNat 296381960,.negSucc 503595075,.ofNat 270234169,.negSucc 47388806],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[],[.ofNat 59981502,.negSucc 69091573,.ofNat 18644139],[.negSucc 116959893,.ofNat 204119105,.negSucc 114226830,.ofNat 20862512],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]],[[],[],[],[.ofNat 19993834,.negSucc 34545786,.ofNat 18644139,.negSucc 3052725]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 71]],[[.ofNat 72],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,1⟩,⟨2,1,1,2,2,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,4⟩,⟨3,1,1,8,8,8⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,4⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,16⟩,⟨9,9,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem um1 : Upto Lm tm lm 55 :=
  Upto.step um0 (n := 15) (by decide +kernel)
def Lr : Lay := ⟨129,1,4,71⟩
def tr : List (List T) := [[⟨[[[.ofNat 5740217,.negSucc 2680923]],[[.negSucc 12222899,.ofNat 0,.ofNat 3526552]],[[.ofNat 262054008,.negSucc 184507333,.negSucc 18313364,.ofNat 26386554]],[[.negSucc 795610007,.ofNat 642600150,.negSucc 3526551,.negSucc 45104493]],[[.ofNat 1371207217,.negSucc 1543492130,.ofNat 369905143,.ofNat 11844075]],[[.negSucc 1485146471,.ofNat 2074193096,.negSucc 817431293,.ofNat 90208988]],[[.ofNat 1321959128,.negSucc 2172517509,.ofNat 1127441177,.negSucc 194205870]],[[.negSucc 701759363,.ofNat 1224714630,.negSucc 685360985,.ofNat 125175072]],[[.ofNat 139956838,.negSucc 241820508,.ofNat 130508973,.negSucc 21369081]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,16,1,32⟩,⟨9,0,1,1,1,32⟩]
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def Ls : Lay := ⟨127,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 5384449,.negSucc 2680923]],[[.ofNat 15260724,.negSucc 14106207,.ofNat 3526552]],[[.negSucc 196104639,.ofNat 230435042,.negSucc 123859580,.ofNat 26386554]],[[.ofNat 462106668,.negSucc 535355113,.ofNat 267100412,.negSucc 45104493]],[[.negSucc 228623642,.ofNat 170921885,.negSucc 88862404,.ofNat 11844075]],[[.negSucc 668670051,.ofNat 1160378448,.negSucc 567081149,.ofNat 90208988]],[[.ofNat 1183775980,.negSucc 2023364397,.ofNat 1090808465,.negSucc 194205870]],[[.negSucc 701759363,.ofNat 1224714630,.negSucc 685360985,.ofNat 125175072]],[[.ofNat 139956838,.negSucc 241820508,.ofNat 130508973,.negSucc 21369081]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,8⟩,⟨2,0,1,8,1,32⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,1,1,16⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,4,1,64⟩,⟨8,0,1,1,1,64⟩,⟨9,0,1,1,1,16⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 10 :=
  Upto.step us0 (n := 4) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 8795518000]],[[.negSucc 20788970999]],[[.negSucc 17946237999]],[[.ofNat 109889975784]],[[.negSucc 95802357999]],[[.negSucc 34953978999]],[[.ofNat 84959211000]],[[.negSucc 32143209999]],[[.negSucc 6098178999]],[[.ofNat 6205108000]],[[.negSucc 1039459999]]],10,0,0,0⟩
theorem cert : FarCert v 72 73 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 10) (by decide +kernel) up7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 10) (by decide +kernel) um1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 10) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 10) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,79⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert72
