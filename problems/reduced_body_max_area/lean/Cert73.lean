module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert72

@[expose] public section

/-! Generated certificate: largest gap `g` with `73 ≤ 32 cot (g / 2) ≤ 74`. -/

namespace ReducedBody.Cert73
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36677252,.negSucc 1260795,.negSucc 8193129,.negSucc 6898391,.ofNat 13728978,.negSucc 6916071,.ofNat 1181861],[.negSucc 126504,.ofNat 4286476,.negSucc 41714288,.ofNat 98898096,.negSucc 100247318,.ofNat 46505439,.negSucc 8170193,.ofNat 0],[.negSucc 2409136,.ofNat 32460506,.negSucc 103555999,.ofNat 136037366,.negSucc 76417988,.ofNat 15553254,.ofNat 0,.ofNat 0],[.negSucc 11924448,.ofNat 38445347,.negSucc 68191216,.ofNat 44962037,.negSucc 9934450,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1481014⟩
def Lp : Lay := ⟨195,10,4,72⟩
def tp : List (List T) := [[⟨[[[.ofNat 5958343,.negSucc 2835522],[.ofNat 1680139,.negSucc 9636547,.ofNat 2409137],[.negSucc 17489477,.ofNat 143093388,.negSucc 71546693,.ofNat 11924449],[.negSucc 247797834],[.ofNat 318204880],[.negSucc 174801536],[.ofNat 34839760]],[[.ofNat 616543,.ofNat 0,.ofNat 2409137],[.ofNat 80998789,.negSucc 88435066,.negSucc 34679420,.ofNat 11924449],[.ofNat 45532262,.negSucc 40529824,.ofNat 233081219,.negSucc 38445346],[.ofNat 551923222,.negSucc 719304349],[.negSucc 918195041,.ofNat 755573665],[.ofNat 989454400,.negSucc 645975756],[.negSucc 524404610,.ofNat 334227528],[.ofNat 104519280,.negSucc 69080054]],[[.negSucc 29371361,.ofNat 0,.ofNat 0,.ofNat 11924449],[.ofNat 15558002,.ofNat 6590339,.ofNat 2409137,.negSucc 38445346],[.negSucc 113943148,.ofNat 86971441,.negSucc 76286955,.ofNat 103964564],[.negSucc 942064268,.ofNat 1616475439,.negSucc 651497318],[.ofNat 1223172742,.negSucc 2084584456,.ofNat 794812494],[.negSucc 1267798115,.ofNat 1845374858,.negSucc 641500240],[.ofNat 1059133920,.negSucc 1361031568,.ofNat 431324231],[.negSucc 524404610,.ofNat 668455056,.negSucc 211304099],[.ofNat 104519280,.negSucc 138160109,.ofNat 45356607]],[[.ofNat 26889051],[.negSucc 16160553,.negSucc 45312861],[.ofNat 311409691,.negSucc 269617880,.ofNat 79619067],[.ofNat 1296492959,.negSucc 2297190501,.ofNat 1305445649,.negSucc 250281448],[.negSucc 1275754524,.ofNat 2275825745,.negSucc 1292997559,.ofNat 250222152],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.negSucc 18672191],[.ofNat 17445150,.ofNat 35677709],[.negSucc 503564229,.ofNat 488303039,.negSucc 154635509],[.negSucc 1275754524,.ofNat 2275825745,.negSucc 1292997559,.ofNat 250222152],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.ofNat 8133415],[.ofNat 21840448,.negSucc 39613276],[.ofNat 420110558,.negSucc 414954149,.ofNat 128716285],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.negSucc 1369529],[.negSucc 32710898,.ofNat 28555572],[.negSucc 276083911,.ofNat 302052339,.negSucc 97036482],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[.ofNat 9625488,.negSucc 6867038],[.ofNat 144050445,.negSucc 176761343,.ofNat 58468122],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[],[.negSucc 33640829,.ofNat 43266318,.negSucc 14250098],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[],[],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 72]],[[.ofNat 73],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,8⟩,⟨2,1,1,1,1,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,2⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,4,4,1⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,16⟩,⟨8,4,1,1,1,16⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,8,8,32⟩,⟨9,4,1,4,4,32⟩,⟨9,5,1,1,1,16⟩,⟨9,6,1,1,1,16⟩,⟨9,7,1,1,1,16⟩,⟨9,8,1,1,1,32⟩,⟨9,9,1,1,1,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 48 :=
  Upto.step up1 (n := 37) (by decide +kernel)
theorem up3 : Upto Lp tp lp 49 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 55 :=
  Upto.step up3 (n := 6) (by decide +kernel)
def Lm : Lay := ⟨199,10,4,79⟩
def tm : List (List T) := [[⟨[[[.ofNat 5958343,.negSucc 2835522],[.ofNat 616543,.ofNat 0,.ofNat 2409137],[.negSucc 29371361,.ofNat 0,.ofNat 0,.ofNat 11924449],[.ofNat 26889051],[.negSucc 18672191],[.ofNat 8133415],[.negSucc 1369529]],[[.ofNat 1680139,.negSucc 9636547,.ofNat 2409137],[.ofNat 80998789,.negSucc 88435066,.negSucc 34679420,.ofNat 11924449],[.ofNat 15558002,.ofNat 6590339,.ofNat 2409137,.negSucc 38445346],[.negSucc 16160553,.negSucc 45312861],[.ofNat 17445150,.ofNat 35677709],[.ofNat 21840448,.negSucc 39613276],[.negSucc 32710898,.ofNat 28555572],[.ofNat 9625488,.negSucc 6867038]],[[.negSucc 17489477,.ofNat 143093388,.negSucc 71546693,.ofNat 11924449],[.ofNat 45532262,.negSucc 40529824,.ofNat 233081219,.negSucc 38445346],[.negSucc 113943148,.ofNat 86971441,.negSucc 76286955,.ofNat 103964564],[.ofNat 311409691,.negSucc 269617880,.ofNat 79619067],[.negSucc 503564229,.ofNat 488303039,.negSucc 154635509],[.ofNat 420110558,.negSucc 414954149,.ofNat 128716285],[.negSucc 276083911,.ofNat 302052339,.negSucc 97036482],[.ofNat 144050445,.negSucc 176761343,.ofNat 58468122],[.negSucc 33640829,.ofNat 43266318,.negSucc 14250098]],[[.negSucc 247797834],[.ofNat 551923222,.negSucc 719304349],[.negSucc 942064268,.ofNat 1616475439,.negSucc 651497318],[.ofNat 1296492959,.negSucc 2297190501,.ofNat 1305445649,.negSucc 250281448],[.negSucc 1275754524,.ofNat 2275825745,.negSucc 1292997559,.ofNat 250222152],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.ofNat 318204880],[.negSucc 918195041,.ofNat 755573665],[.ofNat 1223172742,.negSucc 2084584456,.ofNat 794812494],[.negSucc 1275754524,.ofNat 2275825745,.negSucc 1292997559,.ofNat 250222152],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.negSucc 174801536],[.ofNat 989454400,.negSucc 645975756],[.negSucc 1267798115,.ofNat 1845374858,.negSucc 641500240],[.ofNat 1137040034,.negSucc 2080335918,.ofNat 1226136725,.negSucc 246301452],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[.ofNat 34839760],[.negSucc 524404610,.ofNat 334227528],[.ofNat 1059133920,.negSucc 1361031568,.ofNat 431324231],[.negSucc 772202445,.ofNat 1424028721,.negSucc 852804340,.ofNat 173331458],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[.ofNat 104519280,.negSucc 69080054],[.negSucc 524404610,.ofNat 668455056,.negSucc 211304099],[.ofNat 422724160,.negSucc 784135866,.ofNat 476680838,.negSucc 97994569],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[],[.ofNat 104519280,.negSucc 138160109,.ofNat 45356607],[.negSucc 174801536,.ofNat 334227528,.negSucc 211304099,.ofNat 44962037],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]],[[],[],[],[.ofNat 34839760,.negSucc 69080054,.ofNat 45356607,.negSucc 9934450]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 72]],[[.ofNat 73],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,32,32,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,2,2,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,4⟩,⟨3,1,1,8,8,8⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,4⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,8⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,16⟩,⟨9,9,1,1,1,32⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 51 :=
  Upto.step um0 (n := 40) (by decide +kernel)
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 4) (by decide +kernel)
def Lr : Lay := ⟨119,1,4,55⟩
def tr : List (List T) := [[⟨[[[.ofNat 6211353,.negSucc 2835522]],[[.negSucc 15912817,.ofNat 0,.ofNat 4818274]],[[.ofNat 307038559,.negSucc 212606044,.negSucc 34679420,.ofNat 35773347]],[[.negSucc 1007104157,.ofNat 860901774,.negSucc 4818273,.negSucc 76890693]],[[.ofNat 1824742742,.negSucc 2157913049,.ofNat 545312576,.ofNat 32417870]],[[.negSucc 2040000561,.ofNat 3022294660,.negSucc 1298176363,.ofNat 153781388]],[[.ofNat 1834902720,.negSucc 3229878784,.ofNat 1839124906,.negSucc 350890535]],[[.negSucc 1048809221,.ofNat 2005365168,.negSucc 1267824599,.ofNat 269772222]],[[.ofNat 243878320,.negSucc 483560384,.ofNat 317496249,.negSucc 69541156]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,4,1,128⟩,⟨9,0,1,1,1,64⟩]
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def Ls : Lay := ⟨128,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 5705333,.negSucc 2835522]],[[.ofNat 20506182,.negSucc 19273095,.ofNat 4818274]],[[.negSucc 262596032,.ofNat 333264779,.negSucc 177772808,.ofNat 35773347]],[[.ofNat 678280390,.negSucc 890234553,.ofNat 456525890,.negSucc 76890693]],[[.negSucc 482840065,.ofNat 566975086,.negSucc 272982027,.ofNat 32417870]],[[.negSucc 703090449,.ofNat 1331861860,.negSucc 758631919,.ofNat 153781388]],[[.ofNat 1558582500,.negSucc 2867025928,.ofNat 1719911494,.negSucc 350890535]],[[.negSucc 1048809221,.ofNat 2005365168,.negSucc 1267824599,.ofNat 269772222]],[[.ofNat 243878320,.negSucc 483560384,.ofNat 317496249,.negSucc 69541156]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,4,1,64⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,1,1,16⟩,⟨6,0,1,1,1,16⟩,⟨7,0,1,1,1,64⟩,⟨8,0,1,1,1,32⟩,⟨9,0,1,1,1,16⟩]
theorem us0 : Upto Ls ts ls 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 11924449000]],[[.negSucc 36036209999]],[[.ofNat 5264812000]],[[.ofNat 108816661784]],[[.negSucc 121065877999]],[[.negSucc 21219310999]],[[.ofNat 92887195000]],[[.negSucc 39607046999]],[[.negSucc 5558783999]],[[.ofNat 6916072000]],[[.negSucc 1181860999]]],10,0,0,0⟩
theorem cert : FarCert v 73 74 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 10) (by decide +kernel) up4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 10) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 10) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 10) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,79⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert73
