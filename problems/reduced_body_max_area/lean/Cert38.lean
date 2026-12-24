module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert32

@[expose] public section

/-! Generated certificate: largest gap `g` with `38 ≤ 32 cot (g / 2) ≤ 44`. -/

namespace ReducedBody.Cert38
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 44954061,.negSucc 17749557,.ofNat 7311943,.negSucc 26807833,.ofNat 37649036,.negSucc 12739605],[.negSucc 4687136,.ofNat 12512540,.negSucc 26038299,.ofNat 88649758,.negSucc 135373085,.ofNat 49143232,.ofNat 0],[.ofNat 5481364,.negSucc 10660638,.negSucc 36143406,.ofNat 125632652,.negSucc 55045520,.ofNat 0,.ofNat 0],[.ofNat 4978494,.negSucc 19230952,.negSucc 21858733,.ofNat 16071550,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 3109768⟩
def Lp : Lay := ⟨161,9,4,58⟩
def tp : List (List T) := [[⟨[[[.ofNat 12932028,.negSucc 1532398],[.negSucc 46706189,.ofNat 21925456,.negSucc 5481363],[.ofNat 57539062,.negSucc 59741927,.ofNat 29870964,.negSucc 4978493],[.negSucc 132370045],[.ofNat 320513508],[.negSucc 132999908]],[[.ofNat 244346,.ofNat 0,.negSucc 5481363],[.ofNat 155718912,.negSucc 113504430,.ofNat 59150553,.negSucc 4978493],[.negSucc 382485327,.ofNat 357490417,.negSucc 120867081,.ofNat 19230953],[.ofNat 373646838,.negSucc 441996131],[.negSucc 530110046,.ofNat 310692637],[.ofNat 961540524,.negSucc 452214591],[.negSucc 398999726,.ofNat 207448924]],[[.negSucc 24408501,.ofNat 0,.ofNat 0,.negSucc 4978493],[.ofNat 42909896,.negSucc 17854646,.negSucc 5481363,.ofNat 19230953],[.ofNat 492923810,.negSucc 478944288,.ofNat 161311121,.ofNat 6923252],[.negSucc 604452248,.ofNat 520279687,.negSucc 54679902],[.ofNat 1014673854,.negSucc 1336206855,.ofNat 356821587],[.negSucc 796109864,.ofNat 828834198,.negSucc 184970889],[.ofNat 961540524,.negSucc 904429183,.ofNat 191208854],[.negSucc 398999726,.ofNat 414897848,.negSucc 103260170]],[[.ofNat 6467564],[.negSucc 102959477,.ofNat 17891920],[.negSucc 558978032,.ofNat 666315787,.negSucc 189022038],[.ofNat 1104089020,.negSucc 1404003932,.ofNat 530392631,.negSucc 50640719],[.negSucc 820890598,.ofNat 933627723,.negSucc 239650792,.negSucc 9478208],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[.ofNat 6049868],[.ofNat 124958497,.negSucc 54063074],[.ofNat 270275358,.negSucc 411451115,.ofNat 124387743],[.negSucc 820890598,.ofNat 933627723,.negSucc 239650792,.negSucc 9478208],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[.negSucc 2570344],[.negSucc 82482427,.ofNat 50316016],[.negSucc 176581754,.ofNat 309132722,.negSucc 107498007],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[.ofNat 17755285,.negSucc 12733159],[.ofNat 57111340,.negSucc 139593767,.ofNat 60056450],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[],[.ofNat 15898121,.ofNat 1857164,.negSucc 6830870],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[],[],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 37]],[[.ofNat 38],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,4,4,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,2,2,8⟩,⟨2,1,1,2,2,8⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,8,8,8⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,4,4,16⟩,⟨4,1,1,4,4,8⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,4,4,2⟩,⟨5,1,1,4,4,16⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩]
theorem up0 : Upto Lp tp lp 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)
def Lm : Lay := ⟨118,9,4,36⟩
def tm : List (List T) := [[⟨[[[.ofNat 12932028,.negSucc 1532398],[.ofNat 244346,.ofNat 0,.negSucc 5481363],[.negSucc 24408501,.ofNat 0,.ofNat 0,.negSucc 4978493],[.ofNat 6467564],[.ofNat 6049868],[.negSucc 2570344]],[[.negSucc 46706189,.ofNat 21925456,.negSucc 5481363],[.ofNat 155718912,.negSucc 113504430,.ofNat 59150553,.negSucc 4978493],[.ofNat 42909896,.negSucc 17854646,.negSucc 5481363,.ofNat 19230953],[.negSucc 102959477,.ofNat 17891920],[.ofNat 124958497,.negSucc 54063074],[.negSucc 82482427,.ofNat 50316016],[.ofNat 17755285,.negSucc 12733159]],[[.ofNat 57539062,.negSucc 59741927,.ofNat 29870964,.negSucc 4978493],[.negSucc 382485327,.ofNat 357490417,.negSucc 120867081,.ofNat 19230953],[.ofNat 492923810,.negSucc 478944288,.ofNat 161311121,.ofNat 6923252],[.negSucc 558978032,.ofNat 666315787,.negSucc 189022038],[.ofNat 270275358,.negSucc 411451115,.ofNat 124387743],[.negSucc 176581754,.ofNat 309132722,.negSucc 107498007],[.ofNat 57111340,.negSucc 139593767,.ofNat 60056450],[.ofNat 15898121,.ofNat 1857164,.negSucc 6830870]],[[.negSucc 132370045],[.ofNat 373646838,.negSucc 441996131],[.negSucc 604452248,.ofNat 520279687,.negSucc 54679902],[.ofNat 1104089020,.negSucc 1404003932,.ofNat 530392631,.negSucc 50640719],[.negSucc 820890598,.ofNat 933627723,.negSucc 239650792,.negSucc 9478208],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[.ofNat 320513508],[.negSucc 530110046,.ofNat 310692637],[.ofNat 1014673854,.negSucc 1336206855,.ofNat 356821587],[.negSucc 820890598,.ofNat 933627723,.negSucc 239650792,.negSucc 9478208],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[.negSucc 132999908],[.ofNat 961540524,.negSucc 452214591],[.negSucc 796109864,.ofNat 828834198,.negSucc 184970889],[.ofNat 979251634,.negSucc 1346425315,.ofNat 548030441,.negSucc 60597707],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[.negSucc 398999726,.ofNat 207448924],[.ofNat 961540524,.negSucc 904429183,.ofNat 191208854],[.negSucc 531369772,.ofNat 725590485,.negSucc 288231060,.ofNat 28983697],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[],[.negSucc 398999726,.ofNat 414897848,.negSucc 103260170],[.ofNat 320513508,.negSucc 452214591,.ofNat 191208854,.negSucc 21858733],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]],[[],[],[],[.negSucc 132999908,.ofNat 207448924,.negSucc 103260170,.ofNat 16071550]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 37]],[[.ofNat 38],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,1,1,2⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,1,1,2⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,1⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩]
theorem um0 : Upto Lm tm lm 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)
def Lr : Lay := ⟨78,1,4,32⟩
def tr : List (List T) := [[⟨[[[.ofNat 22306302,.negSucc 1532398]],[[.negSucc 49561467,.ofNat 0,.negSucc 10962727]],[[.ofNat 142548496,.negSucc 67797076,.ofNat 59150553,.negSucc 14935481]],[[.negSucc 579041651,.ofNat 209587050,.ofNat 10962728,.ofNat 38461906]],[[.ofNat 1655700870,.negSucc 1325988395,.ofNat 114420491,.ofNat 36794216]],[[.negSucc 1327479637,.ofNat 1242770548,.negSucc 120322533,.negSucc 76923811]],[[.ofNat 1602567540,.negSucc 2261072959,.ofNat 956044270,.negSucc 109293669]],[[.negSucc 797999453,.ofNat 1244693544,.negSucc 619561025,.ofNat 96429300]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,2⟩]
theorem ur0 : Upto Lr tr lr 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
def Ls : Lay := ⟨110,1,4,53⟩
def ts : List (List T) := [[⟨[[[.ofNat 3557754,.negSucc 1532398]],[[.negSucc 43362219,.ofNat 43850912,.negSucc 10962727]],[[.ofNat 183422336,.negSucc 272566044,.ofNat 118892481,.negSucc 14935481]],[[.negSucc 166066799,.ofNat 381982666,.negSucc 219808707,.ofNat 38461906]],[[.negSucc 153157497,.ofNat 203682436,.negSucc 147884316,.ofNat 36794216]],[[.negSucc 497683941,.ofNat 416689180,.ofNat 72536066,.negSucc 76923811]],[[.ofNat 1602567540,.negSucc 2261072959,.ofNat 956044270,.negSucc 109293669]],[[.negSucc 797999453,.ofNat 1244693544,.negSucc 619561025,.ofNat 96429300]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,8,1,32⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 4978493999]],[[.ofNat 13749589000]],[[.ofNat 9871614000]],[[.ofNat 62068491784]],[[.negSucc 144548412999]],[[.negSucc 15854678999]],[[.ofNat 128061143000]],[[.negSucc 22335397999]],[[.negSucc 37649035999]],[[.ofNat 12739606000]]],9,0,0,0⟩
theorem cert : FarCert v 38 44 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 6) (by decide +kernel) up0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 6) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 6) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 6) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨106,1,1,67⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert38
