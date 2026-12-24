module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert38

@[expose] public section

/-! Generated certificate: largest gap `g` with `44 ≤ 32 cot (g / 2) ≤ 48`. -/

namespace ReducedBody.Cert44
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 42560622,.negSucc 10385755,.negSucc 2258865,.negSucc 16850955,.ofNat 26025932,.negSucc 8597753],[.negSucc 3247984,.ofNat 3968648,.negSucc 11777174,.ofNat 69539952,.negSucc 102569091,.ofNat 35869786,.ofNat 0],[.ofNat 6705174,.negSucc 15437135,.negSucc 27265455,.ofNat 98075951,.negSucc 42432697,.ofNat 0,.ofNat 0],[.ofNat 4805118,.negSucc 18328806,.negSucc 16280544,.ofNat 13042080,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 2746013⟩
def Lp : Lay := ⟨169,9,4,60⟩
def tp : List (List T) := [[⟨[[[.ofNat 11250231,.negSucc 2244040],[.negSucc 34469925,.ofNat 26820696,.negSucc 6705173],[.ofNat 27716999,.negSucc 57661415,.ofNat 28830708,.negSucc 4805117],[.negSucc 95327556],[.ofNat 242951520],[.negSucc 99942317]],[[.ofNat 288066,.ofNat 0,.negSucc 6705173],[.ofNat 139159654,.negSucc 108573049,.ofNat 63406922,.negSucc 4805117],[.negSucc 291726398,.ofNat 306409123,.negSucc 116678015,.ofNat 18328807],[.ofNat 210779685,.negSucc 314050177],[.negSucc 385924988,.ofNat 228945865],[.ofNat 728854560,.negSucc 347562628],[.negSucc 299826953,.ofNat 159861422]],[[.negSucc 24668058,.ofNat 0,.ofNat 0,.negSucc 4805117],[.ofNat 53155701,.negSucc 22598384,.negSucc 6705173,.ofNat 18328807],[.ofNat 380905646,.negSucc 382671902,.ofNat 144152106,.ofNat 1865191],[.negSucc 408872678,.ofNat 348231351,.negSucc 19411833],[.ofNat 696682725,.negSucc 975662984,.ofNat 263982682],[.negSucc 585809624,.ofNat 617753152,.negSucc 135396910],[.ofNat 728854560,.negSucc 695125257,.ofNat 146917586],[.negSucc 299826953,.ofNat 319722844,.negSucc 81558937]],[[.ofNat 7094733],[.negSucc 101762094,.ofNat 16505082],[.negSucc 434303298,.ofNat 549376631,.negSucc 161105037],[.ofNat 781537790,.negSucc 1017999408,.ofNat 384749720,.negSucc 34426280],[.negSucc 593458854,.ofNat 677395895,.negSucc 154808744,.negSucc 15860180],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[.ofNat 5252246],[.ofNat 118859115,.negSucc 49846750],[.ofNat 176037283,.negSucc 312036060,.ofNat 97446850],[.negSucc 593458854,.ofNat 677395895,.negSucc 154808744,.negSucc 15860180],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[.negSucc 2118585],[.negSucc 73725611,.ofNat 44741175],[.negSucc 121404986,.ofNat 245896300,.negSucc 88864792],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[.ofNat 13382982,.negSucc 9869369],[.ofNat 33729302,.negSucc 107454913,.ofNat 49234316],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[],[.ofNat 19895890,.negSucc 6512907,.negSucc 3306457],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[],[],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 43]],[[.ofNat 44],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,4,4,2⟩,⟨1,0,1,4,4,4⟩,⟨1,1,1,4,4,2⟩,⟨2,0,1,4,4,4⟩,⟨2,1,1,4,4,4⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,4,4,16⟩,⟨4,1,1,8,8,8⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,16⟩,⟨5,2,1,1,1,16⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,2⟩]
theorem up0 : Upto Lp tp lp 16 :=
  Upto.step Upto.zero (n := 16) (by decide +kernel)
theorem up1 : Upto Lp tp lp 21 :=
  Upto.step up0 (n := 5) (by decide +kernel)
def Lm : Lay := ⟨135,9,4,46⟩
def tm : List (List T) := [[⟨[[[.ofNat 11250231,.negSucc 2244040],[.ofNat 288066,.ofNat 0,.negSucc 6705173],[.negSucc 24668058,.ofNat 0,.ofNat 0,.negSucc 4805117],[.ofNat 7094733],[.ofNat 5252246],[.negSucc 2118585]],[[.negSucc 34469925,.ofNat 26820696,.negSucc 6705173],[.ofNat 139159654,.negSucc 108573049,.ofNat 63406922,.negSucc 4805117],[.ofNat 53155701,.negSucc 22598384,.negSucc 6705173,.ofNat 18328807],[.negSucc 101762094,.ofNat 16505082],[.ofNat 118859115,.negSucc 49846750],[.negSucc 73725611,.ofNat 44741175],[.ofNat 13382982,.negSucc 9869369]],[[.ofNat 27716999,.negSucc 57661415,.ofNat 28830708,.negSucc 4805117],[.negSucc 291726398,.ofNat 306409123,.negSucc 116678015,.ofNat 18328807],[.ofNat 380905646,.negSucc 382671902,.ofNat 144152106,.ofNat 1865191],[.negSucc 434303298,.ofNat 549376631,.negSucc 161105037],[.ofNat 176037283,.negSucc 312036060,.ofNat 97446850],[.negSucc 121404986,.ofNat 245896300,.negSucc 88864792],[.ofNat 33729302,.negSucc 107454913,.ofNat 49234316],[.ofNat 19895890,.negSucc 6512907,.negSucc 3306457]],[[.negSucc 95327556],[.ofNat 210779685,.negSucc 314050177],[.negSucc 408872678,.ofNat 348231351,.negSucc 19411833],[.ofNat 781537790,.negSucc 1017999408,.ofNat 384749720,.negSucc 34426280],[.negSucc 593458854,.ofNat 677395895,.negSucc 154808744,.negSucc 15860180],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[.ofNat 242951520],[.negSucc 385924988,.ofNat 228945865],[.ofNat 696682725,.negSucc 975662984,.ofNat 263982682],[.negSucc 593458854,.ofNat 677395895,.negSucc 154808744,.negSucc 15860180],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[.negSucc 99942317],[.ofNat 728854560,.negSucc 347562628],[.negSucc 585809624,.ofNat 617753152,.negSucc 135396910],[.ofNat 718130615,.negSucc 1009175435,.ofNat 410900268,.negSucc 44036516],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[.negSucc 299826953,.ofNat 159861422],[.ofNat 728854560,.negSucc 695125257,.ofNat 146917586],[.negSucc 395154510,.ofNat 548668709,.negSucc 216955848,.ofNat 20797433],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[],[.negSucc 299826953,.ofNat 319722844,.negSucc 81558937],[.ofNat 242951520,.negSucc 347562628,.ofNat 146917586,.negSucc 16280544],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]],[[],[],[],[.negSucc 99942317,.ofNat 159861422,.negSucc 81558937,.ofNat 13042080]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 43]],[[.ofNat 44],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,4,4,1⟩,⟨1,0,1,1,1,2⟩,⟨1,1,1,4,4,1⟩,⟨2,0,1,1,1,2⟩,⟨2,1,1,1,1,4⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,1,1,2⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩]
theorem um0 : Upto Lm tm lm 21 :=
  Upto.step Upto.zero (n := 21) (by decide +kernel)
def Lr : Lay := ⟨81,1,4,32⟩
def tr : List (List T) := [[⟨[[[.ofNat 17746201,.negSucc 2244040]],[[.negSucc 15298459,.ofNat 0,.negSucc 13410347]],[[.ofNat 52683230,.negSucc 42336423,.ofNat 63406922,.negSucc 14415353]],[[.negSucc 396608687,.ofNat 119285486,.ofNat 13410348,.ofNat 36657614]],[[.ofNat 1182585765,.negSucc 942150533,.ofNat 57360116,.ofNat 30695899]],[[.negSucc 980964135,.ofNat 915783460,.negSucc 52234015,.negSucc 73315227]],[[.ofNat 1214757600,.negSucc 1737813144,.ofNat 734587930,.negSucc 81402724]],[[.negSucc 599653907,.ofNat 959168532,.negSucc 489353627,.ofNat 78252480]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,2⟩]
theorem ur0 : Upto Lr tr lr 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
def Ls : Lay := ⟨110,1,4,53⟩
def ts : List (List T) := [[⟨[[[.ofNat 4754261,.negSucc 2244040]],[[.negSucc 53065259,.ofNat 53641392,.negSucc 13410347]],[[.ofNat 186733034,.negSucc 281156343,.ofNat 121068338,.negSucc 14415353]],[[.negSucc 120270915,.ofNat 341053206,.negSucc 206535335,.ofNat 36657614]],[[.negSucc 207664750,.ofNat 233190154,.negSucc 138006423,.ofNat 30695899]],[[.negSucc 341518447,.ofNat 263311956,.ofNat 104270944,.negSucc 73315227]],[[.ofNat 1214757600,.negSucc 1737813144,.ofNat 734587930,.negSucc 81402724]],[[.negSucc 599653907,.ofNat 959168532,.negSucc 489353627,.ofNat 78252480]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,8,1,32⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 4805117999]],[[.ofNat 11623633000]],[[.ofNat 6903260000]],[[.ofNat 64763902784]],[[.negSucc 128859397999]],[[.negSucc 16721497999]],[[.ofNat 104827958000]],[[.negSucc 19018829999]],[[.negSucc 26025931999]],[[.ofNat 8597754000]]],9,0,0,0⟩
theorem cert : FarCert v 44 48 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 6) (by decide +kernel) up1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 6) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 6) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 6) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨107,1,1,67⟩) (t := tt) (m := 1) (n := 4) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert44
