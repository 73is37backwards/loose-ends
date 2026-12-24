module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert52

@[expose] public section

/-! Generated certificate: largest gap `g` with `54 ≤ 32 cot (g / 2) ≤ 56`. -/

namespace ReducedBody.Cert54
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 38465708,.negSucc 732827,.negSucc 16340037,.ofNat 5801030,.ofNat 2857911,.negSucc 1178557],[.negSucc 784510,.negSucc 5777763,.ofNat 2662013,.ofNat 31041984,.negSucc 40722049,.ofNat 12011787,.ofNat 0],[.ofNat 5706279,.negSucc 8293679,.negSucc 27333840,.ofNat 59779711,.negSucc 22834796,.ofNat 0,.ofNat 0],[.ofNat 2569807,.negSucc 10464053,.negSucc 13617687,.ofNat 10982835,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1995948⟩
def Lp : Lay := ⟨175,9,4,64⟩
def tp : List (List T) := [[⟨[[[.ofNat 8118661,.negSucc 3207384],[.negSucc 12073900,.ofNat 22825116,.negSucc 5706278],[.negSucc 9307081,.negSucc 30837683,.ofNat 15418842,.negSucc 2569806],[.negSucc 42110740],[.ofNat 116977360],[.negSucc 47007976]],[[.negSucc 804312,.ofNat 0,.negSucc 5706278],[.ofNat 86063823,.negSucc 84515966,.ofNat 49557533,.negSucc 2569806],[.negSucc 116394643,.ofNat 185520946,.negSucc 68490602,.ofNat 10464054],[.ofNat 27380746,.negSucc 174175741],[.negSucc 173340199,.ofNat 144947390],[.ofNat 350932080,.negSucc 201134535],[.negSucc 141023930,.ofNat 90629886]],[[.negSucc 19401897,.ofNat 0,.ofNat 0,.negSucc 2569806],[.ofNat 95398312,.negSucc 49383065,.negSucc 5706278,.ofNat 10464054],[.ofNat 144163401,.negSucc 198673912,.ofNat 100870094,.ofNat 5908267],[.negSucc 141086554,.ofNat 219201754,.negSucc 41960380],[.ofNat 261335466,.negSucc 549486019,.ofNat 185262449],[.negSucc 267356153,.ofNat 380524666,.negSucc 107508282],[.ofNat 350932080,.negSucc 402269071,.ofNat 100632775],[.negSucc 141023930,.ofNat 181259772,.negSucc 55783301]],[[.negSucc 954880],[.negSucc 113444573,.ofNat 31768382],[.negSucc 103837802,.ofNat 252034782,.negSucc 101632018],[.ofNat 338132013,.negSucc 594412496,.ofNat 287443454,.negSucc 33143642],[.negSucc 256604938,.ofNat 417651848,.negSucc 149468663,.ofNat 1556343],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[.ofNat 8297884],[.ofNat 107570948,.negSucc 55727161],[.negSucc 87278045,.negSucc 47555067,.ofNat 37269035],[.negSucc 256604938,.ofNat 417651848,.negSucc 149468663,.ofNat 1556343],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[.negSucc 1018732],[.negSucc 51074963,.ofNat 37984308],[.ofNat 64412062,.ofNat 41830722,.negSucc 38498586],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[.negSucc 1637594,.negSucc 709301],[.negSucc 51336991,.ofNat 262028,.ofNat 18926647],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[],[.ofNat 40235841,.negSucc 41873435,.ofNat 10113708],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[],[],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 53]],[[.ofNat 54],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.negSucc 22]],[[.ofNat 16]]],1,0,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lp : List Tile := [⟨0,0,1,16,16,8⟩,⟨1,0,1,8,8,16⟩,⟨1,1,1,8,8,4⟩,⟨2,0,1,16,16,8⟩,⟨2,1,1,4,4,32⟩,⟨2,2,1,1,1,2⟩,⟨3,0,1,8,8,8⟩,⟨3,1,1,4,4,32⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,16⟩,⟨5,2,1,1,1,8⟩,⟨5,3,1,1,1,16⟩,⟨5,4,1,1,1,16⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,32⟩,⟨6,3,1,1,1,32⟩,⟨6,4,1,1,1,32⟩,⟨6,5,1,1,1,16⟩,⟨6,6,1,1,1,32⟩]
theorem up0 : Upto Lp tp lp 1 :=
  Upto.step Upto.zero (n := 1) (by decide +kernel)
theorem up1 : Upto Lp tp lp 3 :=
  Upto.step up0 (n := 2) (by decide +kernel)
theorem up2 : Upto Lp tp lp 4 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 11 :=
  Upto.step up2 (n := 7) (by decide +kernel)
theorem up4 : Upto Lp tp lp 16 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 23 :=
  Upto.step up4 (n := 7) (by decide +kernel)
theorem up6 : Upto Lp tp lp 24 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 28 :=
  Upto.step up6 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨169,9,4,64⟩
def tm : List (List T) := [[⟨[[[.ofNat 8118661,.negSucc 3207384],[.negSucc 804312,.ofNat 0,.negSucc 5706278],[.negSucc 19401897,.ofNat 0,.ofNat 0,.negSucc 2569806],[.negSucc 954880],[.ofNat 8297884],[.negSucc 1018732]],[[.negSucc 12073900,.ofNat 22825116,.negSucc 5706278],[.ofNat 86063823,.negSucc 84515966,.ofNat 49557533,.negSucc 2569806],[.ofNat 95398312,.negSucc 49383065,.negSucc 5706278,.ofNat 10464054],[.negSucc 113444573,.ofNat 31768382],[.ofNat 107570948,.negSucc 55727161],[.negSucc 51074963,.ofNat 37984308],[.negSucc 1637594,.negSucc 709301]],[[.negSucc 9307081,.negSucc 30837683,.ofNat 15418842,.negSucc 2569806],[.negSucc 116394643,.ofNat 185520946,.negSucc 68490602,.ofNat 10464054],[.ofNat 144163401,.negSucc 198673912,.ofNat 100870094,.ofNat 5908267],[.negSucc 103837802,.ofNat 252034782,.negSucc 101632018],[.negSucc 87278045,.negSucc 47555067,.ofNat 37269035],[.ofNat 64412062,.ofNat 41830722,.negSucc 38498586],[.negSucc 51336991,.ofNat 262028,.ofNat 18926647],[.ofNat 40235841,.negSucc 41873435,.ofNat 10113708]],[[.negSucc 42110740],[.ofNat 27380746,.negSucc 174175741],[.negSucc 141086554,.ofNat 219201754,.negSucc 41960380],[.ofNat 338132013,.negSucc 594412496,.ofNat 287443454,.negSucc 33143642],[.negSucc 256604938,.ofNat 417651848,.negSucc 149468663,.ofNat 1556343],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[.ofNat 116977360],[.negSucc 173340199,.ofNat 144947390],[.ofNat 261335466,.negSucc 549486019,.ofNat 185262449],[.negSucc 256604938,.ofNat 417651848,.negSucc 149468663,.ofNat 1556343],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[.negSucc 47007976],[.ofNat 350932080,.negSucc 201134535],[.negSucc 267356153,.ofNat 380524666,.negSucc 107508282],[.ofNat 321066542,.negSucc 576444813,.ofNat 285895224,.negSucc 38283256],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[.negSucc 141023930,.ofNat 90629886],[.ofNat 350932080,.negSucc 402269071,.ofNat 100632775],[.negSucc 183134671,.ofNat 326207162,.negSucc 163291584,.ofNat 22484451],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[],[.negSucc 141023930,.ofNat 181259772,.negSucc 55783301],[.ofNat 116977360,.negSucc 201134535,.ofNat 100632775,.negSucc 13617687],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]],[[],[],[],[.negSucc 47007976,.ofNat 90629886,.negSucc 55783301,.ofNat 10982835]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 53]],[[.ofNat 54],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.ofNat 2],[.negSucc 31]]],0,1,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lm : List Tile := [⟨0,0,1,16,16,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,8,8,1⟩,⟨2,0,1,16,16,2⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,2⟩,⟨3,0,1,1,1,2⟩,⟨3,1,1,1,1,2⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,2⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,32⟩]
theorem um0 : Upto Lm tm lm 28 :=
  Upto.step Upto.zero (n := 28) (by decide +kernel)
def Lr : Lay := ⟨96,1,4,40⟩
def tr : List (List T) := [[⟨[[[.ofNat 9687683,.negSucc 3207384]],[[.ofNat 21502430,.ofNat 0,.negSucc 11412557]],[[.negSucc 12800066,.negSucc 44926476,.ofNat 49557533,.negSucc 7709420]],[[.negSucc 146940533,.ofNat 74254364,.ofNat 11412558,.ofNat 20928108]],[[.ofNat 495290186,.negSucc 522527225,.ofNat 52623472,.ofNat 21327109]],[[.negSucc 450490825,.ofNat 579789560,.negSucc 95333319,.negSucc 41856215]],[[.ofNat 584886800,.negSucc 1005672679,.ofNat 503163875,.negSucc 68088439]],[[.negSucc 282047861,.ofNat 543779316,.negSucc 334699811,.ofNat 65897010]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,2,1,32⟩]
theorem ur0 : Upto Lr tr lr 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def Ls : Lay := ⟨110,1,4,54⟩
def ts : List (List T) := [[⟨[[[.ofNat 6549639,.negSucc 3207384]],[[.negSucc 47258857,.ofNat 45650232,.negSucc 11412557]],[[.ofNat 95035109,.negSucc 172951284,.ofNat 80395217,.negSucc 7709420]],[[.ofNat 70329482,.ofNat 106720932,.negSucc 114156089,.ofNat 20928108]],[[.negSucc 309247957,.ofNat 282534974,.negSucc 110788783,.ofNat 21327109]],[[.negSucc 87971281,.ofNat 133523144,.ofNat 36460700,.negSucc 41856215]],[[.ofNat 584886800,.negSucc 1005672679,.ofNat 503163875,.negSucc 68088439]],[[.negSucc 282047861,.ofNat 543779316,.negSucc 334699811,.ofNat 65897010]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,16⟩,⟨6,0,1,8,1,32⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 2569806999]],[[.ofNat 4757775000]],[[.negSucc 6866656999]],[[.ofNat 76637944784]],[[.negSucc 100907431999]],[[.negSucc 7474358999]],[[.ofNat 57062088000]],[[.negSucc 17812816999]],[[.negSucc 2857910999]],[[.ofNat 1178558000]]],9,0,0,0⟩
theorem cert : FarCert v 54 56 (nearX 2) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 7) (by decide +kernel) up7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 7) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 7) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 7) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨108,1,1,69⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert54
