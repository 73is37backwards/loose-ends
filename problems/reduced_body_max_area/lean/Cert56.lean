module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert54

@[expose] public section

/-! Generated certificate: largest gap `g` with `56 ≤ 32 cot (g / 2) ≤ 58`. -/

namespace ReducedBody.Cert56
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 39476229,.negSucc 16463547,.ofNat 43363449,.negSucc 100489024,.ofNat 102534966,.negSucc 48792439,.ofNat 9039053],[.negSucc 2285174,.ofNat 18116734,.negSucc 114431922,.ofNat 292061905,.negSucc 336608194,.ofNat 177910534,.negSucc 35803231,.ofNat 0],[.negSucc 1925498,.ofNat 53537551,.negSucc 214568215,.ofNat 324113187,.negSucc 199032993,.ofNat 43055386,.ofNat 0,.ofNat 0],[.negSucc 2571974,.ofNat 19746290,.negSucc 74287202,.ofNat 61164720,.negSucc 13402814,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1790078⟩
def Lp : Lay := ⟨192,10,4,70⟩
def tp : List (List T) := [[⟨[[[.ofNat 7216778,.negSucc 1294980],[.negSucc 28803784,.negSucc 7701995,.ofNat 1925499],[.ofNat 193329098,.ofNat 30863700,.negSucc 15431849,.ofNat 2571975],[.negSucc 626865435],[.ofNat 837543551],[.negSucc 486900687],[.ofNat 101300486]],[[.negSucc 272312,.ofNat 0,.ofNat 1925499],[.ofNat 103372142,.negSucc 90636902,.negSucc 27699043,.ofNat 2571975],[.negSucc 570710462,.ofNat 557747463,.ofNat 120403239,.negSucc 19746289],[.ofNat 1479258245,.negSucc 1436919127],[.negSucc 2367496995,.ofNat 1539907889],[.ofNat 2613931139,.negSucc 1369818626],[.negSucc 1460702063,.ofNat 759470682],[.ofNat 303901458,.negSucc 162122448]],[[.negSucc 20102897,.ofNat 0,.ofNat 0,.ofNat 2571975],[.ofNat 123073857,.negSucc 63569920,.ofNat 1925499,.negSucc 19746289],[.ofNat 804955479,.negSucc 875284358,.ofNat 198750218,.ofNat 82003128],[.negSucc 2477014338,.ofNat 3144717767,.negSucc 932066824],[.ofNat 3255645833,.negSucc 4243656882,.ofNat 1238466899],[.negSucc 3341298371,.ofNat 3839286460,.negSucc 1038861393],[.ofNat 2816532111,.negSucc 2901759702,.ofNat 713502458],[.negSucc 1460702063,.ofNat 1518941364,.negSucc 382527153],[.ofNat 303901458,.negSucc 324244897,.ofNat 83263831]],[[.negSucc 3249045],[.negSucc 191923586,.ofNat 73683824],[.negSucc 848532770,.ofNat 1070855307,.negSucc 328123024],[.ofNat 3334541825,.negSucc 4545854027,.ofNat 1941503079,.negSucc 243980348],[.negSucc 3377804152,.ofNat 4641691399,.negSucc 1970928218,.ofNat 242733030],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.ofNat 15752755],[.ofNat 210496584,.negSucc 114496950],[.ofNat 502078229,.negSucc 758463578,.ofNat 251171723],[.negSucc 3377804152,.ofNat 4641691399,.negSucc 1970928218,.ofNat 242733030],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.negSucc 8750179],[.negSucc 147564672,.ofNat 98855665],[.negSucc 250315341,.ofNat 479972860,.negSucc 186407013],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.ofNat 2888392],[.ofNat 47072048,.negSucc 36661293],[.ofNat 68084431,.negSucc 219971414,.ofNat 106945460],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[.negSucc 11533013,.ofNat 10099095],[.ofNat 58239300,.negSucc 11167251,.negSucc 15538833],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[],[.negSucc 20343439,.ofNat 8810426,.ofNat 2846941],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[],[],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 55]],[[.ofNat 56],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.negSucc 22]],[[.ofNat 16]]],1,0,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,4,4,4⟩,⟨1,1,1,4,4,2⟩,⟨2,0,1,8,8,8⟩,⟨2,1,1,4,4,32⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,8⟩,⟨3,1,1,8,8,16⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,32⟩,⟨5,2,1,1,1,8⟩,⟨5,3,1,1,1,16⟩,⟨5,4,1,1,1,16⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,32⟩,⟨6,3,1,2,2,32⟩,⟨6,4,1,1,1,32⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,8,8,32⟩,⟨7,3,1,1,1,32⟩,⟨7,4,1,1,1,32⟩,⟨7,5,1,1,1,32⟩,⟨7,6,1,2,2,32⟩,⟨7,7,1,2,2,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 14 :=
  Upto.step up0 (n := 7) (by decide +kernel)
theorem up2 : Upto Lp tp lp 18 :=
  Upto.step up1 (n := 4) (by decide +kernel)
theorem up3 : Upto Lp tp lp 23 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 24 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 30 :=
  Upto.step up4 (n := 6) (by decide +kernel)
theorem up6 : Upto Lp tp lp 31 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 36 :=
  Upto.step up6 (n := 5) (by decide +kernel)
def Lm : Lay := ⟨205,10,4,81⟩
def tm : List (List T) := [[⟨[[[.ofNat 7216778,.negSucc 1294980],[.negSucc 272312,.ofNat 0,.ofNat 1925499],[.negSucc 20102897,.ofNat 0,.ofNat 0,.ofNat 2571975],[.negSucc 3249045],[.ofNat 15752755],[.negSucc 8750179],[.ofNat 2888392]],[[.negSucc 28803784,.negSucc 7701995,.ofNat 1925499],[.ofNat 103372142,.negSucc 90636902,.negSucc 27699043,.ofNat 2571975],[.ofNat 123073857,.negSucc 63569920,.ofNat 1925499,.negSucc 19746289],[.negSucc 191923586,.ofNat 73683824],[.ofNat 210496584,.negSucc 114496950],[.negSucc 147564672,.ofNat 98855665],[.ofNat 47072048,.negSucc 36661293],[.negSucc 11533013,.ofNat 10099095]],[[.ofNat 193329098,.ofNat 30863700,.negSucc 15431849,.ofNat 2571975],[.negSucc 570710462,.ofNat 557747463,.ofNat 120403239,.negSucc 19746289],[.ofNat 804955479,.negSucc 875284358,.ofNat 198750218,.ofNat 82003128],[.negSucc 848532770,.ofNat 1070855307,.negSucc 328123024],[.ofNat 502078229,.negSucc 758463578,.ofNat 251171723],[.negSucc 250315341,.ofNat 479972860,.negSucc 186407013],[.ofNat 68084431,.negSucc 219971414,.ofNat 106945460],[.ofNat 58239300,.negSucc 11167251,.negSucc 15538833],[.negSucc 20343439,.ofNat 8810426,.ofNat 2846941]],[[.negSucc 626865435],[.ofNat 1479258245,.negSucc 1436919127],[.negSucc 2477014338,.ofNat 3144717767,.negSucc 932066824],[.ofNat 3334541825,.negSucc 4545854027,.ofNat 1941503079,.negSucc 243980348],[.negSucc 3377804152,.ofNat 4641691399,.negSucc 1970928218,.ofNat 242733030],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.ofNat 837543551],[.negSucc 2367496995,.ofNat 1539907889],[.ofNat 3255645833,.negSucc 4243656882,.ofNat 1238466899],[.negSucc 3377804152,.ofNat 4641691399,.negSucc 1970928218,.ofNat 242733030],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.negSucc 486900687],[.ofNat 2613931139,.negSucc 1369818626],[.negSucc 3341298371,.ofNat 3839286460,.negSucc 1038861393],[.ofNat 3030437009,.negSucc 4338678830,.ofNat 1951969357,.negSucc 265642028],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[.ofNat 101300486],[.negSucc 1460702063,.ofNat 759470682],[.ofNat 2816532111,.negSucc 2901759702,.ofNat 713502458],[.negSucc 2087567499,.ofNat 3058849253,.negSucc 1421388547,.ofNat 203240450],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[.ofNat 303901458,.negSucc 162122448],[.negSucc 1460702063,.ofNat 1518941364,.negSucc 382527153],[.ofNat 1141445009,.negSucc 1694063524,.ofNat 796766289,.negSucc 114495647],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[],[.ofNat 303901458,.negSucc 324244897,.ofNat 83263831],[.negSucc 486900687,.ofNat 759470682,.negSucc 382527153,.ofNat 61164720],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]],[[],[],[],[.ofNat 101300486,.negSucc 162122448,.ofNat 83263831,.negSucc 13402814]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 55]],[[.ofNat 56],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.ofNat 2],[.negSucc 31]]],0,1,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,4,4,1⟩,⟨2,0,1,32,32,2⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,2⟩,⟨3,1,1,1,1,2⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,2⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,2⟩,⟨7,3,1,1,1,2⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,16⟩,⟨7,7,1,2,2,32⟩]
theorem um0 : Upto Lm tm lm 5 :=
  Upto.step Upto.zero (n := 5) (by decide +kernel)
theorem um1 : Upto Lm tm lm 36 :=
  Upto.step um0 (n := 31) (by decide +kernel)
def Lr : Lay := ⟨127,1,4,61⟩
def tr : List (List T) := [[⟨[[[.ofNat 11787128,.negSucc 1294980]],[[.negSucc 73011561,.ofNat 0,.ofNat 3850998]],[[.ofNat 720610686,.negSucc 302197144,.negSucc 27699043,.ofNat 7715925]],[[.negSucc 2580473305,.ofNat 1604809878,.negSucc 3850997,.negSucc 39492579]],[[.ofNat 4829432449,.negSucc 4310757383,.ofNat 730735224,.ofNat 66571278]],[[.negSucc 5428865871,.ofNat 6159631556,.negSucc 1860282651,.ofNat 78985160]],[[.ofNat 4896821157,.negSucc 6849093134,.ofNat 2984665473,.negSucc 384838829]],[[.negSucc 2921404127,.ofNat 4556824092,.negSucc 2295162923,.ofNat 366988320]],[[.ofNat 709103402,.negSucc 1134857142,.ofNat 582846817,.negSucc 93819704]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,1,1,32⟩]
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def Ls : Lay := ⟨129,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 2646428,.negSucc 1294980]],[[.ofNat 14859366,.negSucc 15403991,.ofNat 3850998]],[[.negSucc 196281113,.ofNat 187830663,.negSucc 58562743,.ofNat 7715925]],[[.ofNat 541275522,.negSucc 585646809,.ofNat 233104482,.negSucc 39492579]],[[.negSucc 1352262,.ofNat 65040984,.negSucc 160711211,.ofNat 66571278]],[[.negSucc 2390983143,.ofNat 3099414324,.negSucc 1126306011,.ofNat 78985160]],[[.ofNat 4248331361,.negSucc 6182982486,.ofNat 2823831693,.negSucc 384838829]],[[.negSucc 2921404127,.ofNat 4556824092,.negSucc 2295162923,.ofNat 366988320]],[[.ofNat 709103402,.negSucc 1134857142,.ofNat 582846817,.negSucc 93819704]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,4,1,64⟩,⟨6,0,1,1,1,128⟩,⟨7,0,1,2,1,64⟩]
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 2571975000]],[[.negSucc 17820790999]],[[.negSucc 6939448999]],[[.ofNat 189795936784]],[[.negSucc 235754677999]],[[.negSucc 76565362999]],[[.ofNat 250189360000]],[[.negSucc 77421508999]],[[.negSucc 66731733999]],[[.ofNat 48792440000]],[[.negSucc 9039052999]]],10,0,0,0⟩
theorem cert : FarCert v 56 58 (nearX 2) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 8) (by decide +kernel) up7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 8) (by decide +kernel) um1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 8) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 8) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨117,1,1,76⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert56
