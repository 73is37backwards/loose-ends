module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert56

@[expose] public section

/-! Generated certificate: largest gap `g` with `58 ≤ 32 cot (g / 2) ≤ 59`. -/

namespace ReducedBody.Cert58
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 39304441,.negSucc 27094933,.ofNat 83820247,.negSucc 156533693,.ofNat 137847191,.negSucc 58552883,.ofNat 9818805],[.negSucc 2462891,.ofNat 36293823,.negSucc 197650963,.ofNat 417314763,.negSucc 409611779,.ofNat 189881480,.negSucc 34034766,.ofNat 0],[.negSucc 9177460,.ofNat 93968085,.negSucc 270242662,.ofNat 320643538,.negSucc 162463288,.ofNat 29171167,.ofNat 0,.ofNat 0],[.negSucc 2905775,.ofNat 11356507,.negSucc 32483970,.ofNat 15577946,.ofNat 902260,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1623380⟩
def Lp : Lay := ⟨207,10,4,79⟩
def tp : List (List T) := [[⟨[[[.ofNat 6533877,.negSucc 783867],[.negSucc 35856373,.negSucc 36709843,.ofNat 9177461],[.ofNat 355098864,.ofNat 34869312,.negSucc 17434655,.ofNat 2905776],[.negSucc 855447626],[.ofNat 900586480],[.negSucc 426475598],[.ofNat 72122479]],[[.ofNat 21428,.ofNat 0,.ofNat 9177461],[.ofNat 105732115,.negSucc 92818373,.negSucc 69130980,.ofNat 2905776],[.negSucc 945584380,.ofNat 873530427,.ofNat 77316503,.negSucc 11356506],[.ofNat 2035621696,.negSucc 1542655230],[.negSucc 2992818479,.ofNat 1553411506],[.ofNat 2773881919,.negSucc 1238021089],[.negSucc 1279426796,.ofNat 561541896],[.ofNat 216367437,.negSucc 89670320]],[[.negSucc 22768407,.ofNat 0,.ofNat 0,.ofNat 2905776],[.ofNat 144283479,.negSucc 71162140,.ofNat 9177461,.negSucc 11356506],[.ofNat 1528679203,.negSucc 1642266438,.ofNat 358116590,.ofNat 41201299],[.negSucc 3210517133,.ofNat 3646448216,.negSucc 826998955],[.ofNat 3908917135,.negSucc 4323331551,.ofNat 965340702],[.negSucc 3845769677,.ofNat 3668364908,.negSucc 722706437],[.ofNat 2918126877,.negSucc 2565712500,.ofNat 471024225],[.negSucc 1279426796,.ofNat 1123083792,.negSucc 209197126],[.ofNat 216367437,.negSucc 179340641,.ofNat 26464387]],[[.ofNat 1894913],[.negSucc 283492767,.ofNat 115791261],[.negSucc 1759347339,.ofNat 2069276200,.negSucc 597253195],[.ofNat 3987485660,.negSucc 4790454529,.ofNat 1622361411,.negSucc 105266980],[.negSucc 3918335895,.ofNat 4714883263,.negSucc 1549705393,.ofNat 80803359],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.ofNat 16394978],[.ofNat 344952596,.negSucc 177412301],[.ofNat 1455144487,.negSucc 1861227563,.ofNat 563511954],[.negSucc 3918335895,.ofNat 4714883263,.negSucc 1549705393,.ofNat 80803359],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.negSucc 15556746],[.negSucc 267433060,.ofNat 161237730],[.negSucc 1025241949,.ofNat 1427392312,.negSucc 467632043],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.ofNat 5857465],[.ofNat 129952279,.negSucc 88311259],[.ofNat 515567791,.negSucc 798300268,.ofNat 286947519],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[.negSucc 36456298,.ofNat 27014347],[.negSucc 156343004,.ofNat 286295284,.negSucc 115729450],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[],[.ofNat 37026795,.negSucc 73483093,.ofNat 31877947],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[],[],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 57]],[[.ofNat 58],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,8,8,8⟩,⟨1,1,1,8,8,16⟩,⟨2,0,1,8,8,16⟩,⟨2,1,1,8,8,16⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,8,8,16⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,16⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,32⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,16⟩,⟨5,4,1,2,2,32⟩,⟨5,5,1,2,2,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,16⟩,⟨6,3,1,1,1,16⟩,⟨6,4,1,2,2,32⟩,⟨6,5,1,1,1,16⟩,⟨6,6,1,1,1,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,2,8,16,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,32⟩,⟨7,6,1,2,2,32⟩,⟨7,7,1,2,2,32⟩]
theorem up0 : Upto Lp tp lp 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem up1 : Upto Lp tp lp 6 :=
  Upto.step up0 (n := 3) (by decide +kernel)
theorem up2 : Upto Lp tp lp 11 :=
  Upto.step up1 (n := 5) (by decide +kernel)
theorem up3 : Upto Lp tp lp 14 :=
  Upto.step up2 (n := 3) (by decide +kernel)
theorem up4 : Upto Lp tp lp 18 :=
  Upto.step up3 (n := 4) (by decide +kernel)
theorem up5 : Upto Lp tp lp 30 :=
  Upto.step up4 (n := 12) (by decide +kernel)
theorem up6 : Upto Lp tp lp 31 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 33 :=
  Upto.step up6 (n := 2) (by decide +kernel)
theorem up8 : Upto Lp tp lp 37 :=
  Upto.step up7 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨202,10,4,81⟩
def tm : List (List T) := [[⟨[[[.ofNat 6533877,.negSucc 783867],[.ofNat 21428,.ofNat 0,.ofNat 9177461],[.negSucc 22768407,.ofNat 0,.ofNat 0,.ofNat 2905776],[.ofNat 1894913],[.ofNat 16394978],[.negSucc 15556746],[.ofNat 5857465]],[[.negSucc 35856373,.negSucc 36709843,.ofNat 9177461],[.ofNat 105732115,.negSucc 92818373,.negSucc 69130980,.ofNat 2905776],[.ofNat 144283479,.negSucc 71162140,.ofNat 9177461,.negSucc 11356506],[.negSucc 283492767,.ofNat 115791261],[.ofNat 344952596,.negSucc 177412301],[.negSucc 267433060,.ofNat 161237730],[.ofNat 129952279,.negSucc 88311259],[.negSucc 36456298,.ofNat 27014347]],[[.ofNat 355098864,.ofNat 34869312,.negSucc 17434655,.ofNat 2905776],[.negSucc 945584380,.ofNat 873530427,.ofNat 77316503,.negSucc 11356506],[.ofNat 1528679203,.negSucc 1642266438,.ofNat 358116590,.ofNat 41201299],[.negSucc 1759347339,.ofNat 2069276200,.negSucc 597253195],[.ofNat 1455144487,.negSucc 1861227563,.ofNat 563511954],[.negSucc 1025241949,.ofNat 1427392312,.negSucc 467632043],[.ofNat 515567791,.negSucc 798300268,.ofNat 286947519],[.negSucc 156343004,.ofNat 286295284,.negSucc 115729450],[.ofNat 37026795,.negSucc 73483093,.ofNat 31877947]],[[.negSucc 855447626],[.ofNat 2035621696,.negSucc 1542655230],[.negSucc 3210517133,.ofNat 3646448216,.negSucc 826998955],[.ofNat 3987485660,.negSucc 4790454529,.ofNat 1622361411,.negSucc 105266980],[.negSucc 3918335895,.ofNat 4714883263,.negSucc 1549705393,.ofNat 80803359],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.ofNat 900586480],[.negSucc 2992818479,.ofNat 1553411506],[.ofNat 3908917135,.negSucc 4323331551,.ofNat 965340702],[.negSucc 3918335895,.ofNat 4714883263,.negSucc 1549705393,.ofNat 80803359],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.negSucc 426475598],[.ofNat 2773881919,.negSucc 1238021089],[.negSucc 3845769677,.ofNat 3668364908,.negSucc 722706437],[.ofNat 3296471949,.negSucc 4108367731,.ofNat 1436364927,.negSucc 97650908],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[.ofNat 72122479],[.negSucc 1279426796,.ofNat 561541896],[.ofNat 2918126877,.negSucc 2565712500,.ofNat 471024225],[.negSucc 2134874423,.ofNat 2676495298,.negSucc 931903564,.ofNat 58090345],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[.ofNat 216367437,.negSucc 89670320],[.negSucc 1279426796,.ofNat 1123083792,.negSucc 209197126],[.ofNat 1116953917,.negSucc 1417361731,.ofNat 497488612,.negSucc 29777190],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[],[.ofNat 216367437,.negSucc 179340641,.ofNat 26464387],[.negSucc 426475598,.ofNat 561541896,.negSucc 209197126,.ofNat 15577946],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]],[[],[],[],[.ofNat 72122479,.negSucc 89670320,.ofNat 26464387,.ofNat 902260]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 57]],[[.ofNat 58],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,8,8,2⟩,⟨2,0,1,32,32,1⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,8⟩,⟨3,1,1,1,1,8⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,2,2,8⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,16⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,4⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,2,2,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,16⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,4⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,16⟩,⟨7,7,1,2,2,32⟩]
theorem um0 : Upto Lm tm lm 36 :=
  Upto.step Upto.zero (n := 36) (by decide +kernel)
def Lr : Lay := ⟨124,1,4,61⟩
def tr : List (List T) := [[⟨[[[.ofNat 11459661,.negSucc 783867]],[[.negSucc 145132435,.ofNat 0,.ofNat 18354922]],[[.ofNat 1213603741,.negSucc 467122977,.negSucc 69130980,.ofNat 8717328]],[[.negSucc 3566922943,.ofNat 2093036710,.negSucc 18354921,.negSucc 22713013]],[[.ofNat 5637967616,.negSucc 4627965692,.ofNat 726151690,.ofNat 23766643]],[[.negSucc 5980644101,.ofNat 6213646024,.negSucc 1635642989,.ofNat 45426028]],[[.ofNat 5007789753,.negSucc 6190105449,.ofNat 2169870416,.negSucc 161517594]],[[.negSucc 2558853593,.ofNat 3369251376,.negSucc 1255182761,.ofNat 93467676]],[[.ofNat 504857353,.negSucc 627692246,.ofNat 185250709,.ofNat 6315820]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,8,1,64⟩,⟨7,0,1,1,1,64⟩]
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def Ls : Lay := ⟨130,1,4,68⟩
def ts : List (List T) := [[⟨[[[.ofNat 1608093,.negSucc 783867]],[[.ofNat 73462544,.negSucc 73419687,.ofNat 18354922]],[[.negSucc 363614106,.ofNat 354360326,.negSucc 104000292,.ofNat 8717328]],[[.ofNat 400555496,.negSucc 341460761,.ofNat 117923162,.negSucc 22713013]],[[.ofNat 1044564540,.negSucc 1283202084,.ofNat 336344038,.ofNat 23766643]],[[.negSucc 3734476517,.ofNat 4540069008,.negSucc 1448707637,.ofNat 45426028]],[[.ofNat 4649108469,.negSucc 5978390353,.ofNat 2180697536,.negSucc 161517594]],[[.negSucc 2558853593,.ofNat 3369251376,.negSucc 1255182761,.ofNat 93467676]],[[.ofNat 504857353,.negSucc 627692246,.ofNat 185250709,.ofNat 6315820]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,16,1,64⟩,⟨6,0,1,1,1,64⟩,⟨7,0,1,2,1,64⟩]
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 2905776000]],[[.negSucc 2179045999]],[[.negSucc 89328893999]],[[.ofNat 272880068784]],[[.negSucc 163199274999]],[[.negSucc 227756539999]],[[.ofNat 296620366000]],[[.negSucc 33347785999]],[[.negSucc 103812423999]],[[.ofNat 58552884000]],[[.negSucc 9818804999]]],10,0,0,0⟩
theorem cert : FarCert v 58 59 (fun _ => []) where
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
    · exact hjb_of (n := 8) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,77⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert58
