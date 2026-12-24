module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert48

@[expose] public section

/-! Generated certificate: largest gap `g` with `50 ≤ 32 cot (g / 2) ≤ 52`. -/

namespace ReducedBody.Cert50
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 39108418,.ofNat 8906820,.negSucc 34844817,.negSucc 16379109,.ofNat 80205911,.negSucc 64230056,.ofNat 16876073],[.negSucc 302433,.negSucc 14414960,.ofNat 395276,.ofNat 179743780,.negSucc 381344926,.ofNat 291156459,.negSucc 79010441,.ofNat 0],[.ofNat 5484471,.ofNat 15326326,.negSucc 197040241,.ofNat 459651760,.negSucc 386502422,.ofNat 114375552,.ofNat 0,.ofNat 0],[.negSucc 3002709,.ofNat 32292994,.negSucc 140192845,.ofNat 149005272,.negSucc 50775876,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 2585173⟩
def Lp : Lay := ⟨192,10,4,69⟩
def tp : List (List T) := [[⟨[[[.ofNat 10421898,.negSucc 4867911],[.ofNat 6868368,.ofNat 21937884,.negSucc 5484470],[.negSucc 40932737,.ofNat 36032520,.negSucc 18016259,.ofNat 3002710],[.negSucc 425456125],[.ofNat 1061395444],[.negSucc 890894210],[.ofNat 261037944]],[[.negSucc 23669,.ofNat 0,.negSucc 5484470],[.ofNat 32773904,.negSucc 60277669,.ofNat 9219976,.ofNat 3002710],[.negSucc 102631301,.ofNat 279741299,.ofNat 188273493,.negSucc 32292993],[.ofNat 1010662270,.negSucc 1760492490],[.negSucc 2167262588,.ofNat 2181880367],[.ofNat 3445224276,.negSucc 2181316161],[.negSucc 2672682632,.ofNat 1511177121],[.ofNat 783113832,.negSucc 460089176]],[[.negSucc 22125925,.ofNat 0,.ofNat 0,.ofNat 3002710],[.ofNat 240353894,.negSucc 120903740,.negSucc 5484470,.negSucc 32292993],[.negSucc 41525163,.negSucc 173370206,.ofNat 94484022,.ofNat 149200976],[.negSucc 2080843832,.ofNat 3472519053,.negSucc 1415872215],[.ofNat 3394491102,.negSucc 5702301143,.ofNat 2051498235],[.negSucc 3949051010,.ofNat 5874937855,.negSucc 1960955701],[.ofNat 3967300164,.negSucc 4822721500,.ofNat 1413636664],[.negSucc 2672682632,.ofNat 3022354242,.negSucc 833518238],[.ofNat 783113832,.negSucc 920178353,.ofNat 266703183]],[[.negSucc 1382577],[.negSucc 326897585,.ofNat 139419853],[.ofNat 236107433,.ofNat 143200849,.negSucc 134324655],[.ofNat 3472626732,.negSucc 5814148293,.ofNat 3013951877,.negSucc 480362544],[.negSucc 3920244758,.ofNat 6520257198,.negSucc 3376827917,.ofNat 543894798],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.ofNat 18319898],[.ofNat 289862103,.negSucc 152290292],[.negSucc 611168117,.ofNat 207582548,.ofNat 46512561],[.negSucc 3920244758,.ofNat 6520257198,.negSucc 3376827917,.ofNat 543894798],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.negSucc 10570748],[.negSucc 173161171,.ofNat 114793086],[.ofNat 726428437,.negSucc 422875260,.ofNat 20865526],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.ofNat 1465306],[.ofNat 37952895,.negSucc 34832570],[.negSucc 541966537,.ofNat 374322947,.negSucc 36830935],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[.ofNat 9569856,.negSucc 2586968],[.ofNat 349671609,.negSucc 311718713,.ofNat 60513393],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[],[.negSucc 137064521,.ofNat 146634378,.negSucc 37952078],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[],[],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 49]],[[.ofNat 50],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,16,16,4⟩,⟨1,0,1,8,8,4⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,4⟩,⟨2,1,1,2,2,16⟩,⟨2,2,1,1,1,8⟩,⟨3,0,1,4,4,8⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,8⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,4,4,8⟩,⟨4,1,1,4,4,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,16⟩,⟨5,2,1,1,1,16⟩,⟨5,3,1,1,1,16⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,8,8,32⟩,⟨6,2,1,8,8,32⟩,⟨6,3,1,1,1,16⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩]
theorem up0 : Upto Lp tp lp 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem up1 : Upto Lp tp lp 22 :=
  Upto.step up0 (n := 11) (by decide +kernel)
theorem up2 : Upto Lp tp lp 23 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 25 :=
  Upto.step up2 (n := 2) (by decide +kernel)
theorem up4 : Upto Lp tp lp 28 :=
  Upto.step up3 (n := 3) (by decide +kernel)
def Lm : Lay := ⟨180,10,4,67⟩
def tm : List (List T) := [[⟨[[[.ofNat 10421898,.negSucc 4867911],[.negSucc 23669,.ofNat 0,.negSucc 5484470],[.negSucc 22125925,.ofNat 0,.ofNat 0,.ofNat 3002710],[.negSucc 1382577],[.ofNat 18319898],[.negSucc 10570748],[.ofNat 1465306]],[[.ofNat 6868368,.ofNat 21937884,.negSucc 5484470],[.ofNat 32773904,.negSucc 60277669,.ofNat 9219976,.ofNat 3002710],[.ofNat 240353894,.negSucc 120903740,.negSucc 5484470,.negSucc 32292993],[.negSucc 326897585,.ofNat 139419853],[.ofNat 289862103,.negSucc 152290292],[.negSucc 173161171,.ofNat 114793086],[.ofNat 37952895,.negSucc 34832570],[.ofNat 9569856,.negSucc 2586968]],[[.negSucc 40932737,.ofNat 36032520,.negSucc 18016259,.ofNat 3002710],[.negSucc 102631301,.ofNat 279741299,.ofNat 188273493,.negSucc 32292993],[.negSucc 41525163,.negSucc 173370206,.ofNat 94484022,.ofNat 149200976],[.ofNat 236107433,.ofNat 143200849,.negSucc 134324655],[.negSucc 611168117,.ofNat 207582548,.ofNat 46512561],[.ofNat 726428437,.negSucc 422875260,.ofNat 20865526],[.negSucc 541966537,.ofNat 374322947,.negSucc 36830935],[.ofNat 349671609,.negSucc 311718713,.ofNat 60513393],[.negSucc 137064521,.ofNat 146634378,.negSucc 37952078]],[[.negSucc 425456125],[.ofNat 1010662270,.negSucc 1760492490],[.negSucc 2080843832,.ofNat 3472519053,.negSucc 1415872215],[.ofNat 3472626732,.negSucc 5814148293,.ofNat 3013951877,.negSucc 480362544],[.negSucc 3920244758,.ofNat 6520257198,.negSucc 3376827917,.ofNat 543894798],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.ofNat 1061395444],[.negSucc 2167262588,.ofNat 2181880367],[.ofNat 3394491102,.negSucc 5702301143,.ofNat 2051498235],[.negSucc 3920244758,.ofNat 6520257198,.negSucc 3376827917,.ofNat 543894798],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.negSucc 890894210],[.ofNat 3445224276,.negSucc 2181316161],[.negSucc 3949051010,.ofNat 5874937855,.negSucc 1960955701],[.ofNat 3950389106,.negSucc 6583213991,.ofNat 3465134899,.negSucc 575908878],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[.ofNat 261037944],[.negSucc 2672682632,.ofNat 1511177121],[.ofNat 3967300164,.negSucc 4822721500,.ofNat 1413636664],[.negSucc 3098138758,.ofNat 5204234609,.negSucc 2794473940,.ofNat 479308810],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[.ofNat 783113832,.negSucc 460089176],[.negSucc 2672682632,.ofNat 3022354242,.negSucc 833518238],[.ofNat 1844509276,.negSucc 3101494515,.ofNat 1680339847,.negSucc 292520476],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[],[.ofNat 783113832,.negSucc 920178353,.ofNat 266703183],[.negSucc 890894210,.ofNat 1511177121,.negSucc 833518238,.ofNat 149005272],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]],[[],[],[],[.ofNat 261037944,.negSucc 460089176,.ofNat 266703183,.negSucc 50775876]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 49]],[[.ofNat 50],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,16,16,1⟩,⟨1,0,1,2,2,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,2,2,2⟩,⟨2,1,1,1,1,4⟩,⟨2,2,1,1,1,8⟩,⟨3,0,1,1,1,2⟩,⟨3,1,1,1,1,8⟩,⟨3,2,1,1,1,8⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,2⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩]
theorem um0 : Upto Lm tm lm 28 :=
  Upto.step Upto.zero (n := 28) (by decide +kernel)
def Lr : Lay := ⟨124,1,4,58⟩
def tr : List (List T) := [[⟨[[[.ofNat 11026766,.negSucc 4867911]],[[.ofNat 57612504,.ofNat 0,.negSucc 10968941]],[[.ofNat 27402456,.negSucc 111847149,.ofNat 9219976,.ofNat 9008130]],[[.negSucc 1644211999,.ofNat 1290638686,.ofNat 10968942,.negSucc 64585987]],[[.ofNat 5256244046,.negSucc 5281477472,.ofNat 953233666,.ofNat 131184716]],[[.negSucc 7047189769,.ofNat 8727521468,.negSucc 2842713373,.ofNat 129171976]],[[.ofNat 7134242828,.negSucc 10906580809,.ofNat 5201261039,.negSucc 751740106]],[[.negSucc 5345365265,.ofNat 9067062726,.negSucc 5001109433,.ofNat 894031632]],[[.ofNat 1827265608,.negSucc 3220624238,.ofNat 1866922281,.negSucc 355431138]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,32⟩,⟨3,0,1,8,1,128⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def Ls : Lay := ⟨129,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 9817030,.negSucc 4867911]],[[.negSucc 43923107,.ofNat 43875768,.negSucc 10968941]],[[.negSucc 129659567,.ofNat 82828498,.negSucc 26812543,.ofNat 9008130]],[[.ofNat 1038600984,.negSucc 1060715105,.ofNat 398484870,.negSucc 64585987]],[[.negSucc 1628663893,.ofNat 1760364911,.negSucc 729080485,.ofNat 131184716]],[[.negSucc 1002481285,.ofNat 2059375556,.negSucc 1054650109,.ofNat 129171976]],[[.ofNat 5293886120,.negSucc 8772955345,.ofNat 4591950515,.negSucc 751740106]],[[.negSucc 5345365265,.ofNat 9067062726,.negSucc 5001109433,.ofNat 894031632]],[[.ofNat 1827265608,.negSucc 3220624238,.ofNat 1866922281,.negSucc 355431138]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,1,1,16⟩,⟨6,0,1,1,1,64⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 3002710000]],[[.negSucc 37777464999]],[[.ofNat 96784868000]],[[.ofNat 116959105784]],[[.negSucc 448379576999]],[[.ofNat 197851823000]],[[.ofNat 301814193000]],[[.negSucc 274777348999]],[[.negSucc 1195468999]],[[.ofNat 64230057000]],[[.negSucc 16876072999]]],10,0,0,0⟩
theorem cert : FarCert v 50 52 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 7) (by decide +kernel) up4 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 7) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 7) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 7) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨117,1,1,75⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert50
