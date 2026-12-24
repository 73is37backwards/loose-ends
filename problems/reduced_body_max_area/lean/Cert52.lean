module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert50

@[expose] public section

/-! Generated certificate: largest gap `g` with `52 ≤ 32 cot (g / 2) ≤ 54`. -/

namespace ReducedBody.Cert52
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 38208919,.ofNat 2728021,.negSucc 26797046,.ofNat 17266697,.negSucc 2532862,.ofNat 34376],[.negSucc 774607,.negSucc 11398905,.ofNat 29426056,.negSucc 7362760,.negSucc 18577860,.ofNat 5675369,.ofNat 0],[.ofNat 8746475,.negSucc 32468823,.ofNat 22762279,.ofNat 21077029,.negSucc 8687029,.ofNat 0,.ofNat 0],[.ofNat 6513067,.negSucc 28413125,.ofNat 7581037,.ofNat 385006,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1912202⟩
def Lp : Lay := ⟨186,9,4,68⟩
def tp : List (List T) := [[⟨[[[.ofNat 7704283,.negSucc 3049795],[.negSucc 12112497,.ofNat 34985900,.negSucc 8746474],[.negSucc 43100457,.negSucc 78156803,.ofNat 39078402,.negSucc 6513066],[.ofNat 75804863],[.ofNat 29540990],[.negSucc 14713028]],[[.ofNat 75590,.ofNat 0,.negSucc 8746474],[.ofNat 100388963,.negSucc 93779858,.ofNat 85562457,.negSucc 6513066],[.negSucc 117865838,.ofNat 208924859,.negSucc 179225230,.ofNat 28413126],[.negSucc 256073991,.ofNat 75914097],[.ofNat 212701560,.negSucc 113922249],[.ofNat 88622970,.negSucc 37988807],[.negSucc 44139086,.ofNat 24204447]],[[.negSucc 23326747,.ofNat 0,.ofNat 0,.negSucc 6513066],[.ofNat 86446933,.negSucc 40983536,.negSucc 8746474,.ofNat 28413126],[.ofNat 173035413,.negSucc 219906988,.ofNat 137077783,.negSucc 27120237],[.ofNat 281321766,.negSucc 447959355,.ofNat 214907741],[.negSucc 196992011,.ofNat 113839386,.negSucc 55340188],[.ofNat 183275502,.negSucc 203640052,.ofNat 88317561],[.ofNat 88622970,.negSucc 75977615,.negSucc 1666081],[.negSucc 44139086,.ofNat 48408894,.negSucc 9842047]],[[.ofNat 4253089],[.negSucc 123126735,.ofNat 30346917],[.negSucc 205388525,.ofNat 355370612,.negSucc 123739734],[.negSucc 120629648,.ofNat 156034415,.negSucc 127467888,.ofNat 42282312],[.ofNat 206148904,.negSucc 370658605,.ofNat 303225302,.negSucc 84084359],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[.ofNat 7547342],[.ofNat 125409496,.negSucc 57621253],[.ofNat 37478126,.negSucc 191829485,.ofNat 74710657],[.ofNat 206148904,.negSucc 370658605,.ofNat 303225302,.negSucc 84084359],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[.negSucc 2592278],[.negSucc 69996589,.ofNat 46319308],[.negSucc 53609699,.ofNat 184378311,.negSucc 77541122],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[.ofNat 13310509,.negSucc 10543672],[.ofNat 12645354,.negSucc 82641943,.ofNat 43820140],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[],[.ofNat 4269807,.ofNat 9040702,.negSucc 7532011],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[],[],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 51]],[[.ofNat 52],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.negSucc 22]],[[.ofNat 16]]],1,0,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lp : List Tile := [⟨0,0,4,8,32,8⟩,⟨1,0,1,8,8,16⟩,⟨1,1,1,4,4,4⟩,⟨2,0,2,8,16,16⟩,⟨2,1,1,4,4,16⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,4,4,16⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,4,4,32⟩,⟨4,1,1,8,8,8⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,16⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,2,8,16,16⟩,⟨5,2,1,1,1,16⟩,⟨5,3,1,2,2,16⟩,⟨5,4,1,1,1,16⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,16⟩,⟨6,3,1,2,2,16⟩,⟨6,4,1,1,1,16⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩]
theorem up0 : Upto Lp tp lp 1 :=
  Upto.step Upto.zero (n := 1) (by decide +kernel)
theorem up1 : Upto Lp tp lp 2 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 3 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 4 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 6 :=
  Upto.step up3 (n := 2) (by decide +kernel)
theorem up5 : Upto Lp tp lp 7 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 8 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 15 :=
  Upto.step up6 (n := 7) (by decide +kernel)
theorem up8 : Upto Lp tp lp 20 :=
  Upto.step up7 (n := 5) (by decide +kernel)
theorem up9 : Upto Lp tp lp 21 :=
  Upto.step up8 (n := 1) (by decide +kernel)
theorem up10 : Upto Lp tp lp 23 :=
  Upto.step up9 (n := 2) (by decide +kernel)
theorem up11 : Upto Lp tp lp 33 :=
  Upto.step up10 (n := 10) (by decide +kernel)
def Lm : Lay := ⟨184,9,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 7704283,.negSucc 3049795],[.ofNat 75590,.ofNat 0,.negSucc 8746474],[.negSucc 23326747,.ofNat 0,.ofNat 0,.negSucc 6513066],[.ofNat 4253089],[.ofNat 7547342],[.negSucc 2592278]],[[.negSucc 12112497,.ofNat 34985900,.negSucc 8746474],[.ofNat 100388963,.negSucc 93779858,.ofNat 85562457,.negSucc 6513066],[.ofNat 86446933,.negSucc 40983536,.negSucc 8746474,.ofNat 28413126],[.negSucc 123126735,.ofNat 30346917],[.ofNat 125409496,.negSucc 57621253],[.negSucc 69996589,.ofNat 46319308],[.ofNat 13310509,.negSucc 10543672]],[[.negSucc 43100457,.negSucc 78156803,.ofNat 39078402,.negSucc 6513066],[.negSucc 117865838,.ofNat 208924859,.negSucc 179225230,.ofNat 28413126],[.ofNat 173035413,.negSucc 219906988,.ofNat 137077783,.negSucc 27120237],[.negSucc 205388525,.ofNat 355370612,.negSucc 123739734],[.ofNat 37478126,.negSucc 191829485,.ofNat 74710657],[.negSucc 53609699,.ofNat 184378311,.negSucc 77541122],[.ofNat 12645354,.negSucc 82641943,.ofNat 43820140],[.ofNat 4269807,.ofNat 9040702,.negSucc 7532011]],[[.ofNat 75804863],[.negSucc 256073991,.ofNat 75914097],[.ofNat 281321766,.negSucc 447959355,.ofNat 214907741],[.negSucc 120629648,.ofNat 156034415,.negSucc 127467888,.ofNat 42282312],[.ofNat 206148904,.negSucc 370658605,.ofNat 303225302,.negSucc 84084359],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[.ofNat 29540990],[.ofNat 212701560,.negSucc 113922249],[.negSucc 196992011,.ofNat 113839386,.negSucc 55340188],[.ofNat 206148904,.negSucc 370658605,.ofNat 303225302,.negSucc 84084359],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[.negSucc 14713028],[.ofNat 88622970,.negSucc 37988807],[.ofNat 183275502,.negSucc 203640052,.ofNat 88317561],[.negSucc 6582023,.negSucc 63518,.negSucc 57006270,.ofNat 29256178],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[.negSucc 44139086,.ofNat 24204447],[.ofNat 88622970,.negSucc 75977615,.negSucc 1666081],[.ofNat 31665776,.negSucc 65513355,.ofNat 78475513,.negSucc 27258107],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[],[.negSucc 44139086,.ofNat 48408894,.negSucc 9842047],[.ofNat 29540990,.negSucc 37988807,.negSucc 1666081,.ofNat 7581037],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]],[[],[],[],[.negSucc 14713028,.ofNat 24204447,.negSucc 9842047,.ofNat 385006]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 51]],[[.ofNat 52],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩],
  [⟨[[[.ofNat 1],[.negSucc 31]]],0,1,0,0⟩,⟨[[[.negSucc 0],[.negSucc 1]],[[.ofNat 2],[.negSucc 0]]],1,1,0,0⟩]]
def lm : List Tile := [⟨0,0,1,32,32,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,4,4,1⟩,⟨2,0,1,32,32,2⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,4⟩,⟨3,0,1,1,1,2⟩,⟨3,1,1,1,1,2⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,8⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,2⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩]
theorem um0 : Upto Lm tm lm 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem um1 : Upto Lm tm lm 9 :=
  Upto.step um0 (n := 6) (by decide +kernel)
theorem um2 : Upto Lm tm lm 28 :=
  Upto.step um1 (n := 19) (by decide +kernel)
def Lr : Lay := ⟨82,1,4,33⟩
def tr : List (List T) := [[⟨[[[.ofNat 9253499,.negSucc 3049795]],[[.ofNat 45746804,.ofNat 0,.negSucc 17492949]],[[.negSucc 209252618,.ofNat 42195029,.ofNat 85562457,.negSucc 19539200]],[[.ofNat 348966256,.negSucc 334037105,.ofNat 17492950,.ofNat 56826252]],[[.negSucc 137910031,.ofNat 227742291,.negSucc 157690156,.ofNat 11958164]],[[.ofNat 214941278,.negSucc 455688999,.ofNat 412322532,.negSucc 113652503]],[[.ofNat 147704950,.negSucc 189944039,.negSucc 8330409,.ofNat 37905185]],[[.negSucc 88278173,.ofNat 145226682,.negSucc 59052287,.ofNat 2310036]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def Ls : Lay := ⟨100,1,4,47⟩
def ts : List (List T) := [[⟨[[[.ofNat 6155067,.negSucc 3049795]],[[.negSucc 69820619,.ofNat 69971800,.negSucc 17492949]],[[.ofNat 246359001,.negSucc 373869170,.ofNat 163719261,.negSucc 19539200]],[[.negSucc 203540531,.ofNat 529976150,.negSucc 323464561,.ofNat 56826252]],[[.negSucc 289865263,.ofNat 214413635,.negSucc 66717712,.ofNat 11958164]],[[.ofNat 311759066,.negSucc 534425383,.ofNat 416942604,.negSucc 113652503]],[[.ofNat 147704950,.negSucc 189944039,.negSucc 8330409,.ofNat 37905185]],[[.negSucc 88278173,.ofNat 145226682,.negSucc 59052287,.ofNat 2310036]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,2,1,2⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,1,1,16⟩,⟨5,0,1,1,1,32⟩,⟨6,0,1,4,1,16⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 6513066999]],[[.ofNat 19666651000]],[[.negSucc 4067632999]],[[.ofNat 42760795784]],[[.negSucc 88712003999]],[[.ofNat 13321770000]],[[.ofNat 45374908000]],[[.negSucc 22942065999]],[[.ofNat 2532863000]],[[.negSucc 34375999]]],9,0,0,0⟩
theorem cert : FarCert v 52 54 (nearX 1) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 7) (by decide +kernel) up11 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 7) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 7) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 7) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨107,1,1,68⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert52
