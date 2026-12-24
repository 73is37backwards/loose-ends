module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert69

@[expose] public section

/-! Generated certificate: largest gap `g` with `70 ≤ 32 cot (g / 2) ≤ 71`. -/

namespace ReducedBody.Cert70
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 37416128,.negSucc 6987852,.ofNat 7870114,.negSucc 27893188,.ofNat 27771695,.negSucc 11596598,.ofNat 1803277],[.negSucc 843070,.ofNat 14364720,.negSucc 81784647,.ofNat 164650052,.negSucc 151241103,.ofNat 64991704,.negSucc 10691929,.ofNat 0],[.negSucc 6854385,.ofNat 59815492,.negSucc 159634405,.ofNat 184733506,.negSucc 93841127,.ofNat 17350595,.ofNat 0,.ofNat 0],[.negSucc 15126666,.ofNat 53317151,.negSucc 87910087,.ofNat 53273869,.negSucc 10232331,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1496061⟩
def Lp : Lay := ⟨186,10,4,66⟩
def tp : List (List T) := [[⟨[[[.ofNat 6010747,.negSucc 2149050],[.negSucc 789414,.negSucc 27417543,.ofNat 6854386],[.ofNat 43583585,.ofNat 181520004,.negSucc 90760001,.ofNat 15126667],[.negSucc 405494797],[.ofNat 451656393],[.negSucc 223703299],[.ofNat 40078134]],[[.ofNat 522481,.ofNat 0,.ofNat 6854386],[.ofNat 72668868,.negSucc 82775823,.negSucc 71641060,.ofNat 15126667],[.negSucc 36160922,.ofNat 4720453,.ofNat 326757292,.negSucc 53317150],[.ofNat 945447156,.negSucc 1031234012],[.negSucc 1440187693,.ofNat 1056365884],[.ofNat 1395047313,.negSucc 860528495],[.negSucc 671109899,.ofNat 412495567],[.ofNat 120234402,.negSucc 76090115]],[[.negSucc 29225708,.ofNat 0,.ofNat 0,.ofNat 15126667],[.ofNat 20029769,.ofNat 5988641,.ofNat 6854386,.negSucc 53317150],[.negSucc 22993266,.negSucc 11639411,.negSucc 88212404,.ofNat 133290089],[.negSucc 1524808570,.ofNat 2400253502,.negSucc 899688838],[.ofNat 1888838076,.negSucc 2922996521,.ofNat 1050170624],[.negSucc 1887594293,.ofNat 2525227335,.negSucc 826911328],[.ofNat 1475203581,.negSucc 1797147107,.ofNat 544558952],[.negSucc 671109899,.ofNat 824991134,.negSucc 253662734],[.ofNat 120234402,.negSucc 152180231,.ofNat 48047591]],[[.ofNat 30439608],[.negSucc 8247075,.negSucc 53038020],[.ofNat 235872801,.negSucc 184599717,.ofNat 59760187],[.ofNat 1963643829,.negSucc 3240736211,.ofNat 1742579812,.negSucc 319342596],[.negSucc 1915801252,.ofNat 3197171144,.negSucc 1726600167,.ofNat 319773060],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.negSucc 26645990],[.ofNat 19219174,.ofNat 42463748],[.negSucc 480466925,.ofNat 469349570,.negSucc 156904425],[.negSucc 1915801252,.ofNat 3197171144,.negSucc 1726600167,.ofNat 319773060],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.ofNat 12827846],[.ofNat 22675821,.negSucc 52192091],[.ofNat 414797280,.negSucc 407053468,.ofNat 132278005],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.negSucc 1770389],[.negSucc 35778571,.ofNat 37131055],[.negSucc 285863542,.ofNat 311686320,.negSucc 105689559],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[.ofNat 8064302,.negSucc 6687735],[.ofNat 153881234,.negSucc 189659805,.ofNat 65980479],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[],[.negSucc 31945829,.ofNat 40010132,.negSucc 13346400],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[],[],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 69]],[[.ofNat 70],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,8⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,4⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,4,4,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,2⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,8⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,4,4,32⟩,⟨8,4,1,1,1,32⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 17 :=
  Upto.step up1 (n := 6) (by decide +kernel)
theorem up3 : Upto Lp tp lp 45 :=
  Upto.step up2 (n := 28) (by decide +kernel)
def Lm : Lay := ⟨186,10,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 6010747,.negSucc 2149050],[.ofNat 522481,.ofNat 0,.ofNat 6854386],[.negSucc 29225708,.ofNat 0,.ofNat 0,.ofNat 15126667],[.ofNat 30439608],[.negSucc 26645990],[.ofNat 12827846],[.negSucc 1770389]],[[.negSucc 789414,.negSucc 27417543,.ofNat 6854386],[.ofNat 72668868,.negSucc 82775823,.negSucc 71641060,.ofNat 15126667],[.ofNat 20029769,.ofNat 5988641,.ofNat 6854386,.negSucc 53317150],[.negSucc 8247075,.negSucc 53038020],[.ofNat 19219174,.ofNat 42463748],[.ofNat 22675821,.negSucc 52192091],[.negSucc 35778571,.ofNat 37131055],[.ofNat 8064302,.negSucc 6687735]],[[.ofNat 43583585,.ofNat 181520004,.negSucc 90760001,.ofNat 15126667],[.negSucc 36160922,.ofNat 4720453,.ofNat 326757292,.negSucc 53317150],[.negSucc 22993266,.negSucc 11639411,.negSucc 88212404,.ofNat 133290089],[.ofNat 235872801,.negSucc 184599717,.ofNat 59760187],[.negSucc 480466925,.ofNat 469349570,.negSucc 156904425],[.ofNat 414797280,.negSucc 407053468,.ofNat 132278005],[.negSucc 285863542,.ofNat 311686320,.negSucc 105689559],[.ofNat 153881234,.negSucc 189659805,.ofNat 65980479],[.negSucc 31945829,.ofNat 40010132,.negSucc 13346400]],[[.negSucc 405494797],[.ofNat 945447156,.negSucc 1031234012],[.negSucc 1524808570,.ofNat 2400253502,.negSucc 899688838],[.ofNat 1963643829,.negSucc 3240736211,.ofNat 1742579812,.negSucc 319342596],[.negSucc 1915801252,.ofNat 3197171144,.negSucc 1726600167,.ofNat 319773060],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.ofNat 451656393],[.negSucc 1440187693,.ofNat 1056365884],[.ofNat 1888838076,.negSucc 2922996521,.ofNat 1050170624],[.negSucc 1915801252,.ofNat 3197171144,.negSucc 1726600167,.ofNat 319773060],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.negSucc 223703299],[.ofNat 1395047313,.negSucc 860528495],[.negSucc 1887594293,.ofNat 2525227335,.negSucc 826911328],[.ofNat 1639800502,.negSucc 2828381120,.ofNat 1594729576,.negSucc 309553926],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[.ofNat 40078134],[.negSucc 671109899,.ofNat 412495567],[.ofNat 1475203581,.negSucc 1797147107,.ofNat 544558952],[.negSucc 1076604697,.ofNat 1881357018,.negSucc 1080574063,.ofNat 213138758],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[.ofNat 120234402,.negSucc 76090115],[.negSucc 671109899,.ofNat 824991134,.negSucc 253662734],[.ofNat 571890795,.negSucc 1012708727,.ofNat 592606543,.negSucc 118607083],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[],[.ofNat 120234402,.negSucc 152180231,.ofNat 48047591],[.negSucc 223703299,.ofNat 412495567,.negSucc 253662734,.ofNat 53273869],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]],[[],[],[],[.ofNat 40078134,.negSucc 76090115,.ofNat 48047591,.negSucc 10232331]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 69]],[[.ofNat 70],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,2,2,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,2⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,4,4,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,2⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 17 :=
  Upto.step um0 (n := 6) (by decide +kernel)
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 28) (by decide +kernel)
def Lr : Lay := ⟨112,1,4,47⟩
def tr : List (List T) := [[⟨[[[.ofNat 7696889,.negSucc 2149050]],[[.negSucc 56413917,.ofNat 0,.ofNat 13708772]],[[.ofNat 568596516,.negSucc 317739689,.negSucc 71641060,.ofNat 45380001]],[[.negSucc 1678393109,.ofNat 1343887618,.negSucc 13708771,.negSucc 106634301]],[[.ofNat 2752072728,.negSucc 3093702038,.ofNat 764050249,.ofNat 42530087]],[[.negSucc 2964198991,.ofNat 4225463536,.negSucc 1785668905,.ofNat 213268604]],[[.ofNat 2538828903,.negSucc 4302642479,.ofNat 2386461623,.negSucc 449782771]],[[.negSucc 1342219799,.ofNat 2474973402,.negSucc 1521976409,.ofNat 319643214]],[[.ofNat 280546938,.negSucc 532630811,.ofNat 336333137,.negSucc 71626323]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,4⟩,⟨8,0,1,2,1,128⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨131,1,4,69⟩
def ts : List (List T) := [[⟨[[[.ofNat 4324605,.negSucc 2149050]],[[.ofNat 55880050,.negSucc 54835087,.ofNat 13708772]],[[.negSucc 418586015,.ofNat 523824254,.negSucc 253161064,.ofNat 45380001]],[[.ofNat 897088158,.negSucc 1212799253,.ofNat 626097040,.negSucc 106634301]],[[.negSucc 385680791,.ofNat 494008121,.negSucc 290870806,.ofNat 42530087]],[[.negSucc 1314216723,.ofNat 2196161656,.negSucc 1146382477,.ofNat 213268604]],[[.ofNat 2234468439,.negSucc 3918261751,.ofNat 2263673639,.negSucc 449782771]],[[.negSucc 1342219799,.ofNat 2474973402,.negSucc 1521976409,.ofNat 319643214]],[[.ofNat 280546938,.negSucc 532630811,.ofNat 336333137,.negSucc 71626323]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,8⟩,⟨2,0,1,8,1,32⟩,⟨3,0,1,2,1,8⟩,⟨4,0,1,4,1,64⟩,⟨5,0,1,8,1,32⟩,⟨6,0,1,16,1,64⟩,⟨7,0,1,2,1,128⟩,⟨8,0,1,1,1,32⟩]
theorem us0 : Upto Ls ts ls 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 2) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 15126667000]],[[.negSucc 46462764999]],[[.negSucc 1624642999]],[[.ofNat 146504991784]],[[.negSucc 130132653999]],[[.negSucc 63821070999]],[[.ofNat 126020395000]],[[.negSucc 37098514999]],[[.negSucc 17079764999]],[[.ofNat 11596599000]],[[.negSucc 1803276999]]],10,0,0,0⟩
theorem cert : FarCert v 70 71 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,78⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert70
