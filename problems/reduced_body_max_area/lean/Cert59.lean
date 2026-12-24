module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert58

@[expose] public section

/-! Generated certificate: largest gap `g` with `59 ≤ 32 cot (g / 2) ≤ 60`. -/

namespace ReducedBody.Cert59
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 39298216,.negSucc 25902689,.ofNat 77852224,.negSucc 144677199,.ofNat 126331016,.negSucc 53007913,.ofNat 8747193],[.negSucc 2326210,.ofNat 35230143,.negSucc 192956830,.ofNat 408175307,.negSucc 401712955,.ofNat 186748632,.negSucc 33505535,.ofNat 0],[.negSucc 9268718,.ofNat 99432114,.negSucc 294685303,.ofNat 363731540,.negSucc 195021850,.ofNat 37816304,.ofNat 0,.ofNat 0],[.negSucc 7824245,.ofNat 38001958,.negSucc 84661707,.ofNat 58662485,.negSucc 11509579,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1683247⟩
def Lp : Lay := ⟨189,10,4,70⟩
def tp : List (List T) := [[⟨[[[.ofNat 6784067,.negSucc 1040282],[.negSucc 33326675,.negSucc 37074875,.ofNat 9268719],[.ofNat 315471447,.ofNat 93890952,.negSucc 46945475,.ofNat 7824246],[.negSucc 885539768],[.ofNat 976437220],[.negSucc 493440881],[.ofNat 91578613]],[[.ofNat 58734,.ofNat 0,.ofNat 9268719],[.ofNat 103747430,.negSucc 92447475,.negSucc 89350419,.ofNat 7824246],[.negSucc 755653884,.ofNat 672220998,.ofNat 237280467,.negSucc 38001957],[.ofNat 2110633465,.negSucc 1798454956],[.negSucc 3150060188,.ofNat 1864331578],[.ofNat 3020890273,.negSucc 1526828043],[.negSucc 1480322645,.ofNat 752779789],[.ofNat 274735839,.negSucc 143666883]],[[.negSucc 23496738,.ofNat 0,.ofNat 0,.ofNat 7824246],[.ofNat 107984407,.negSucc 50496721,.ofNat 9268719,.negSucc 38001957],[.ofNat 1105595166,.negSucc 1174235115,.ofNat 205869180,.ofNat 108134446],[.negSucc 3361264844,.ofNat 4194970318,.negSucc 1197660380],[.ofNat 4155086518,.negSucc 5123737957,.ofNat 1430683224],[.negSucc 4136941952,.ofNat 4481442945,.negSucc 1150709789],[.ofNat 3204047499,.negSucc 3197322971,.ofNat 762406752],[.negSucc 1480322645,.ofNat 1505559578,.negSucc 371009305],[.ofNat 274735839,.negSucc 287333767,.ofNat 72345044]],[[.ofNat 6814761],[.negSucc 175201642,.ofNat 54199659],[.negSucc 1149665090,.ofNat 1363157414,.negSucc 389661974],[.ofNat 4233631871,.negSucc 5611833323,.ofNat 2327764024,.negSucc 288967441],[.negSucc 4207343504,.ofNat 5646762315,.negSucc 2348370170,.ofNat 289993329],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.ofNat 3687892],[.ofNat 206819719,.negSucc 94497041],[.ofNat 761555628,.negSucc 1007196437,.ofNat 298739772],[.negSucc 4207343504,.ofNat 5646762315,.negSucc 2348370170,.ofNat 289993329],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.negSucc 2618647],[.negSucc 146114606,.ofNat 79363332],[.negSucc 429801150,.ofNat 658691189,.negSucc 218748221],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.ofNat 1548381],[.ofNat 46759286,.negSucc 27307614],[.ofNat 148345003,.negSucc 298961179,.ofNat 116321544],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[.negSucc 10551520,.ofNat 7598332],[.ofNat 25236932,.ofNat 21522354,.negSucc 19034395],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[],[.negSucc 12597928,.ofNat 2046408,.ofNat 3287564],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[],[],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 58]],[[.ofNat 59],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,2⟩,⟨1,0,1,8,8,8⟩,⟨1,1,1,8,8,16⟩,⟨2,0,1,8,8,16⟩,⟨2,1,1,8,8,16⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,32⟩,⟨5,2,1,1,1,1⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,16⟩,⟨5,5,1,1,1,16⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,8⟩,⟨6,3,1,1,1,16⟩,⟨6,4,1,1,1,32⟩,⟨6,5,1,1,1,16⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,8,8,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,1,1,32⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,2,2,32⟩,⟨7,7,1,4,4,32⟩]
theorem up0 : Upto Lp tp lp 3 :=
  Upto.step Upto.zero (n := 3) (by decide +kernel)
theorem up1 : Upto Lp tp lp 6 :=
  Upto.step up0 (n := 3) (by decide +kernel)
theorem up2 : Upto Lp tp lp 7 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 11 :=
  Upto.step up2 (n := 4) (by decide +kernel)
theorem up4 : Upto Lp tp lp 16 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 19 :=
  Upto.step up4 (n := 3) (by decide +kernel)
theorem up6 : Upto Lp tp lp 35 :=
  Upto.step up5 (n := 16) (by decide +kernel)
theorem up7 : Upto Lp tp lp 36 :=
  Upto.step up6 (n := 1) (by decide +kernel)
def Lm : Lay := ⟨202,10,4,81⟩
def tm : List (List T) := [[⟨[[[.ofNat 6784067,.negSucc 1040282],[.ofNat 58734,.ofNat 0,.ofNat 9268719],[.negSucc 23496738,.ofNat 0,.ofNat 0,.ofNat 7824246],[.ofNat 6814761],[.ofNat 3687892],[.negSucc 2618647],[.ofNat 1548381]],[[.negSucc 33326675,.negSucc 37074875,.ofNat 9268719],[.ofNat 103747430,.negSucc 92447475,.negSucc 89350419,.ofNat 7824246],[.ofNat 107984407,.negSucc 50496721,.ofNat 9268719,.negSucc 38001957],[.negSucc 175201642,.ofNat 54199659],[.ofNat 206819719,.negSucc 94497041],[.negSucc 146114606,.ofNat 79363332],[.ofNat 46759286,.negSucc 27307614],[.negSucc 10551520,.ofNat 7598332]],[[.ofNat 315471447,.ofNat 93890952,.negSucc 46945475,.ofNat 7824246],[.negSucc 755653884,.ofNat 672220998,.ofNat 237280467,.negSucc 38001957],[.ofNat 1105595166,.negSucc 1174235115,.ofNat 205869180,.ofNat 108134446],[.negSucc 1149665090,.ofNat 1363157414,.negSucc 389661974],[.ofNat 761555628,.negSucc 1007196437,.ofNat 298739772],[.negSucc 429801150,.ofNat 658691189,.negSucc 218748221],[.ofNat 148345003,.negSucc 298961179,.ofNat 116321544],[.ofNat 25236932,.ofNat 21522354,.negSucc 19034395],[.negSucc 12597928,.ofNat 2046408,.ofNat 3287564]],[[.negSucc 885539768],[.ofNat 2110633465,.negSucc 1798454956],[.negSucc 3361264844,.ofNat 4194970318,.negSucc 1197660380],[.ofNat 4233631871,.negSucc 5611833323,.ofNat 2327764024,.negSucc 288967441],[.negSucc 4207343504,.ofNat 5646762315,.negSucc 2348370170,.ofNat 289993329],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.ofNat 976437220],[.negSucc 3150060188,.ofNat 1864331578],[.ofNat 4155086518,.negSucc 5123737957,.ofNat 1430683224],[.negSucc 4207343504,.ofNat 5646762315,.negSucc 2348370170,.ofNat 289993329],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.negSucc 493440881],[.ofNat 3020890273,.negSucc 1526828043],[.negSucc 4136941952,.ofNat 4481442945,.negSucc 1150709789],[.ofNat 3582112914,.negSucc 4995777928,.ofNat 2193089976,.negSucc 296338109],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[.ofNat 91578613],[.negSucc 1480322645,.ofNat 752779789],[.ofNat 3204047499,.negSucc 3197322971,.ofNat 762406752],[.negSucc 2365862414,.ofNat 3369891156,.negSucc 1521719095,.ofNat 213989413],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[.ofNat 274735839,.negSucc 143666883],[.negSucc 1480322645,.ofNat 1505559578,.negSucc 371009305],[.ofNat 1251173059,.negSucc 1814161811,.ofNat 834751796,.negSucc 119190447],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[],[.ofNat 274735839,.negSucc 287333767,.ofNat 72345044],[.negSucc 493440881,.ofNat 752779789,.negSucc 371009305,.ofNat 58662485],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]],[[],[],[],[.ofNat 91578613,.negSucc 143666883,.ofNat 72345044,.negSucc 11509579]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 58]],[[.ofNat 59],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,2⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,8,8,2⟩,⟨2,0,1,32,32,1⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,4⟩,⟨3,1,1,1,1,4⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,8⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,2,2,4⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,16⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,2⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,2⟩,⟨7,3,1,1,1,2⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,4,4,16⟩]
theorem um0 : Upto Lm tm lm 36 :=
  Upto.step Upto.zero (n := 36) (by decide +kernel)
def Lr : Lay := ⟨101,1,4,38⟩
def tr : List (List T) := [[⟨[[[.ofNat 11436489,.negSucc 1040282]],[[.negSucc 140803103,.ofNat 0,.ofNat 18537438]],[[.ofNat 1212741598,.negSucc 488095365,.negSucc 89350419,.ofNat 23472738]],[[.negSucc 3682962179,.ofNat 2330638740,.negSucc 18537437,.negSucc 76003915]],[[.ofNat 6016382345,.negSucc 5395364870,.ofNat 986431220,.ofNat 61188970]],[[.negSucc 6502804367,.ofNat 7457326312,.negSucc 2376783323,.ofNat 152007832]],[[.ofNat 5523236391,.negSucc 7634140219,.ofNat 3305618452,.negSucc 434818119]],[[.negSucc 2960645291,.ofNat 4516678734,.negSucc 2226055835,.ofNat 351974910]],[[.ofNat 641050291,.negSucc 1005668187,.ofNat 506415308,.negSucc 80567059]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,16⟩,⟨7,0,1,1,1,64⟩]
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def Ls : Lay := ⟨130,1,4,68⟩
def ts : List (List T) := [[⟨[[[.ofNat 2131645,.negSucc 1040282]],[[.ofNat 74267220,.negSucc 74149751,.ofNat 18537438]],[[.negSucc 448433589,.ofNat 495143450,.negSucc 183241371,.ofNat 23472738]],[[.ofNat 763244976,.negSucc 938890683,.ofNat 437486058,.negSucc 76003915]],[[.ofNat 483737705,.negSucc 453631558,.negSucc 29509275,.ofNat 61188970]],[[.negSucc 3491685211,.ofNat 4489251864,.negSucc 1672833503,.ofNat 152007832]],[[.ofNat 4948568855,.negSucc 7055379867,.ofNat 3167503492,.negSucc 434818119]],[[.negSucc 2960645291,.ofNat 4516678734,.negSucc 2226055835,.ofNat 351974910]],[[.ofNat 641050291,.negSucc 1005668187,.ofNat 506415308,.negSucc 80567059]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,2,1,2⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,2,1,16⟩,⟨5,0,1,16,1,64⟩,⟨6,0,1,1,1,32⟩,⟨7,0,1,2,1,64⟩]
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 7824246000]],[[.negSucc 28733238999]],[[.negSucc 42632132999]],[[.ofNat 255301850784]],[[.negSucc 198563344999]],[[.negSucc 187250765999]],[[.ofNat 286044428000]],[[.negSucc 42071431999]],[[.negSucc 92825479999]],[[.ofNat 53007914000]],[[.negSucc 8747192999]]],10,0,0,0⟩
theorem cert : FarCert v 59 60 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 8) (by decide +kernel) up7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 8) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 8) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 8) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,77⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert59
