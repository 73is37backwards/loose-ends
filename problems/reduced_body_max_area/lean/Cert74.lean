module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert73

@[expose] public section

/-! Generated certificate: largest gap `g` with `74 ≤ 32 cot (g / 2) ≤ 76`. -/

namespace ReducedBody.Cert74
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36311381,.ofNat 686792,.negSucc 16030585,.ofNat 6408134,.ofNat 2776506,.negSucc 2529401,.ofNat 493773],[.negSucc 152991,.ofNat 3800562,.negSucc 32800769,.ofNat 73848548,.negSucc 71829098,.ofNat 31949257,.negSucc 5365533,.ofNat 0],[.negSucc 5804252,.ofNat 44000959,.negSucc 114999161,.ofNat 135395644,.negSucc 70547713,.ofNat 13394755,.ofNat 0,.ofNat 0],[.negSucc 15367166,.ofNat 50086978,.negSucc 81372792,.ofNat 50792290,.negSucc 10615048,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1216679⟩
def Lp : Lay := ⟨213,10,4,81⟩
def tp : List (List T) := [[⟨[[[.ofNat 5037315,.negSucc 2280365],[.ofNat 14298989,.negSucc 23217011,.ofNat 5804253],[.negSucc 46799025,.ofNat 184406004,.negSucc 92203001,.ofNat 15367167],[.negSucc 232526553],[.ofNat 291374042],[.negSucc 155818662],[.ofNat 29869111]],[[.negSucc 1316898,.ofNat 0,.ofNat 5804253],[.ofNat 44129935,.negSucc 65156298,.negSucc 56548027,.ofNat 15367167],[.ofNat 164632213,.negSucc 154743873,.ofNat 306326121,.negSucc 50086977],[.ofNat 519788972,.negSucc 753642954],[.negSucc 853398324,.ofNat 779529361],[.ofNat 903991237,.negSucc 650738956],[.negSucc 467455988,.ofNat 325421555],[.ofNat 89607333,.negSucc 64000190]],[[.negSucc 20197563,.ofNat 0,.ofNat 0,.ofNat 15367167],[.ofNat 38787373,.negSucc 13696785,.ofNat 5804253,.negSucc 50086977],[.negSucc 341661570,.ofNat 292167233,.negSucc 135917414,.ofNat 127474294],[.negSucc 880152393,.ofNat 1718563109,.negSucc 759249028],[.ofNat 1132406167,.negSucc 2158024866,.ofNat 894370408],[.negSucc 1165035650,.ofNat 1884480277,.negSucc 711109263],[.ofNat 963729459,.negSucc 1365478104,.ofNat 469993827],[.negSucc 467455988,.ofNat 650843110,.negSucc 222924583],[.ofNat 89607333,.negSucc 128000381,.ofNat 45239902]],[[.ofNat 15344498],[.negSucc 3509347,.negSucc 36056542],[.ofNat 618044446,.negSucc 576245502,.ofNat 146548447],[.ofNat 1204858330,.negSucc 2394624269,.ofNat 1487643783,.negSucc 300834928],[.negSucc 1173953673,.ofNat 2353997151,.negSucc 1470358292,.ofNat 302637804],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.negSucc 15029741],[.negSucc 18985788,.ofNat 37341857],[.negSucc 804378694,.ofNat 824295169,.negSucc 237996403],[.negSucc 1173953673,.ofNat 2353997151,.negSucc 1470358292,.ofNat 302637804],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.ofNat 9664431],[.ofNat 63973441,.negSucc 55577360],[.ofNat 634878297,.negSucc 677765922,.ofNat 198920084],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.negSucc 2092054],[.negSucc 57468104,.ofNat 43230699],[.negSucc 390707680,.ofNat 460918183,.negSucc 145623518],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[.ofNat 14566177,.negSucc 10421170],[.ofNat 183387121,.negSucc 240855225,.ofNat 81829156],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[],[.negSucc 38393048,.ofNat 52959226,.negSucc 18450391],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[],[],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 73]],[[.ofNat 74],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,4⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,4⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,16,16,2⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,16,16,4⟩,⟨7,3,1,8,8,8⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,4,4,32⟩,⟨8,4,1,1,1,16⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,4,4,16,32⟩,⟨9,4,1,8,8,32⟩,⟨9,5,1,1,1,16⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,16⟩,⟨9,9,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem up1 : Upto Lp tp lp 23 :=
  Upto.step up0 (n := 12) (by decide +kernel)
theorem up2 : Upto Lp tp lp 32 :=
  Upto.step up1 (n := 9) (by decide +kernel)
theorem up3 : Upto Lp tp lp 48 :=
  Upto.step up2 (n := 16) (by decide +kernel)
theorem up4 : Upto Lp tp lp 49 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 50 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 51 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 52 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem up8 : Upto Lp tp lp 54 :=
  Upto.step up7 (n := 2) (by decide +kernel)
theorem up9 : Upto Lp tp lp 58 :=
  Upto.step up8 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨185,10,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 5037315,.negSucc 2280365],[.negSucc 1316898,.ofNat 0,.ofNat 5804253],[.negSucc 20197563,.ofNat 0,.ofNat 0,.ofNat 15367167],[.ofNat 15344498],[.negSucc 15029741],[.ofNat 9664431],[.negSucc 2092054]],[[.ofNat 14298989,.negSucc 23217011,.ofNat 5804253],[.ofNat 44129935,.negSucc 65156298,.negSucc 56548027,.ofNat 15367167],[.ofNat 38787373,.negSucc 13696785,.ofNat 5804253,.negSucc 50086977],[.negSucc 3509347,.negSucc 36056542],[.negSucc 18985788,.ofNat 37341857],[.ofNat 63973441,.negSucc 55577360],[.negSucc 57468104,.ofNat 43230699],[.ofNat 14566177,.negSucc 10421170]],[[.negSucc 46799025,.ofNat 184406004,.negSucc 92203001,.ofNat 15367167],[.ofNat 164632213,.negSucc 154743873,.ofNat 306326121,.negSucc 50086977],[.negSucc 341661570,.ofNat 292167233,.negSucc 135917414,.ofNat 127474294],[.ofNat 618044446,.negSucc 576245502,.ofNat 146548447],[.negSucc 804378694,.ofNat 824295169,.negSucc 237996403],[.ofNat 634878297,.negSucc 677765922,.ofNat 198920084],[.negSucc 390707680,.ofNat 460918183,.negSucc 145623518],[.ofNat 183387121,.negSucc 240855225,.ofNat 81829156],[.negSucc 38393048,.ofNat 52959226,.negSucc 18450391]],[[.negSucc 232526553],[.ofNat 519788972,.negSucc 753642954],[.negSucc 880152393,.ofNat 1718563109,.negSucc 759249028],[.ofNat 1204858330,.negSucc 2394624269,.ofNat 1487643783,.negSucc 300834928],[.negSucc 1173953673,.ofNat 2353997151,.negSucc 1470358292,.ofNat 302637804],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.ofNat 291374042],[.negSucc 853398324,.ofNat 779529361],[.ofNat 1132406167,.negSucc 2158024866,.ofNat 894370408],[.negSucc 1173953673,.ofNat 2353997151,.negSucc 1470358292,.ofNat 302637804],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.negSucc 155818662],[.ofNat 903991237,.negSucc 650738956],[.negSucc 1165035650,.ofNat 1884480277,.negSucc 711109263],[.ofNat 1039867769,.negSucc 2119121059,.ofNat 1364364235,.negSucc 291330692],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[.ofNat 29869111],[.negSucc 467455988,.ofNat 325421555],[.ofNat 963729459,.negSucc 1365478104,.ofNat 469993827],[.negSucc 699982542,.ofNat 1430372471,.negSucc 934033847,.ofNat 202463848],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[.ofNat 89607333,.negSucc 64000190],[.negSucc 467455988,.ofNat 650843110,.negSucc 222924583],[.ofNat 380981375,.negSucc 778739338,.ofNat 515233729,.negSucc 113217939],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[],[.ofNat 89607333,.negSucc 128000381,.ofNat 45239902],[.negSucc 155818662,.ofNat 325421555,.negSucc 222924583,.ofNat 50792290],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]],[[],[],[],[.ofNat 29869111,.negSucc 64000190,.ofNat 45239902,.negSucc 10615048]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 73]],[[.ofNat 74],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,2,2,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,4⟩,⟨3,1,1,8,8,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,16⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,4,4,8⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,4⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,4⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 17 :=
  Upto.step um0 (n := 6) (by decide +kernel)
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 38) (by decide +kernel)
def Lr : Lay := ⟨95,1,4,40⟩
def tr : List (List T) := [[⟨[[[.ofNat 5343299,.negSucc 2280365]],[[.negSucc 17836045,.ofNat 0,.ofNat 11608506]],[[.ofNat 300867093,.negSucc 236599402,.negSucc 56548027,.ofNat 46101501]],[[.negSucc 947942261,.ofNat 939033748,.negSucc 11608505,.negSucc 100173955]],[[.ofNat 1685285140,.negSucc 2260928864,.ofNat 649821403,.ofNat 35271292]],[[.negSucc 1865018193,.ofNat 3118117444,.negSucc 1506889551,.ofNat 200347912]],[[.ofNat 1665953987,.negSucc 3253694784,.ofNat 2033289821,.negSucc 417479013]],[[.negSucc 934911977,.ofNat 1952529330,.negSucc 1337547503,.ofNat 304753740]],[[.ofNat 209083777,.negSucc 448001336,.ofNat 316679314,.negSucc 74305342]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,4⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,16⟩]
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def Ls : Lay := ⟨128,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 4731331,.negSucc 2280365]],[[.ofNat 43800226,.negSucc 46434023,.ofNat 11608506]],[[.negSucc 366749662,.ofNat 484220277,.negSucc 240954031,.ofNat 46101501]],[[.ofNat 868488962,.negSucc 1183047019,.ofNat 589435230,.negSucc 100173955]],[[.negSucc 661669923,.ofNat 775183319,.negSucc 326652112,.ofNat 35271292]],[[.negSucc 563331973,.ofNat 1334720772,.negSucc 897382071,.ofNat 200347912]],[[.ofNat 1409953223,.negSucc 2891775568,.ofNat 1905909233,.negSucc 417479013]],[[.negSucc 934911977,.ofNat 1952529330,.negSucc 1337547503,.ofNat 304753740]],[[.ofNat 209083777,.negSucc 448001336,.ofNat 316679314,.negSucc 74305342]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,2,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,4,1,64⟩,⟨6,0,1,4,1,128⟩,⟨7,0,1,1,1,64⟩,⟨8,0,1,1,1,32⟩,⟨9,0,1,1,1,32⟩]
theorem us0 : Upto Ls ts ls 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 15367167000]],[[.negSucc 44282724999]],[[.ofNat 6403752000]],[[.ofNat 114915484784]],[[.negSucc 128291205999]],[[.negSucc 3987625999]],[[.ofNat 74464930000]],[[.negSucc 38357390999]],[[.ofNat 2589028000]],[[.ofNat 2529402000]],[[.negSucc 493772999]]],10,0,0,0⟩
theorem cert : FarCert v 74 76 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 10) (by decide +kernel) up9 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 10) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 10) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 10) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨119,1,1,79⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert74
