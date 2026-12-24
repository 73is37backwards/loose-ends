module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert86

@[expose] public section

/-! Generated certificate: largest gap `g` with `92 ≤ 32 cot (g / 2) ≤ 98`. -/

namespace ReducedBody.Cert92
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36001413,.negSucc 2937489,.negSucc 10924804,.ofNat 7105915,.negSucc 1861000,.ofNat 184659],[.negSucc 527489,.negSucc 16932,.negSucc 14394,.ofNat 43387,.ofNat 102893,.negSucc 56090,.ofNat 0],[.negSucc 852132,.ofNat 5702070,.negSucc 6985852,.ofNat 3480746,.negSucc 476027,.ofNat 0,.ofNat 0],[.negSucc 4292490,.ofNat 1526636,.negSucc 2416363,.ofNat 615975,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 698637⟩
def Lp : Lay := ⟨181,9,4,72⟩
def tp : List (List T) := [[⟨[[[.ofNat 3316765,.negSucc 869783],[.negSucc 364157,.negSucc 3408531,.ofNat 852133],[.negSucc 35255776,.ofNat 51509892,.negSucc 25754945,.ofNat 4292491],[.negSucc 1449960],[.ofNat 3933216],[.negSucc 851252]],[[.negSucc 3806555,.ofNat 0,.ofNat 852133],[.ofNat 71559974,.negSucc 72260923,.ofNat 14974889,.ofNat 4292491],[.ofNat 2853589,.negSucc 1445829,.ofNat 10011949,.negSucc 1526635],[.ofNat 1185669,.negSucc 38403698],[.negSucc 5201135,.ofNat 21338891],[.ofNat 11799648,.negSucc 14107690],[.negSucc 2553758,.ofNat 2743890]],[[.negSucc 9529620,.ofNat 0,.ofNat 0,.ofNat 4292491],[.ofNat 12409637,.negSucc 11069609,.ofNat 852133,.negSucc 1526635],[.ofNat 53814568,.negSucc 71108322,.ofNat 30410169,.ofNat 15293837],[.negSucc 16519205,.ofNat 61903559,.negSucc 26307607],[.ofNat 9052101,.negSucc 90915088,.ofNat 40039219],[.negSucc 6903641,.ofNat 45421672,.negSucc 16213666],[.ofNat 11799648,.negSucc 28215381,.ofNat 10729838],[.negSucc 2553758,.ofNat 5487780,.negSucc 2323952]],[[.ofNat 1690085],[.negSucc 25937718,.negSucc 1672434],[.ofNat 38046304,.negSucc 13479348,.negSucc 4292125],[.ofNat 80532710,.negSucc 184244724,.ofNat 121482575,.negSucc 20126564],[.negSucc 10676331,.ofNat 65704006,.negSucc 42521274,.ofNat 6427833],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[.negSucc 693725],[.ofNat 22356036,.negSucc 8508632],[.negSucc 82459266,.ofNat 55318803,.negSucc 14712094],[.negSucc 10676331,.ofNat 65704006,.negSucc 42521274,.ofNat 6427833],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[.ofNat 268515],[.negSucc 1711763,.negSucc 184706],[.ofNat 39582172,.negSucc 17528883,.ofNat 337849],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[.negSucc 874010,.ofNat 839778],[.negSucc 16415733,.ofNat 14703970,.negSucc 3768345],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[],[.ofNat 2934021,.negSucc 3808031,.ofNat 1371897],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[],[],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 91]],[[.ofNat 92],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,8,8,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,16⟩,⟨2,1,1,32,32,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,16,16,8⟩,⟨4,3,1,1,1,1⟩,⟨4,4,1,1,1,1⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,1⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,1⟩,⟨6,3,1,4,4,16⟩,⟨6,4,1,1,1,1⟩,⟨6,5,1,1,1,2⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,4,4,8⟩,⟨7,4,1,1,1,1⟩,⟨7,5,1,1,1,1⟩,⟨7,6,1,1,1,2⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,2,2,4⟩,⟨8,4,1,1,1,2⟩,⟨8,5,1,1,1,2⟩,⟨8,6,1,1,1,2⟩,⟨8,7,1,1,1,4⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,2⟩,⟨9,5,1,1,1,2⟩,⟨9,6,1,1,1,2⟩,⟨9,7,1,1,1,4⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,1,1,8⟩,⟨10,5,1,1,1,2⟩,⟨10,6,1,1,1,4⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,2,2,4⟩,⟨11,5,1,1,1,8⟩,⟨11,6,1,1,1,8⟩,⟨11,7,1,1,1,8⟩,⟨11,8,1,1,1,8⟩,⟨11,9,1,1,1,16⟩,⟨11,10,1,1,1,16⟩,⟨11,11,1,1,1,8⟩,⟨12,0,1,1,1,1⟩,⟨12,1,1,1,1,1⟩,⟨12,2,1,1,1,1⟩,⟨12,3,1,1,1,1⟩,⟨12,4,1,1,1,1⟩,⟨12,5,1,1,1,8⟩,⟨12,6,1,1,1,8⟩,⟨12,7,1,1,1,8⟩,⟨12,8,1,1,1,8⟩,⟨12,9,1,1,1,8⟩,⟨12,10,1,1,1,8⟩,⟨12,11,1,1,1,8⟩,⟨12,12,1,1,1,8⟩]
theorem up0 : Upto Lp tp lp 4 :=
  Upto.step Upto.zero (n := 4) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 7) (by decide +kernel)
theorem up2 : Upto Lp tp lp 12 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 17 :=
  Upto.step up2 (n := 5) (by decide +kernel)
theorem up4 : Upto Lp tp lp 57 :=
  Upto.step up3 (n := 40) (by decide +kernel)
theorem up5 : Upto Lp tp lp 91 :=
  Upto.step up4 (n := 34) (by decide +kernel)
def Lm : Lay := ⟨185,9,4,69⟩
def tm : List (List T) := [[⟨[[[.ofNat 3316765,.negSucc 869783],[.negSucc 3806555,.ofNat 0,.ofNat 852133],[.negSucc 9529620,.ofNat 0,.ofNat 0,.ofNat 4292491],[.ofNat 1690085],[.negSucc 693725],[.ofNat 268515]],[[.negSucc 364157,.negSucc 3408531,.ofNat 852133],[.ofNat 71559974,.negSucc 72260923,.ofNat 14974889,.ofNat 4292491],[.ofNat 12409637,.negSucc 11069609,.ofNat 852133,.negSucc 1526635],[.negSucc 25937718,.negSucc 1672434],[.ofNat 22356036,.negSucc 8508632],[.negSucc 1711763,.negSucc 184706],[.negSucc 874010,.ofNat 839778]],[[.negSucc 35255776,.ofNat 51509892,.negSucc 25754945,.ofNat 4292491],[.ofNat 2853589,.negSucc 1445829,.ofNat 10011949,.negSucc 1526635],[.ofNat 53814568,.negSucc 71108322,.ofNat 30410169,.ofNat 15293837],[.ofNat 38046304,.negSucc 13479348,.negSucc 4292125],[.negSucc 82459266,.ofNat 55318803,.negSucc 14712094],[.ofNat 39582172,.negSucc 17528883,.ofNat 337849],[.negSucc 16415733,.ofNat 14703970,.negSucc 3768345],[.ofNat 2934021,.negSucc 3808031,.ofNat 1371897]],[[.negSucc 1449960],[.ofNat 1185669,.negSucc 38403698],[.negSucc 16519205,.ofNat 61903559,.negSucc 26307607],[.ofNat 80532710,.negSucc 184244724,.ofNat 121482575,.negSucc 20126564],[.negSucc 10676331,.ofNat 65704006,.negSucc 42521274,.ofNat 6427833],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[.ofNat 3933216],[.negSucc 5201135,.ofNat 21338891],[.ofNat 9052101,.negSucc 90915088,.ofNat 40039219],[.negSucc 10676331,.ofNat 65704006,.negSucc 42521274,.ofNat 6427833],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[.negSucc 851252],[.ofNat 11799648,.negSucc 14107690],[.negSucc 6903641,.ofNat 45421672,.negSucc 16213666],[.ofNat 10883799,.negSucc 66619080,.ofNat 50769057,.negSucc 11541582],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[.negSucc 2553758,.ofNat 2743890],[.ofNat 11799648,.negSucc 28215381,.ofNat 10729838],[.negSucc 4003719,.ofNat 26826671,.negSucc 18537619,.ofNat 3374561],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[],[.negSucc 2553758,.ofNat 5487780,.negSucc 2323952],[.ofNat 3933216,.negSucc 14107690,.ofNat 10729838,.negSucc 2416363],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]],[[],[],[],[.negSucc 851252,.ofNat 2743890,.negSucc 2323952,.ofNat 615975]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 91]],[[.ofNat 92],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,16,16,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,16⟩,⟨4,2,1,16,16,8⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,1⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,2,8,16,16⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,1⟩,⟨6,3,2,8,16,16⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,8,8,16⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,2,2,32⟩,⟨8,4,1,1,1,8⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,4⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,8⟩,⟨9,5,1,1,1,8⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,1,1,8⟩,⟨10,5,1,1,1,8⟩,⟨10,6,1,1,1,8⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,8⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,1,1,4⟩,⟨11,5,1,1,1,4⟩,⟨11,6,1,1,1,8⟩,⟨11,7,1,1,1,8⟩,⟨11,8,1,1,1,8⟩,⟨11,9,1,1,1,8⟩,⟨11,10,1,1,1,8⟩,⟨11,11,1,1,1,8⟩,⟨12,0,1,1,1,1⟩,⟨12,1,1,1,1,1⟩,⟨12,2,1,1,1,1⟩,⟨12,3,1,1,1,1⟩,⟨12,4,1,1,1,1⟩,⟨12,5,1,1,1,4⟩,⟨12,6,1,1,1,4⟩,⟨12,7,1,1,1,4⟩,⟨12,8,1,1,1,8⟩,⟨12,9,1,1,1,8⟩,⟨12,10,1,1,1,8⟩,⟨12,11,1,1,1,8⟩,⟨12,12,1,1,1,8⟩]
theorem um0 : Upto Lm tm lm 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 5) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 18 :=
  Upto.step um2 (n := 1) (by decide +kernel)
theorem um4 : Upto Lm tm lm 25 :=
  Upto.step um3 (n := 7) (by decide +kernel)
theorem um5 : Upto Lm tm lm 26 :=
  Upto.step um4 (n := 1) (by decide +kernel)
theorem um6 : Upto Lm tm lm 33 :=
  Upto.step um5 (n := 7) (by decide +kernel)
theorem um7 : Upto Lm tm lm 73 :=
  Upto.step um6 (n := 40) (by decide +kernel)
theorem um8 : Upto Lm tm lm 93 :=
  Upto.step um7 (n := 20) (by decide +kernel)
def Lr : Lay := ⟨84,1,4,37⟩
def tr : List (List T) := [[⟨[[[.ofNat 4371745,.negSucc 869783]],[[.negSucc 7545379,.ofNat 0,.ofNat 1704266]],[[.ofNat 68733062,.negSucc 93329635,.ofNat 14974889,.ofNat 12877473]],[[.negSucc 13345223,.ofNat 40564668,.negSucc 1704265,.negSucc 3053271]],[[.ofNat 16918533,.negSucc 115211096,.ofNat 66468467,.negSucc 10461108]],[[.negSucc 10907361,.ofNat 85355564,.negSucc 50910949,.ofNat 6106544]],[[.ofNat 19666080,.negSucc 70538454,.ofNat 53649190,.negSucc 12081819]],[[.negSucc 5107517,.ofNat 16463340,.negSucc 13943717,.ofNat 3695850]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,8⟩,⟨10,0,1,1,1,8⟩,⟨11,0,1,1,1,8⟩,⟨12,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)
def Ls : Lay := ⟨116,1,4,60⟩
def ts : List (List T) := [[⟨[[[.ofNat 2261785,.negSucc 869783]],[[.negSucc 796047,.negSucc 6817063,.ofNat 1704266]],[[.negSucc 28450969,.ofNat 55306708,.negSucc 36535002,.ofNat 12877473]],[[.ofNat 61034780,.negSucc 51961419,.ofNat 16615366,.negSucc 3053271]],[[.negSucc 39512230,.negSucc 29372392,.ofNat 37472099,.negSucc 10461108]],[[.ofNat 68198,.ofNat 66763940,.negSucc 43519249,.ofNat 6106544]],[[.ofNat 19666080,.negSucc 70538454,.ofNat 53649190,.negSucc 12081819]],[[.negSucc 5107517,.ofNat 16463340,.negSucc 13943717,.ofNat 3695850]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,8,1,16⟩,⟨5,0,1,16,1,64⟩,⟨6,0,1,1,1,32⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,1,1,2⟩,⟨9,0,1,1,1,8⟩,⟨10,0,1,1,1,8⟩,⟨11,0,1,1,1,8⟩,⟨12,0,1,1,1,8⟩]
theorem us0 : Upto Ls ts ls 13 :=
  Upto.step Upto.zero (n := 13) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 4292491000]],[[.negSucc 674502999]],[[.negSucc 34915373999]],[[.ofNat 60895985784]],[[.negSucc 39467763999]],[[.ofNat 3370131000]],[[.ofNat 10821912000]],[[.negSucc 7049823999]],[[.ofNat 1861001000]],[[.negSucc 184658999]]],9,0,0,0⟩
theorem cert : FarCert v 92 98 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 13) (by decide +kernel) up5 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 13) (by decide +kernel) um8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 13) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 13) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨112,1,1,74⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert92
