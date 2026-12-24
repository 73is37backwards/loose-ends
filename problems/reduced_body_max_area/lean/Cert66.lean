module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert64

@[expose] public section

/-! Generated certificate: largest gap `g` with `66 ≤ 32 cot (g / 2) ≤ 68`. -/

namespace ReducedBody.Cert66
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 38969741,.negSucc 16563321,.ofNat 35123354,.negSucc 66896820,.ofNat 57239594,.negSucc 22865284,.ofNat 3528153],[.negSucc 1772768,.ofNat 26277820,.negSucc 134865758,.ofNat 266643074,.negSucc 246029580,.ofNat 107178522,.negSucc 17946820,.ofNat 0],[.negSucc 12348853,.ofNat 101163443,.negSucc 261691092,.ofNat 295850375,.negSucc 148550445,.ofNat 27370318,.ofNat 0,.ofNat 0],[.negSucc 14444919,.ofNat 56269608,.negSucc 96951452,.ofNat 59831903,.negSucc 11586444,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1676074⟩
def Lp : Lay := ⟨204,10,4,75⟩
def tp : List (List T) := [[⟨[[[.ofNat 6994688,.negSucc 1579378],[.negSucc 5794579,.negSucc 49395415,.ofNat 12348854],[.ofNat 170038116,.ofNat 173339040,.negSucc 86669519,.ofNat 14444920],[.negSucc 651500595],[.ofNat 696071003],[.negSucc 338426155],[.ofNat 60431737]],[[.negSucc 2634355,.ofNat 0,.ofNat 12348854],[.ofNat 30361850,.negSucc 51266171,.negSucc 110943770,.ofNat 14444920],[.negSucc 317518303,.ofNat 285178900,.ofNat 349966502,.negSucc 56269607],[.ofNat 1552863431,.negSucc 1509112094],[.negSucc 2292927943,.ofNat 1542609207],[.ofNat 2148644746,.negSucc 1236031481],[.negSucc 1015278467,.ofNat 583775123],[.ofNat 181295211,.negSucc 107446791]],[[.negSucc 13023881,.ofNat 0,.ofNat 0,.ofNat 14444920],[.ofNat 159122052,.negSucc 86350175,.ofNat 12348854,.negSucc 56269607],[.ofNat 361551863,.negSucc 501464557,.ofNat 43264043,.ofNat 140286213],[.negSucc 2458497931,.ofNat 3562228431,.negSucc 1201394842],[.ofNat 3005437174,.negSucc 4254255671,.ofNat 1380037324],[.negSucc 2969780255,.ofNat 3668993537,.negSucc 1086592226],[.ofNat 2269508220,.negSucc 2579509755,.ofNat 710964040],[.negSucc 1015278467,.ofNat 1167550246,.negSucc 328046154],[.ofNat 181295211,.negSucc 214893583,.ofNat 62129653]],[[.negSucc 5675231],[.negSucc 186849064,.ofNat 78943177],[.negSucc 155891983,.ofNat 397615215,.negSucc 167168128],[.ofNat 3083086264,.negSucc 4707016857,.ofNat 2289292896,.negSucc 345775563],[.negSucc 3024970251,.ofNat 4678803149,.negSucc 2287987069,.ofNat 348304533],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.ofNat 10108935],[.ofNat 175282896,.negSucc 98356948],[.negSucc 195128131,.negSucc 26989147,.ofNat 60431698],[.negSucc 3024970251,.ofNat 4678803149,.negSucc 2287987069,.ofNat 348304533],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.negSucc 4405305],[.negSucc 82010569,.ofNat 56851290],[.ofNat 260072532,.negSucc 83173586,.negSucc 30991742],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.ofNat 1365205],[.ofNat 7637404,.negSucc 10426660],[.negSucc 236179771,.ofNat 154865132,.negSucc 9782017],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[.ofNat 26655,.ofNat 2034480],[.ofNat 152271778,.negSucc 144634373,.ofNat 30945263],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[],[.negSucc 33598372,.ofNat 33625028,.negSucc 7389016],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[],[],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 65]],[[.ofNat 66],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,4,4,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,2⟩,⟨2,1,1,1,1,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,4,4,16,32⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,32⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,4⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,2,2,32⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,16⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,8,8,32⟩,⟨8,4,1,8,8,32⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 12 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 13 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 14 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 19 :=
  Upto.step up4 (n := 5) (by decide +kernel)
theorem up6 : Upto Lp tp lp 20 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 42 :=
  Upto.step up6 (n := 22) (by decide +kernel)
theorem up8 : Upto Lp tp lp 43 :=
  Upto.step up7 (n := 1) (by decide +kernel)
theorem up9 : Upto Lp tp lp 45 :=
  Upto.step up8 (n := 2) (by decide +kernel)
theorem up10 : Upto Lp tp lp 48 :=
  Upto.step up9 (n := 3) (by decide +kernel)
def Lm : Lay := ⟨201,10,4,75⟩
def tm : List (List T) := [[⟨[[[.ofNat 6994688,.negSucc 1579378],[.negSucc 2634355,.ofNat 0,.ofNat 12348854],[.negSucc 13023881,.ofNat 0,.ofNat 0,.ofNat 14444920],[.negSucc 5675231],[.ofNat 10108935],[.negSucc 4405305],[.ofNat 1365205]],[[.negSucc 5794579,.negSucc 49395415,.ofNat 12348854],[.ofNat 30361850,.negSucc 51266171,.negSucc 110943770,.ofNat 14444920],[.ofNat 159122052,.negSucc 86350175,.ofNat 12348854,.negSucc 56269607],[.negSucc 186849064,.ofNat 78943177],[.ofNat 175282896,.negSucc 98356948],[.negSucc 82010569,.ofNat 56851290],[.ofNat 7637404,.negSucc 10426660],[.ofNat 26655,.ofNat 2034480]],[[.ofNat 170038116,.ofNat 173339040,.negSucc 86669519,.ofNat 14444920],[.negSucc 317518303,.ofNat 285178900,.ofNat 349966502,.negSucc 56269607],[.ofNat 361551863,.negSucc 501464557,.ofNat 43264043,.ofNat 140286213],[.negSucc 155891983,.ofNat 397615215,.negSucc 167168128],[.negSucc 195128131,.negSucc 26989147,.ofNat 60431698],[.ofNat 260072532,.negSucc 83173586,.negSucc 30991742],[.negSucc 236179771,.ofNat 154865132,.negSucc 9782017],[.ofNat 152271778,.negSucc 144634373,.ofNat 30945263],[.negSucc 33598372,.ofNat 33625028,.negSucc 7389016]],[[.negSucc 651500595],[.ofNat 1552863431,.negSucc 1509112094],[.negSucc 2458497931,.ofNat 3562228431,.negSucc 1201394842],[.ofNat 3083086264,.negSucc 4707016857,.ofNat 2289292896,.negSucc 345775563],[.negSucc 3024970251,.ofNat 4678803149,.negSucc 2287987069,.ofNat 348304533],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.ofNat 696071003],[.negSucc 2292927943,.ofNat 1542609207],[.ofNat 3005437174,.negSucc 4254255671,.ofNat 1380037324],[.negSucc 3024970251,.ofNat 4678803149,.negSucc 2287987069,.ofNat 348304533],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.negSucc 338426155],[.ofNat 2148644746,.negSucc 1236031481],[.negSucc 2969780255,.ofNat 3668993537,.negSucc 1086592226],[.ofNat 2555105696,.negSucc 4088621850,.ofNat 2091001364,.negSucc 340058613],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[.ofNat 60431737],[.negSucc 1015278467,.ofNat 583775123],[.ofNat 2269508220,.negSucc 2579509755,.ofNat 710964040],[.negSucc 1666779063,.ofNat 2710159453,.negSucc 1414638381,.ofNat 235765317],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[.ofNat 181295211,.negSucc 107446791],[.negSucc 1015278467,.ofNat 1167550246,.negSucc 328046154],[.ofNat 877366214,.negSucc 1450925065,.ofNat 773093693,.negSucc 131710787],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[],[.ofNat 181295211,.negSucc 214893583,.ofNat 62129653],[.negSucc 338426155,.ofNat 583775123,.negSucc 328046154,.ofNat 59831903],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]],[[],[],[],[.ofNat 60431737,.negSucc 107446791,.ofNat 62129653,.negSucc 11586444]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 65]],[[.ofNat 66],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,4,4,1⟩,⟨1,0,1,2,2,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,2⟩,⟨2,1,1,2,2,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,2⟩,⟨3,1,1,2,2,4⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,2,8,16,16⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,8⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,2⟩,⟨7,3,1,1,1,2⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,16⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,2⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 1) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 46 :=
  Upto.step um2 (n := 29) (by decide +kernel)
def Lr : Lay := ⟨107,1,4,39⟩
def tr : List (List T) := [[⟨[[[.ofNat 10540226,.negSucc 1579378]],[[.negSucc 110379991,.ofNat 0,.ofNat 24697708]],[[.ofNat 934441518,.negSucc 452761185,.negSucc 110943770,.ofNat 43334760]],[[.negSucc 2716382375,.ofNat 2019619224,.negSucc 24697707,.negSucc 112539215]],[[.ofNat 4337147443,.negSucc 4527336284,.ofNat 1020199343,.ofNat 53616693]],[[.negSucc 4636559319,.ofNat 6170436828,.negSucc 2378091977,.ofNat 225078432]],[[.ofNat 3903377174,.negSucc 6180157409,.ofNat 3119912629,.negSucc 496343709]],[[.negSucc 2030556935,.ofNat 3502650738,.negSucc 1968276929,.ofNat 358991418]],[[.ofNat 423022159,.negSucc 752127543,.ofNat 434907571,.negSucc 81105114]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,1,1,256⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨126,1,4,61⟩
def ts : List (List T) := [[⟨[[[.ofNat 3449150,.negSucc 1579378]],[[.ofNat 93522120,.negSucc 98790831,.ofNat 24697708]],[[.negSucc 587668101,.ofNat 703224438,.negSucc 284282810,.ofNat 43334760]],[[.ofNat 1118953960,.negSucc 1424380111,.ofNat 650537588,.negSucc 112539215]],[[.negSucc 177191316,.ofNat 166301587,.negSucc 143218092,.ofNat 53616693]],[[.negSucc 2301458827,.ofNat 3546067588,.negSucc 1660109141,.ofNat 225078432]],[[.ofNat 3473590006,.negSucc 5683120185,.ofNat 2980875289,.negSucc 496343709]],[[.negSucc 2030556935,.ofNat 3502650738,.negSucc 1968276929,.ofNat 358991418]],[[.ofNat 423022159,.negSucc 752127543,.ofNat 434907571,.negSucc 81105114]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,2,1,2⟩,⟨1,0,1,1,1,16⟩,⟨2,0,1,8,1,64⟩,⟨3,0,1,2,1,32⟩,⟨4,0,1,8,1,64⟩,⟨5,0,1,8,1,32⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,2,1,256⟩,⟨8,0,1,1,1,16⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 3) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 14444920000]],[[.negSucc 43920753999]],[[.negSucc 32641504999]],[[.ofNat 230090544784]],[[.negSucc 188367911999]],[[.negSucc 101529305999]],[[.ofNat 183535909000]],[[.negSucc 40281700999]],[[.negSucc 39292772999]],[[.ofNat 22865285000]],[[.negSucc 3528152999]]],10,0,0,0⟩
theorem cert : FarCert v 66 68 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up10 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um3 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨119,1,1,78⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert66
