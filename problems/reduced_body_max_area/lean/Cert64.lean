module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert62

@[expose] public section

/-! Generated certificate: largest gap `g` with `64 ≤ 32 cot (g / 2) ≤ 66`. -/

namespace ReducedBody.Cert64
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 37289784,.negSucc 7861487,.ofNat 15218456,.negSucc 42195204,.ofNat 39818200,.negSucc 16329729,.ofNat 2527312],[.negSucc 666683,.ofNat 12299064,.negSucc 80283428,.ofNat 167878469,.negSucc 153703648,.ofNat 64197391,.negSucc 10150995,.ofNat 0],[.negSucc 3999919,.ofNat 44491657,.negSucc 123856180,.ofNat 137642856,.negSucc 62174014,.ofNat 9507158,.ofNat 0,.ofNat 0],[.negSucc 7302900,.ofNat 21474133,.negSucc 40014674,.ofNat 20614463,.negSucc 1897268,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1523180⟩
def Lp : Lay := ⟨194,10,4,71⟩
def tp : List (List T) := [[⟨[[[.ofNat 6115028,.negSucc 2379675],[.negSucc 8160791,.negSucc 15999679,.ofNat 3999920],[.ofNat 88873235,.ofNat 87634812,.negSucc 43817405,.ofNat 7302901],[.negSucc 355403987],[.ofNat 371179380],[.negSucc 163315598],[.ofNat 24082735]],[[.ofNat 437656,.ofNat 0,.ofNat 3999920],[.ofNat 85328735,.negSucc 88790077,.negSucc 32845927,.ofNat 7302901],[.negSucc 240092659,.ofNat 226622858,.ofNat 132844718,.negSucc 21474132],[.ofNat 813068709,.negSucc 740208831],[.negSucc 1229527562,.ofNat 730402040],[.ofNat 1137620875,.negSucc 583890504],[.negSucc 489946796,.ofNat 250388810],[.ofNat 72248205,.negSucc 34857118]],[[.negSucc 27876216,.ofNat 0,.ofNat 0,.ofNat 7302901],[.ofNat 46838724,.negSucc 11112269,.ofNat 3999920,.negSucc 21474132],[.ofNat 382579417,.negSucc 433170863,.ofNat 63473243,.ofNat 61923378],[.negSucc 1302008978,.ofNat 1731026308,.negSucc 504574483],[.ofNat 1579510204,.negSucc 2064308168,.ofNat 596973087],[.negSucc 1556158760,.ofNat 1711192890,.negSucc 436313387],[.ofNat 1185786345,.negSucc 1202638128,.ofNat 288084811],[.negSucc 489946796,.ofNat 500777620,.negSucc 124017403],[.ofNat 72248205,.negSucc 69714237,.ofNat 15198965]],[[.ofNat 23301216],[.negSucc 76544358,.negSucc 11670779],[.negSucc 343381146,.ofNat 456849156,.negSucc 123198109],[.ofNat 1654067464,.negSucc 2326305522,.ofNat 1021015120,.negSucc 143849996],[.negSucc 1580319232,.ofNat 2211505024,.negSucc 940887871,.ofNat 126265788],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.negSucc 16257267],[.ofNat 103649245,.negSucc 13718743],[.ofNat 151233636,.negSucc 265015876,.ofNat 61595967],[.negSucc 1580319232,.ofNat 2211505024,.negSucc 940887871,.ofNat 126265788],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.ofNat 6308109],[.negSucc 58204700,.ofNat 4709551],[.negSucc 100062684,.ofNat 214635398,.negSucc 60095033],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.negSucc 13794],[.ofNat 15538827,.ofNat 1692750],[.ofNat 26923713,.negSucc 88327516,.ofNat 25229533],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[.negSucc 6384410,.ofNat 3171513],[.ofNat 10830823,.ofNat 4708004,.negSucc 330625],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[],[.ofNat 2533967,.negSucc 8918377,.ofNat 3815351],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[],[],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 63]],[[.ofNat 64],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,8⟩,⟨2,1,1,8,8,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,1⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,4⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,16⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,2,2,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,4,4,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,2,2,32⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,32⟩,⟨7,7,1,1,1,32⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,8,8,16⟩,⟨8,3,1,8,8,32⟩,⟨8,4,1,2,2,32⟩,⟨8,5,1,1,1,32⟩,⟨8,6,1,2,2,32⟩,⟨8,7,1,4,4,16⟩,⟨8,8,1,4,4,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 16 :=
  Upto.step up1 (n := 5) (by decide +kernel)
theorem up3 : Upto Lp tp lp 39 :=
  Upto.step up2 (n := 23) (by decide +kernel)
theorem up4 : Upto Lp tp lp 40 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 45 :=
  Upto.step up4 (n := 5) (by decide +kernel)
def Lm : Lay := ⟨185,10,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 6115028,.negSucc 2379675],[.ofNat 437656,.ofNat 0,.ofNat 3999920],[.negSucc 27876216,.ofNat 0,.ofNat 0,.ofNat 7302901],[.ofNat 23301216],[.negSucc 16257267],[.ofNat 6308109],[.negSucc 13794]],[[.negSucc 8160791,.negSucc 15999679,.ofNat 3999920],[.ofNat 85328735,.negSucc 88790077,.negSucc 32845927,.ofNat 7302901],[.ofNat 46838724,.negSucc 11112269,.ofNat 3999920,.negSucc 21474132],[.negSucc 76544358,.negSucc 11670779],[.ofNat 103649245,.negSucc 13718743],[.negSucc 58204700,.ofNat 4709551],[.ofNat 15538827,.ofNat 1692750],[.negSucc 6384410,.ofNat 3171513]],[[.ofNat 88873235,.ofNat 87634812,.negSucc 43817405,.ofNat 7302901],[.negSucc 240092659,.ofNat 226622858,.ofNat 132844718,.negSucc 21474132],[.ofNat 382579417,.negSucc 433170863,.ofNat 63473243,.ofNat 61923378],[.negSucc 343381146,.ofNat 456849156,.negSucc 123198109],[.ofNat 151233636,.negSucc 265015876,.ofNat 61595967],[.negSucc 100062684,.ofNat 214635398,.negSucc 60095033],[.ofNat 26923713,.negSucc 88327516,.ofNat 25229533],[.ofNat 10830823,.ofNat 4708004,.negSucc 330625],[.ofNat 2533967,.negSucc 8918377,.ofNat 3815351]],[[.negSucc 355403987],[.ofNat 813068709,.negSucc 740208831],[.negSucc 1302008978,.ofNat 1731026308,.negSucc 504574483],[.ofNat 1654067464,.negSucc 2326305522,.ofNat 1021015120,.negSucc 143849996],[.negSucc 1580319232,.ofNat 2211505024,.negSucc 940887871,.ofNat 126265788],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.ofNat 371179380],[.negSucc 1229527562,.ofNat 730402040],[.ofNat 1579510204,.negSucc 2064308168,.ofNat 596973087],[.negSucc 1580319232,.ofNat 2211505024,.negSucc 940887871,.ofNat 126265788],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.negSucc 163315598],[.ofNat 1137620875,.negSucc 583890504],[.negSucc 1556158760,.ofNat 1711192890,.negSucc 436313387],[.ofNat 1333082788,.negSucc 1942846960,.ofNat 885057898,.negSucc 133038732],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[.ofNat 24082735],[.negSucc 489946796,.ofNat 250388810],[.ofNat 1185786345,.negSucc 1202638128,.ofNat 288084811],[.negSucc 845350784,.ofNat 1231179660,.negSucc 560330791,.ofNat 83317522],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[.ofNat 72248205,.negSucc 34857118],[.negSucc 489946796,.ofNat 500777620,.negSucc 124017403],[.ofNat 443427585,.negSucc 653604742,.ofNat 303283776,.negSucc 45706481],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[],[.ofNat 72248205,.negSucc 69714237,.ofNat 15198965],[.negSucc 163315598,.ofNat 250388810,.negSucc 124017403,.ofNat 20614463],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]],[[],[],[],[.ofNat 24082735,.negSucc 34857118,.ofNat 15198965,.negSucc 1897268]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 63]],[[.ofNat 64],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,2,2,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,2⟩,⟨3,1,1,1,1,16⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,8⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,4⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,2,2,16⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,32⟩,⟨7,7,1,1,1,32⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,2,2,16⟩,⟨8,3,1,1,1,8⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,4,4,32⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 15 :=
  Upto.step um0 (n := 4) (by decide +kernel)
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 30) (by decide +kernel)
def Lr : Lay := ⟨126,1,4,62⟩
def tr : List (List T) := [[⟨[[[.ofNat 7448396,.negSucc 2379675]],[[.negSucc 48320943,.ofNat 0,.ofNat 7999840]],[[.ofNat 516446589,.negSucc 261997353,.negSucc 32845927,.ofNat 21908703]],[[.negSucc 1469936895,.ofNat 1000624268,.negSucc 7999839,.negSucc 42948265]],[[.ofNat 2297786229,.negSucc 2220626495,.ofNat 456887961,.ofNat 18105972]],[[.negSucc 2401509545,.ofNat 2921608160,.negSucc 1001149127,.ofNat 85896532]],[[.ofNat 2024476045,.negSucc 2919452524,.ofNat 1334031300,.negSucc 201970643]],[[.negSucc 979893593,.ofNat 1502332860,.negSucc 744104423,.ofNat 123686778]],[[.ofNat 168579145,.negSucc 243999832,.ofNat 106392755,.negSucc 13280882]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,8,1,128⟩,⟨8,0,1,1,1,64⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨125,1,4,61⟩
def ts : List (List T) := [[⟨[[[.ofNat 4781660,.negSucc 2379675]],[[.ofNat 32874672,.negSucc 31999359,.ofNat 7999840]],[[.negSucc 248255194,.ofNat 269205526,.negSucc 120480739,.ofNat 21908703]],[[.ofNat 450116024,.negSucc 505604371,.ofNat 249689756,.negSucc 42948265]],[[.ofNat 101652685,.negSucc 159131447,.negSucc 23288138,.ofNat 18105972]],[[.negSucc 1399954305,.ofNat 1929468928,.negSucc 753775571,.ofNat 85896532]],[[.ofNat 1885047569,.negSucc 2797860804,.ofNat 1311264072,.negSucc 201970643]],[[.negSucc 979893593,.ofNat 1502332860,.negSucc 744104423,.ofNat 123686778]],[[.ofNat 168579145,.negSucc 243999832,.ofNat 106392755,.negSucc 13280882]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,8,1,64⟩,⟨3,0,1,4,1,64⟩,⟨4,0,1,4,1,64⟩,⟨5,0,1,2,1,8⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,1,1,64⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 3) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 7302901000]],[[.negSucc 17474212999]],[[.negSucc 34318369999]],[[.ofNat 145451828784]],[[.negSucc 92751941999]],[[.negSucc 97842965999]],[[.ofNat 128978035000]],[[.negSucc 22002185999]],[[.negSucc 29667203999]],[[.ofNat 16329730000]],[[.negSucc 2527311999]]],10,0,0,0⟩
theorem cert : FarCert v 64 66 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up5 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,78⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert64
