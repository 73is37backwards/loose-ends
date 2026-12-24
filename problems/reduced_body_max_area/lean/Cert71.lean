module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert70

@[expose] public section

/-! Generated certificate: largest gap `g` with `71 ≤ 32 cot (g / 2) ≤ 72`. -/

namespace ReducedBody.Cert71
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 37456323,.negSucc 8189046,.ofNat 10769385,.negSucc 30908292,.ofNat 29388209,.negSucc 12029220,.ofNat 1844877],[.negSucc 1066532,.ofNat 16266511,.negSucc 86159828,.ofNat 168073760,.negSucc 151592782,.ofNat 64322465,.negSucc 10459556,.ofNat 0],[.negSucc 7679351,.ofNat 61115001,.negSucc 155269338,.ofNat 173094266,.negSucc 85152039,.ofNat 15306574,.ofNat 0,.ofNat 0],[.negSucc 13493258,.ofNat 41983529,.negSucc 63760880,.ofNat 34868189,.negSucc 5855182,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1407848⟩
def Lp : Lay := ⟨212,10,4,80⟩
def tp : List (List T) := [[⟨[[[.ofNat 5651054,.negSucc 1749162],[.negSucc 1417501,.negSucc 30717407,.ofNat 7679352],[.ofNat 63591402,.ofNat 161919108,.negSucc 80959553,.ofNat 13493259],[.negSucc 396234920],[.ofNat 417836139],[.negSucc 196371914],[.ofNat 33466191]],[[.ofNat 398112,.ofNat 0,.ofNat 7679352],[.ofNat 67245598,.negSucc 78899022,.negSucc 68040345,.ofNat 13493259],[.negSucc 126054010,.ofNat 101668484,.ofNat 259580526,.negSucc 41983528],[.ofNat 932448561,.negSucc 937933565],[.negSucc 1385076677,.ofNat 943794137],[.ofNat 1286974608,.negSucc 747702211],[.negSucc 589115744,.ofNat 339231112],[.ofNat 100398573,.negSucc 58638253]],[[.negSucc 27768701,.ofNat 0,.ofNat 0,.ofNat 13493259],[.ofNat 56287041,.negSucc 15606523,.ofNat 7679352,.negSucc 41983528],[.ofNat 171419423,.negSucc 245975338,.negSucc 11403842,.ofNat 104240658],[.negSucc 1481481407,.ofNat 2216170617,.negSucc 759875810],[.ofNat 1801587030,.negSucc 2623569343,.ofNat 863220719],[.negSucc 1777820507,.ofNat 2226819386,.negSucc 660733139],[.ofNat 1353906990,.negSucc 1554042677,.ofNat 430121155],[.negSucc 589115744,.ofNat 678462224,.negSucc 189756606],[.ofNat 100398573,.negSucc 117276507,.ofNat 32872123]],[[.ofNat 23879657],[.negSucc 93984298,.negSucc 1096497],[.negSucc 14405761,.ofNat 138352889,.negSucc 46864328],[.ofNat 1876480014,.negSucc 2943430044,.ofNat 1464341616,.negSucc 237617602],[.negSucc 1809955417,.ofNat 2863007626,.negSucc 1420608950,.ofNat 230555154],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.negSucc 12871188],[.ofNat 109431122,.negSucc 17891378],[.negSucc 200501285,.ofNat 75710172,.negSucc 18000504],[.negSucc 1809955417,.ofNat 2863007626,.negSucc 1420608950,.ofNat 230555154],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.ofNat 2009393],[.negSucc 49579151,.ofNat 5901148],[.ofNat 190331970,.negSucc 75505013,.ofNat 9586302],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.ofNat 836711],[.ofNat 8782275,.negSucc 1377047],[.negSucc 155709417,.ofNat 105215646,.negSucc 22706326],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[.negSucc 2665950,.ofNat 2588042],[.ofNat 89346479,.negSucc 80564203,.ofNat 19452527],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[],[.negSucc 16877934,.ofNat 14211984,.negSucc 2258974],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[],[],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 70]],[[.ofNat 71],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,8⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,8,8,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,4⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,4,4,8⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,2⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,8⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,4,4,16,32⟩,⟨8,4,1,1,1,32⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 39 :=
  Upto.step up1 (n := 28) (by decide +kernel)
theorem up3 : Upto Lp tp lp 40 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 41 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 42 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 43 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 48 :=
  Upto.step up6 (n := 5) (by decide +kernel)
def Lm : Lay := ⟨181,10,4,70⟩
def tm : List (List T) := [[⟨[[[.ofNat 5651054,.negSucc 1749162],[.ofNat 398112,.ofNat 0,.ofNat 7679352],[.negSucc 27768701,.ofNat 0,.ofNat 0,.ofNat 13493259],[.ofNat 23879657],[.negSucc 12871188],[.ofNat 2009393],[.ofNat 836711]],[[.negSucc 1417501,.negSucc 30717407,.ofNat 7679352],[.ofNat 67245598,.negSucc 78899022,.negSucc 68040345,.ofNat 13493259],[.ofNat 56287041,.negSucc 15606523,.ofNat 7679352,.negSucc 41983528],[.negSucc 93984298,.negSucc 1096497],[.ofNat 109431122,.negSucc 17891378],[.negSucc 49579151,.ofNat 5901148],[.ofNat 8782275,.negSucc 1377047],[.negSucc 2665950,.ofNat 2588042]],[[.ofNat 63591402,.ofNat 161919108,.negSucc 80959553,.ofNat 13493259],[.negSucc 126054010,.ofNat 101668484,.ofNat 259580526,.negSucc 41983528],[.ofNat 171419423,.negSucc 245975338,.negSucc 11403842,.ofNat 104240658],[.negSucc 14405761,.ofNat 138352889,.negSucc 46864328],[.negSucc 200501285,.ofNat 75710172,.negSucc 18000504],[.ofNat 190331970,.negSucc 75505013,.ofNat 9586302],[.negSucc 155709417,.ofNat 105215646,.negSucc 22706326],[.ofNat 89346479,.negSucc 80564203,.ofNat 19452527],[.negSucc 16877934,.ofNat 14211984,.negSucc 2258974]],[[.negSucc 396234920],[.ofNat 932448561,.negSucc 937933565],[.negSucc 1481481407,.ofNat 2216170617,.negSucc 759875810],[.ofNat 1876480014,.negSucc 2943430044,.ofNat 1464341616,.negSucc 237617602],[.negSucc 1809955417,.ofNat 2863007626,.negSucc 1420608950,.ofNat 230555154],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.ofNat 417836139],[.negSucc 1385076677,.ofNat 943794137],[.ofNat 1801587030,.negSucc 2623569343,.ofNat 863220719],[.negSucc 1809955417,.ofNat 2863007626,.negSucc 1420608950,.ofNat 230555154],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.negSucc 196371914],[.ofNat 1286974608,.negSucc 747702211],[.negSucc 1777820507,.ofNat 2226819386,.negSucc 660733139],[.ofNat 1525444464,.negSucc 2491976243,.ofNat 1293341874,.negSucc 222341450],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[.ofNat 33466191],[.negSucc 589115744,.ofNat 339231112],[.ofNat 1353906990,.negSucc 1554042677,.ofNat 430121155],[.negSucc 985350665,.ofNat 1622256361,.negSucc 850489746,.ofNat 146588096],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[.ofNat 100398573,.negSucc 58638253],[.negSucc 589115744,.ofNat 678462224,.negSucc 189756606],[.ofNat 518234712,.negSucc 864978719,.ofNat 462993278,.negSucc 81326429],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[],[.ofNat 100398573,.negSucc 117276507,.ofNat 32872123],[.negSucc 196371914,.ofNat 339231112,.negSucc 189756606,.ofNat 34868189],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]],[[],[],[],[.ofNat 33466191,.negSucc 58638253,.ofNat 32872123,.negSucc 5855182]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 70]],[[.ofNat 71],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,1⟩,⟨2,1,1,2,2,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,8⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,8⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,1,1,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,2,2,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,4⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,1,1,32⟩]
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem um1 : Upto Lm tm lm 45 :=
  Upto.step um0 (n := 5) (by decide +kernel)
def Lr : Lay := ⟨123,1,4,55⟩
def tr : List (List T) := [[⟨[[[.ofNat 7784120,.negSucc 1749162]],[[.negSucc 64269819,.ofNat 0,.ofNat 15358704]],[[.ofNat 589505406,.negSucc 319860700,.negSucc 68040345,.ofNat 40479777]],[[.negSucc 1649209503,.ofNat 1272376480,.negSucc 15358703,.negSucc 83967057]],[[.ofNat 2603793117,.negSucc 2813800697,.ofNat 669161243,.ofNat 23281104]],[[.negSucc 2763171173,.ofNat 3775176548,.negSucc 1504392917,.ofNat 167934116]],[[.ofNat 2323444032,.negSucc 3738511059,.ofNat 1920500914,.negSucc 324659587]],[[.negSucc 1178231489,.ofNat 2035386672,.negSucc 1138539641,.ofNat 209209134]],[[.ofNat 234263337,.negSucc 410467777,.ofNat 230104861,.negSucc 40986280]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,4,1,256⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨128,1,4,67⟩
def ts : List (List T) := [[⟨[[[.ofNat 3517988,.negSucc 1749162]],[[.ofNat 62231040,.negSucc 61434815,.ofNat 15358704]],[[.negSucc 405973025,.ofNat 492897523,.negSucc 229959453,.ofNat 40479777]],[[.ofNat 769042596,.negSucc 977382927,.ofNat 488443644,.negSucc 83967057]],[[.negSucc 152462714,.ofNat 101214574,.negSucc 95969328,.ofNat 23281104]],[[.negSucc 1406246725,.ofNat 2257123692,.negSucc 1085974649,.ofNat 167934116]],[[.ofNat 2088891016,.negSucc 3475534075,.ofNat 1850238718,.negSucc 324659587]],[[.negSucc 1178231489,.ofNat 2035386672,.negSucc 1138539641,.ofNat 209209134]],[[.ofNat 234263337,.negSucc 410467777,.ofNat 230104861,.negSucc 40986280]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,2,1,32⟩,⟨2,0,1,8,1,64⟩,⟨3,0,1,1,1,8⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,2,1,64⟩,⟨8,0,1,1,1,128⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 3) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 13493259000]],[[.negSucc 34304176999]],[[.negSucc 27026322999]],[[.ofNat 158643813784]],[[.negSucc 118535576999]],[[.negSucc 74732672999]],[[.ofNat 125516824000]],[[.negSucc 33414171999]],[[.negSucc 18928651999]],[[.ofNat 12029221000]],[[.negSucc 1844876999]]],10,0,0,0⟩
theorem cert : FarCert v 71 72 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨119,1,1,79⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert71
