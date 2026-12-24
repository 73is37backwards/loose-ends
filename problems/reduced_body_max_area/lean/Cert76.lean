module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert74

@[expose] public section

/-! Generated certificate: largest gap `g` with `76 ≤ 32 cot (g / 2) ≤ 78`. -/

namespace ReducedBody.Cert76
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36692274,.negSucc 1893965,.negSucc 12834501,.ofNat 6504026,.ofNat 354381,.negSucc 1030616,.ofNat 210538],[.negSucc 822822,.ofNat 6897184,.negSucc 33099645,.ofNat 60167421,.negSucc 50862542,.ofNat 20180403,.negSucc 3061308,.ofNat 0],[.negSucc 6641871,.ofNat 41335394,.negSucc 93301150,.ofNat 98013951,.negSucc 46072561,.ofNat 7900033,.ofNat 0,.ofNat 0],[.negSucc 15107923,.ofNat 44059654,.negSucc 63167435,.ofNat 34504681,.negSucc 6185999,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1052353⟩
def Lp : Lay := ⟨209,10,4,80⟩
def tp : List (List T) := [[⟨[[[.ofNat 4419725,.negSucc 1281882],[.ofNat 11134466,.negSucc 26567487,.ofNat 6641872],[.negSucc 44154929,.ofNat 181295088,.negSucc 90647543,.ofNat 15107924],[.negSucc 191024199],[.ofNat 212398311],[.negSucc 101788262],[.ofNat 17357880]],[[.negSucc 1638653,.ofNat 0,.ofNat 6641872],[.ofNat 53812267,.negSucc 68352788,.negSucc 53104733,.ofNat 15107924],[.ofNat 141721454,.negSucc 156153722,.ofNat 270999796,.negSucc 44059653],[.ofNat 442523697,.negSucc 597486958],[.negSucc 674860862,.ofNat 594788255],[.ofNat 654552813,.negSucc 473812127],[.negSucc 305364788,.ofNat 215839570],[.ofNat 52073640,.negSucc 37419374]],[[.negSucc 19706677,.ofNat 0,.ofNat 0,.ofNat 15107924],[.ofNat 13798946,.negSucc 642478,.ofNat 6641872,.negSucc 44059653],[.negSucc 258684259,.ofNat 224910944,.negSucc 119015414,.ofNat 108491208],[.negSucc 721159928,.ofNat 1393047481,.negSucc 607188702],[.ofNat 884678199,.negSucc 1668786045,.ofNat 688149717],[.negSucc 878437388,.ofNat 1405416080,.negSucc 524653322],[.ofNat 689268573,.negSucc 985043630,.ofNat 340432325],[.negSucc 305364788,.ofNat 431679140,.negSucc 149586604],[.ofNat 52073640,.negSucc 74838749,.ofNat 26458033]],[[.ofNat 17429950],[.ofNat 5397477,.negSucc 40089578],[.ofNat 497159827,.negSucc 478212478,.ofNat 128555231],[.ofNat 957852434,.negSucc 1899916644,.ofNat 1182538740,.negSucc 241012079],[.negSucc 893870410,.ofNat 1804545693,.negSucc 1131842025,.ofNat 235693005],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.negSucc 15661646],[.negSucc 14715050,.ofNat 37293403],[.negSucc 637063248,.ofNat 660156886,.negSucc 197623058],[.negSucc 893870410,.ofNat 1804545693,.negSucc 1131842025,.ofNat 235693005],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.ofNat 7581905],[.ofNat 52190705,.negSucc 50156191],[.ofNat 477806401,.negSucc 508906963,.ofNat 153760773],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.negSucc 1136737],[.negSucc 40352928,.ofNat 31549322],[.negSucc 289349064,.ofNat 345085537,.negSucc 112804290],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[.ofNat 8228272,.negSucc 5819242],[.ofNat 126314351,.negSucc 166667279,.ofNat 57441481],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[],[.negSucc 22765109,.ofNat 30993382,.negSucc 10657966],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[],[],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 75]],[[.ofNat 76],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,8,8,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,16⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,2⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,1⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,2⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,2,8,16,16⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,2,8,16,16⟩,⟨8,4,1,1,1,16⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,8,8,32⟩,⟨9,4,1,1,1,32⟩,⟨9,5,1,1,1,16⟩,⟨9,6,1,1,1,16⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem up1 : Upto Lp tp lp 31 :=
  Upto.step up0 (n := 20) (by decide +kernel)
theorem up2 : Upto Lp tp lp 32 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 36 :=
  Upto.step up2 (n := 4) (by decide +kernel)
theorem up4 : Upto Lp tp lp 41 :=
  Upto.step up3 (n := 5) (by decide +kernel)
theorem up5 : Upto Lp tp lp 43 :=
  Upto.step up4 (n := 2) (by decide +kernel)
theorem up6 : Upto Lp tp lp 50 :=
  Upto.step up5 (n := 7) (by decide +kernel)
theorem up7 : Upto Lp tp lp 51 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem up8 : Upto Lp tp lp 57 :=
  Upto.step up7 (n := 6) (by decide +kernel)
def Lm : Lay := ⟨180,10,4,70⟩
def tm : List (List T) := [[⟨[[[.ofNat 4419725,.negSucc 1281882],[.negSucc 1638653,.ofNat 0,.ofNat 6641872],[.negSucc 19706677,.ofNat 0,.ofNat 0,.ofNat 15107924],[.ofNat 17429950],[.negSucc 15661646],[.ofNat 7581905],[.negSucc 1136737]],[[.ofNat 11134466,.negSucc 26567487,.ofNat 6641872],[.ofNat 53812267,.negSucc 68352788,.negSucc 53104733,.ofNat 15107924],[.ofNat 13798946,.negSucc 642478,.ofNat 6641872,.negSucc 44059653],[.ofNat 5397477,.negSucc 40089578],[.negSucc 14715050,.ofNat 37293403],[.ofNat 52190705,.negSucc 50156191],[.negSucc 40352928,.ofNat 31549322],[.ofNat 8228272,.negSucc 5819242]],[[.negSucc 44154929,.ofNat 181295088,.negSucc 90647543,.ofNat 15107924],[.ofNat 141721454,.negSucc 156153722,.ofNat 270999796,.negSucc 44059653],[.negSucc 258684259,.ofNat 224910944,.negSucc 119015414,.ofNat 108491208],[.ofNat 497159827,.negSucc 478212478,.ofNat 128555231],[.negSucc 637063248,.ofNat 660156886,.negSucc 197623058],[.ofNat 477806401,.negSucc 508906963,.ofNat 153760773],[.negSucc 289349064,.ofNat 345085537,.negSucc 112804290],[.ofNat 126314351,.negSucc 166667279,.ofNat 57441481],[.negSucc 22765109,.ofNat 30993382,.negSucc 10657966]],[[.negSucc 191024199],[.ofNat 442523697,.negSucc 597486958],[.negSucc 721159928,.ofNat 1393047481,.negSucc 607188702],[.ofNat 957852434,.negSucc 1899916644,.ofNat 1182538740,.negSucc 241012079],[.negSucc 893870410,.ofNat 1804545693,.negSucc 1131842025,.ofNat 235693005],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.ofNat 212398311],[.negSucc 674860862,.ofNat 594788255],[.ofNat 884678199,.negSucc 1668786045,.ofNat 688149717],[.negSucc 893870410,.ofNat 1804545693,.negSucc 1131842025,.ofNat 235693005],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.negSucc 101788262],[.ofNat 654552813,.negSucc 473812127],[.negSucc 878437388,.ofNat 1405416080,.negSucc 524653322],[.ofNat 765977035,.negSucc 1582530589,.ofNat 1028582042,.negSucc 223168231],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[.ofNat 17357880],[.negSucc 305364788,.ofNat 215839570],[.ofNat 689268573,.negSucc 985043630,.ofNat 340432325],[.negSucc 496388988,.ofNat 1026467395,.negSucc 674239927,.ofNat 147573697],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[.ofNat 52073640,.negSucc 37419374],[.negSucc 305364788,.ofNat 431679140,.negSucc 149586604],[.ofNat 264471951,.negSucc 548650877,.ofNat 366890358,.negSucc 81725435],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[],[.ofNat 52073640,.negSucc 74838749,.ofNat 26458033],[.negSucc 101788262,.ofNat 215839570,.negSucc 149586604,.ofNat 34504681],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]],[[],[],[],[.ofNat 17357880,.negSucc 37419374,.ofNat 26458033,.negSucc 6185999]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 75]],[[.ofNat 76],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,8⟩,⟨2,1,1,2,2,16⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,2⟩,⟨3,1,1,8,8,16⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,8⟩,⟨4,2,1,1,1,8⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,4,4,16⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,4⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,4⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,2⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,4⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 51 :=
  Upto.step um0 (n := 40) (by decide +kernel)
theorem um2 : Upto Lm tm lm 55 :=
  Upto.step um1 (n := 4) (by decide +kernel)
def Lr : Lay := ⟨92,1,4,40⟩
def tr : List (List T) := [[⟨[[[.ofNat 6065371,.negSucc 1281882]],[[.negSucc 30866043,.ofNat 0,.ofNat 13283744]],[[.ofNat 303299621,.negSucc 231130598,.negSucc 53104733,.ofNat 45323772]],[[.negSucc 794962843,.ofNat 798259226,.negSucc 13283743,.negSucc 88119307]],[[.ofNat 1292116941,.negSucc 1792460876,.ofNat 547493757,.ofNat 17843664]],[[.negSucc 1374826377,.ofNat 2379153020,.negSucc 1201093661,.ofNat 176238616]],[[.ofNat 1183496715,.negSucc 2369060639,.ofNat 1516955394,.negSucc 322023179]],[[.negSucc 610729577,.ofNat 1295037420,.negSucc 897519629,.ofNat 207028086]],[[.ofNat 121505160,.negSucc 261935624,.ofNat 185206231,.negSucc 43301999]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,4⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,8⟩]
theorem ur0 : Upto Lr tr lr 10 :=
  Upto.step Upto.zero (n := 10) (by decide +kernel)
def Ls : Lay := ⟨130,1,4,69⟩
def ts : List (List T) := [[⟨[[[.ofNat 2774079,.negSucc 1281882]],[[.ofNat 49857668,.negSucc 53134975,.ofNat 13283744]],[[.negSucc 341077202,.ofNat 462142729,.negSucc 234399821,.ofNat 45323772]],[[.ofNat 720831896,.negSucc 1005581677,.ofNat 515432104,.negSucc 88119307]],[[.negSucc 453454070,.ofNat 507669195,.negSucc 210515474,.ofNat 17843664]],[[.negSucc 511468097,.ofNat 1182460180,.negSucc 787037489,.ofNat 176238616]],[[.ofNat 1033819215,.negSucc 2157396375,.ofNat 1442723394,.negSucc 322023179]],[[.negSucc 610729577,.ofNat 1295037420,.negSucc 897519629,.ofNat 207028086]],[[.ofNat 121505160,.negSucc 261935624,.ofNat 185206231,.negSucc 43301999]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,2,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,16,1,64⟩,⟨5,0,1,4,1,64⟩,⟨6,0,1,16,1,64⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,1,1,32⟩,⟨9,0,1,1,1,32⟩]
theorem us0 : Upto Ls ts ls 6 :=
  Upto.step Upto.zero (n := 6) (by decide +kernel)
theorem us1 : Upto Ls ts ls 10 :=
  Upto.step us0 (n := 4) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 15107924000]],[[.negSucc 37417781999]],[[.negSucc 8794860999]],[[.ofNat 106408460784]],[[.negSucc 95420578999]],[[.negSucc 12200892999]],[[.ofNat 55797012000]],[[.negSucc 26684428999]],[[.ofNat 2706928000]],[[.ofNat 1030617000]],[[.negSucc 210537999]]],10,0,0,0⟩
theorem cert : FarCert v 76 78 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 10) (by decide +kernel) up8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 10) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 10) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 10) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨119,1,1,79⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert76
