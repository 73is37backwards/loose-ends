module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert66

@[expose] public section

/-! Generated certificate: largest gap `g` with `68 ≤ 32 cot (g / 2) ≤ 69`. -/

namespace ReducedBody.Cert68
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 38248479,.negSucc 14620727,.ofNat 29248541,.negSucc 56337883,.ofNat 47669330,.negSucc 18682959,.ofNat 2821634],[.negSucc 1761271,.ofNat 24196891,.negSucc 118445702,.ofNat 226120646,.negSucc 202426768,.ofNat 85750749,.negSucc 13989024,.ofNat 0],[.negSucc 9447327,.ofNat 77129901,.negSucc 197619610,.ofNat 221085343,.negSucc 109364212,.ofNat 19755321,.ofNat 0,.ofNat 0],[.negSucc 14638653,.ofNat 54483877,.negSucc 91883388,.ofNat 55853504,.negSucc 10539060,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1434126⟩
def Lp : Lay := ⟨212,10,4,80⟩
def tp : List (List T) := [[⟨[[[.ofNat 5801027,.negSucc 1106979],[.negSucc 10475634,.negSucc 37789311,.ofNat 9447328],[.ofNat 122353567,.ofNat 175663848,.negSucc 87831923,.ofNat 14638654],[.negSucc 534562017],[.ofNat 563064831],[.negSucc 269651425],[.ofNat 47105041]],[[.ofNat 128835,.ofNat 0,.ofNat 9447328],[.ofNat 77532300,.negSucc 82054210,.negSucc 87491430,.ofNat 14638654],[.negSucc 205696530,.ofNat 136307210,.ofNat 336350590,.negSucc 54483876],[.ofNat 1281453228,.negSucc 1236869088],[.negSucc 1873337479,.ofNat 1256851186],[.ofNat 1736299534,.negSucc 1005364471],[.negSucc 808954277,.ofNat 472039687],[.ofNat 141315123,.negSucc 85116849]],[[.negSucc 26705914,.ofNat 0,.ofNat 0,.ofNat 14638654],[.ofNat 27762953,.negSucc 364709,.ofNat 9447328,.negSucc 54483876],[.ofNat 220868561,.negSucc 252247810,.negSucc 42073944,.ofNat 135799351],[.negSucc 2018132320,.ofNat 2912657278,.negSucc 1008514536],[.ofNat 2454687931,.negSucc 3479102649,.ofNat 1165889387],[.negSucc 2412640331,.ofNat 2985742059,.negSucc 914920691],[.ofNat 1830509616,.negSucc 2095845793,.ofNat 599480518],[.negSucc 808954277,.ofNat 944079374,.negSucc 276924724],[.ofNat 141315123,.negSucc 170233699,.ofNat 51372504]],[[.ofNat 26647028],[.negSucc 17657003,.negSucc 44008112],[.negSucc 40836226,.ofNat 106534426,.negSucc 19586988],[.ofNat 2531120366,.negSucc 3867462504,.ofNat 1938271055,.negSucc 330105189],[.negSucc 2460905278,.ofNat 3813645105,.negSucc 1923435228,.ofNat 331012143],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.negSucc 25555484],[.ofNat 35666384,.ofNat 28915890],[.negSucc 249809530,.ofNat 221092242,.negSucc 87777570],[.negSucc 2460905278,.ofNat 3813645105,.negSucc 1923435228,.ofNat 331012143],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.ofNat 13557080],[.ofNat 5386046,.negSucc 42001815],[.ofNat 264681566,.negSucc 236483856,.ofNat 82224618],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.negSucc 1951130],[.negSucc 28494429,.ofNat 34582835],[.negSucc 215475643,.ofNat 223054994,.negSucc 78288547],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[.ofNat 6337739,.negSucc 6095565],[.ofNat 135125096,.negSucc 163619525,.ofNat 58196299],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[],[.negSucc 28918576,.ofNat 35256316,.negSucc 11861861],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[],[],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 67]],[[.ofNat 68],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,16⟩,⟨2,1,1,1,1,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,4⟩,⟨3,1,4,4,16,32⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,4,4,16,32⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,16⟩,⟨5,2,1,8,8,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,4⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,8⟩,⟨6,5,1,1,1,8⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,16⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,4,4,16,32⟩,⟨8,4,1,1,1,32⟩,⟨8,5,1,1,1,16⟩,⟨8,6,1,1,1,16⟩,⟨8,7,1,2,2,32⟩,⟨8,8,1,8,8,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 8 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 9 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 10 :=
  Upto.step up2 (n := 1) (by decide +kernel)
theorem up4 : Upto Lp tp lp 14 :=
  Upto.step up3 (n := 4) (by decide +kernel)
theorem up5 : Upto Lp tp lp 15 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 16 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 17 :=
  Upto.step up6 (n := 1) (by decide +kernel)
theorem up8 : Upto Lp tp lp 22 :=
  Upto.step up7 (n := 5) (by decide +kernel)
theorem up9 : Upto Lp tp lp 45 :=
  Upto.step up8 (n := 23) (by decide +kernel)
theorem up10 : Upto Lp tp lp 46 :=
  Upto.step up9 (n := 1) (by decide +kernel)
theorem up11 : Upto Lp tp lp 47 :=
  Upto.step up10 (n := 1) (by decide +kernel)
theorem up12 : Upto Lp tp lp 48 :=
  Upto.step up11 (n := 1) (by decide +kernel)
theorem up13 : Upto Lp tp lp 49 :=
  Upto.step up12 (n := 1) (by decide +kernel)
theorem up14 : Upto Lp tp lp 53 :=
  Upto.step up13 (n := 4) (by decide +kernel)
theorem up15 : Upto Lp tp lp 54 :=
  Upto.step up14 (n := 1) (by decide +kernel)
def Lm : Lay := ⟨201,10,4,72⟩
def tm : List (List T) := [[⟨[[[.ofNat 5801027,.negSucc 1106979],[.ofNat 128835,.ofNat 0,.ofNat 9447328],[.negSucc 26705914,.ofNat 0,.ofNat 0,.ofNat 14638654],[.ofNat 26647028],[.negSucc 25555484],[.ofNat 13557080],[.negSucc 1951130]],[[.negSucc 10475634,.negSucc 37789311,.ofNat 9447328],[.ofNat 77532300,.negSucc 82054210,.negSucc 87491430,.ofNat 14638654],[.ofNat 27762953,.negSucc 364709,.ofNat 9447328,.negSucc 54483876],[.negSucc 17657003,.negSucc 44008112],[.ofNat 35666384,.ofNat 28915890],[.ofNat 5386046,.negSucc 42001815],[.negSucc 28494429,.ofNat 34582835],[.ofNat 6337739,.negSucc 6095565]],[[.ofNat 122353567,.ofNat 175663848,.negSucc 87831923,.ofNat 14638654],[.negSucc 205696530,.ofNat 136307210,.ofNat 336350590,.negSucc 54483876],[.ofNat 220868561,.negSucc 252247810,.negSucc 42073944,.ofNat 135799351],[.negSucc 40836226,.ofNat 106534426,.negSucc 19586988],[.negSucc 249809530,.ofNat 221092242,.negSucc 87777570],[.ofNat 264681566,.negSucc 236483856,.ofNat 82224618],[.negSucc 215475643,.ofNat 223054994,.negSucc 78288547],[.ofNat 135125096,.negSucc 163619525,.ofNat 58196299],[.negSucc 28918576,.ofNat 35256316,.negSucc 11861861]],[[.negSucc 534562017],[.ofNat 1281453228,.negSucc 1236869088],[.negSucc 2018132320,.ofNat 2912657278,.negSucc 1008514536],[.ofNat 2531120366,.negSucc 3867462504,.ofNat 1938271055,.negSucc 330105189],[.negSucc 2460905278,.ofNat 3813645105,.negSucc 1923435228,.ofNat 331012143],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.ofNat 563064831],[.negSucc 1873337479,.ofNat 1256851186],[.ofNat 2454687931,.negSucc 3479102649,.ofNat 1165889387],[.negSucc 2460905278,.ofNat 3813645105,.negSucc 1923435228,.ofNat 331012143],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.negSucc 269651425],[.ofNat 1736299534,.negSucc 1005364471],[.negSucc 2412640331,.ofNat 2985742059,.negSucc 914920691],[.ofNat 2069972415,.negSucc 3332714882,.ofNat 1765369905,.negSucc 321906003],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[.ofNat 47105041],[.negSucc 808954277,.ofNat 472039687],[.ofNat 1830509616,.negSucc 2095845793,.ofNat 599480518],[.negSucc 1343516295,.ofNat 2200930560,.negSucc 1191845416,.ofNat 222044389],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[.ofNat 141315123,.negSucc 85116849],[.negSucc 808954277,.ofNat 944079374,.negSucc 276924724],[.ofNat 704379954,.negSucc 1175598171,.ofNat 650853022,.negSucc 123500571],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[],[.ofNat 141315123,.negSucc 170233699,.ofNat 51372504],[.negSucc 269651425,.ofNat 472039687,.negSucc 276924724,.ofNat 55853504],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]],[[],[],[],[.ofNat 47105041,.negSucc 85116849,.ofNat 51372504,.negSucc 10539060]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 67]],[[.ofNat 68],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,2,2,2⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,16,16,1⟩,⟨2,1,1,2,2,2⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,2,2,4⟩,⟨3,1,1,4,4,2⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,4,4,16⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,2,2,16⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,4⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,8⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,8⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,8⟩,⟨7,3,1,1,1,2⟩,⟨7,4,1,1,1,4⟩,⟨7,5,1,1,1,4⟩,⟨7,6,1,1,1,8⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,1,1,2⟩,⟨8,4,1,1,1,4⟩,⟨8,5,1,1,1,4⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,16⟩,⟨8,8,1,8,8,32⟩]
theorem um0 : Upto Lm tm lm 40 :=
  Upto.step Upto.zero (n := 40) (by decide +kernel)
theorem um1 : Upto Lm tm lm 44 :=
  Upto.step um0 (n := 4) (by decide +kernel)
theorem um2 : Upto Lm tm lm 45 :=
  Upto.step um1 (n := 1) (by decide +kernel)
def Lr : Lay := ⟨128,1,4,63⟩
def tr : List (List T) := [[⟨[[[.ofNat 9323571,.negSucc 1106979]],[[.negSucc 96529893,.ofNat 0,.ofNat 18894656]],[[.ofNat 794820832,.negSucc 388359854,.negSucc 87491430,.ofNat 43915962]],[[.negSucc 2234777965,.ofNat 1655806092,.negSucc 18894655,.negSucc 108967753]],[[.ofNat 3533712552,.negSucc 3710607266,.ofNat 859873099,.ofNat 47967427]],[[.negSucc 3756156627,.ofNat 5027404744,.negSucc 1998134417,.ofNat 217935508]],[[.ofNat 3145059442,.negSucc 5026822359,.ofNat 2637795062,.negSucc 469956005]],[[.negSucc 1617908555,.ofNat 2832238122,.negSucc 1661548349,.ofNat 335121024]],[[.ofNat 329735287,.negSucc 595817949,.ofNat 359607528,.negSucc 73773426]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,4⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,16⟩,⟨8,0,1,8,1,128⟩]
theorem ur0 : Upto Lr tr lr 9 :=
  Upto.step Upto.zero (n := 9) (by decide +kernel)
def Ls : Lay := ⟨133,1,4,71⟩
def ts : List (List T) := [[⟨[[[.ofNat 2278483,.negSucc 1106979]],[[.ofNat 75836294,.negSucc 75578623,.ofNat 18894656]],[[.negSucc 471665035,.ofNat 580007049,.negSucc 263155278,.ofNat 43915962]],[[.ofNat 904468030,.negSucc 1232763843,.ofNat 634911868,.negSucc 108967753]],[[.negSucc 147277935,.ofNat 263276813,.negSucc 242727568,.ofNat 47967427]],[[.negSucc 1867997879,.ofNat 2812006944,.negSucc 1327892369,.ofNat 217935508]],[[.ofNat 2804592042,.negSucc 4615842327,.ofNat 2511326330,.negSucc 469956005]],[[.negSucc 1617908555,.ofNat 2832238122,.negSucc 1661548349,.ofNat 335121024]],[[.ofNat 329735287,.negSucc 595817949,.ofNat 359607528,.negSucc 73773426]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,4⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,4,1,64⟩,⟨4,0,1,1,1,16⟩,⟨5,0,1,8,1,32⟩,⟨6,0,1,8,1,128⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,16,1,64⟩]
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
theorem us1 : Upto Ls ts ls 9 :=
  Upto.step us0 (n := 1) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 14638654000]],[[.negSucc 45036548999]],[[.negSucc 14171419999]],[[.ofNat 172078390784]],[[.negSucc 130349057999]],[[.negSucc 102135704999]],[[.ofNat 153422907000]],[[.negSucc 29412864999]],[[.negSucc 33680304999]],[[.ofNat 18682960000]],[[.negSucc 2821633999]]],10,0,0,0⟩
theorem cert : FarCert v 68 69 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 9) (by decide +kernel) up15 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 9) (by decide +kernel) um2 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 9) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 9) (by decide +kernel) us1 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,78⟩) (t := tt) (m := 1) (n := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert68
