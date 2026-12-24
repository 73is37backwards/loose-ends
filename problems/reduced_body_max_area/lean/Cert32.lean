module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.CertNear

@[expose] public section

/-! Generated certificate: largest gap `g` with `32 ≤ 32 cot (g / 2) ≤ 38`. -/

namespace ReducedBody.Cert32
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 43839619,.ofNat 256937,.negSucc 50881026,.ofNat 45896751,.ofNat 9441446,.negSucc 2210172],[.negSucc 2166744,.negSucc 12323481,.ofNat 55966564,.ofNat 6993143,.negSucc 171195921,.ofNat 61053792,.ofNat 0],[.ofNat 12137553,.negSucc 34603888,.negSucc 45212707,.ofNat 257571538,.negSucc 109557086,.ofNat 0,.ofNat 0],[.ofNat 6344033,.negSucc 4367204,.negSucc 86744357,.ofNat 47521765,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 3582925⟩
def Lp : Lay := ⟨182,9,4,67⟩
def tp : List (List T) := [[⟨[[[.ofNat 15284292,.negSucc 4999104],[.negSucc 23832239,.ofNat 48550212,.negSucc 12137552],[.negSucc 97043248,.negSucc 76128395,.ofNat 38064198,.negSucc 6344032],[.negSucc 1941894],[.ofNat 524953264],[.negSucc 220342816]],[[.ofNat 71008,.ofNat 0,.negSucc 12137552],[.ofNat 82539141,.negSucc 80648783,.ofNat 87190420,.negSucc 6344032],[.negSucc 11275830,.ofNat 148675028,.negSucc 38340782,.ofNat 4367205],[.ofNat 81566725,.negSucc 802365630],[.negSucc 226168501,.ofNat 507050205],[.ofNat 1574859792,.negSucc 946572071],[.negSucc 661028450,.ofNat 422733261]],[[.negSucc 23174318,.ofNat 0,.ofNat 0,.negSucc 6344032],[.ofNat 172687533,.negSucc 84582263,.negSucc 12137552,.ofNat 4367205],[.negSucc 209106602,.ofNat 78425176,.ofNat 86939736,.ofNat 67712259],[.negSucc 152014585,.ofNat 602486917,.negSucc 304207014],[.ofNat 1131473253,.negSucc 2551303333,.ofNat 981973236],[.negSucc 666854135,.ofNat 1436833671,.negSucc 536355856],[.ofNat 1574859792,.negSucc 1893144143,.ofNat 517804612],[.negSucc 661028450,.ofNat 845466522,.negSucc 252122381]],[[.ofNat 3309981],[.negSucc 239460182,.ofNat 89504965],[.ofNat 283406730,.ofNat 4738037,.negSucc 71482884],[.ofNat 1218199899,.negSucc 2483538351,.ofNat 1426060304,.negSucc 241200974],[.negSucc 642136163,.ofNat 1484552027,.negSucc 840562871,.ofNat 129463680],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[.ofNat 9072704],[.ofNat 230796190,.negSucc 112028974],[.negSucc 651332312,.ofNat 346303458,.negSucc 20894861],[.negSucc 642136163,.ofNat 1484552027,.negSucc 840562871,.ofNat 129463680],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[.negSucc 3191702],[.negSucc 140210047,.ofNat 83714080],[.ofNat 510269280,.negSucc 270361408,.ofNat 7702093],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[.ofNat 21415065,.negSucc 15495086],[.negSucc 318284351,.ofNat 178074304,.negSucc 2661535],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[],[.ofNat 184438071,.negSucc 163023005,.ofNat 33008208],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[],[],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 31]],[[.ofNat 32],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,16,16,4⟩,⟨1,0,1,16,16,8⟩,⟨1,1,1,16,16,8⟩,⟨2,0,1,4,4,4⟩,⟨2,1,1,4,4,8⟩,⟨2,2,1,1,1,2⟩,⟨3,0,1,4,4,32⟩,⟨3,1,1,4,4,8⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,4⟩,⟨4,0,2,8,16,16⟩,⟨4,1,1,4,4,8⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩]
theorem up0 : Upto Lp tp lp 1 :=
  Upto.step Upto.zero (n := 1) (by decide +kernel)
theorem up1 : Upto Lp tp lp 2 :=
  Upto.step up0 (n := 1) (by decide +kernel)
theorem up2 : Upto Lp tp lp 3 :=
  Upto.step up1 (n := 1) (by decide +kernel)
theorem up3 : Upto Lp tp lp 10 :=
  Upto.step up2 (n := 7) (by decide +kernel)
theorem up4 : Upto Lp tp lp 11 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 12 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 16 :=
  Upto.step up5 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨171,9,4,62⟩
def tm : List (List T) := [[⟨[[[.ofNat 15284292,.negSucc 4999104],[.ofNat 71008,.ofNat 0,.negSucc 12137552],[.negSucc 23174318,.ofNat 0,.ofNat 0,.negSucc 6344032],[.ofNat 3309981],[.ofNat 9072704],[.negSucc 3191702]],[[.negSucc 23832239,.ofNat 48550212,.negSucc 12137552],[.ofNat 82539141,.negSucc 80648783,.ofNat 87190420,.negSucc 6344032],[.ofNat 172687533,.negSucc 84582263,.negSucc 12137552,.ofNat 4367205],[.negSucc 239460182,.ofNat 89504965],[.ofNat 230796190,.negSucc 112028974],[.negSucc 140210047,.ofNat 83714080],[.ofNat 21415065,.negSucc 15495086]],[[.negSucc 97043248,.negSucc 76128395,.ofNat 38064198,.negSucc 6344032],[.negSucc 11275830,.ofNat 148675028,.negSucc 38340782,.ofNat 4367205],[.negSucc 209106602,.ofNat 78425176,.ofNat 86939736,.ofNat 67712259],[.ofNat 283406730,.ofNat 4738037,.negSucc 71482884],[.negSucc 651332312,.ofNat 346303458,.negSucc 20894861],[.ofNat 510269280,.negSucc 270361408,.ofNat 7702093],[.negSucc 318284351,.ofNat 178074304,.negSucc 2661535],[.ofNat 184438071,.negSucc 163023005,.ofNat 33008208]],[[.negSucc 1941894],[.ofNat 81566725,.negSucc 802365630],[.negSucc 152014585,.ofNat 602486917,.negSucc 304207014],[.ofNat 1218199899,.negSucc 2483538351,.ofNat 1426060304,.negSucc 241200974],[.negSucc 642136163,.ofNat 1484552027,.negSucc 840562871,.ofNat 129463680],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[.ofNat 524953264],[.negSucc 226168501,.ofNat 507050205],[.ofNat 1131473253,.negSucc 2551303333,.ofNat 981973236],[.negSucc 642136163,.ofNat 1484552027,.negSucc 840562871,.ofNat 129463680],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[.negSucc 220342816],[.ofNat 1574859792,.negSucc 946572071],[.negSucc 666854135,.ofNat 1436833671,.negSucc 536355856],[.ofNat 1427064279,.negSucc 2695509774,.ofNat 1499777848,.negSucc 253889040],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[.negSucc 661028450,.ofNat 422733261],[.ofNat 1574859792,.negSucc 1893144143,.ofNat 517804612],[.negSucc 662970345,.ofNat 1352516727,.negSucc 788478238,.ofNat 138198090],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[],[.negSucc 661028450,.ofNat 845466522,.negSucc 252122381],[.ofNat 524953264,.negSucc 946572071,.ofNat 517804612,.negSucc 86744357],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]],[[],[],[],[.negSucc 220342816,.ofNat 422733261,.negSucc 252122381,.ofNat 47521765]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 31]],[[.ofNat 32],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,16,16,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,16,16,2⟩,⟨2,0,1,1,1,1⟩,⟨2,1,1,1,1,2⟩,⟨2,2,1,1,1,2⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,1,1,1⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,4⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,1⟩,⟨4,2,1,1,1,2⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,4⟩]
theorem um0 : Upto Lm tm lm 15 :=
  Upto.step Upto.zero (n := 15) (by decide +kernel)
def Lr : Lay := ⟨80,1,4,31⟩
def tr : List (List T) := [[⟨[[[.ofNat 19617782,.negSucc 4999104]],[[.ofNat 49435944,.ofNat 0,.negSucc 24275105]],[[.negSucc 356659892,.ofNat 67764982,.ofNat 87190420,.negSucc 19032098]],[[.ofNat 41668364,.ofNat 95436712,.ofNat 24275106,.ofNat 8734410]],[[.ofNat 2181379781,.negSucc 2407096892,.ofNat 356896648,.ofNat 105776457]],[[.negSucc 1329824481,.ofNat 2028200820,.negSucc 632689135,.negSucc 17468819]],[[.ofNat 2624766320,.negSucc 4732860359,.ofNat 2589023060,.negSucc 433721789]],[[.negSucc 1322056901,.ofNat 2536399566,.negSucc 1512734291,.ofNat 285130590]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,2⟩,⟨4,0,1,1,1,4⟩]
theorem ur0 : Upto Lr tr lr 5 :=
  Upto.step Upto.zero (n := 5) (by decide +kernel)
def Ls : Lay := ⟨80,1,4,31⟩
def ts : List (List T) := [[⟨[[[.ofNat 10950802,.negSucc 4999104]],[[.negSucc 96958407,.ofNat 97100424,.negSucc 24275105]],[[.ofNat 220165871,.negSucc 361322921,.ofNat 163318816,.negSucc 19032098]],[[.ofNat 378936140,.negSucc 161452031,.negSucc 28131353,.ofNat 8734410]],[[.negSucc 1604908506,.ofNat 1735340003,.negSucc 684035647,.ofNat 105776457]],[[.ofNat 361108562,.ofNat 11221764,.negSucc 62427955,.negSucc 17468819]],[[.ofNat 2624766320,.negSucc 4732860359,.ofNat 2589023060,.negSucc 433721789]],[[.negSucc 1322056901,.ofNat 2536399566,.negSucc 1512734291,.ofNat 285130590]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,2⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,4⟩]
theorem us0 : Upto Ls ts ls 5 :=
  Upto.step Upto.zero (n := 5) (by decide +kernel)
def tt : T := ⟨[[[.negSucc 6344032999]],[[.negSucc 7770347999]],[[.ofNat 97126410000]],[[.ofNat 64523599784]],[[.negSucc 357377720999]],[[.ofNat 102307007000]],[[.ofNat 222076949000]],[[.negSucc 106950542999]],[[.negSucc 9441445999]],[[.ofNat 2210173000]]],9,0,0,0⟩
theorem cert : FarCert v 32 38 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 5) (by decide +kernel) up6 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 5) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 5) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 5) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨106,1,1,66⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert32
