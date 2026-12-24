module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert60

@[expose] public section

/-! Generated certificate: largest gap `g` with `62 ≤ 32 cot (g / 2) ≤ 64`. -/

namespace ReducedBody.Cert62
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 37949283,.negSucc 10594214,.ofNat 22079200,.negSucc 52312393,.ofNat 48287229,.negSucc 20029973,.ofNat 3185538],[.negSucc 1014220,.ofNat 16998730,.negSucc 99980120,.ofNat 204584173,.negSucc 187918264,.ofNat 79823801,.negSucc 12958358,.ofNat 0],[.negSucc 5556471,.ofNat 55791586,.negSucc 149840128,.ofNat 164814037,.negSucc 74935633,.ofNat 11586206,.ofNat 0,.ofNat 0],[.negSucc 9070639,.ofNat 29453162,.negSucc 50224610,.ofNat 24690750,.negSucc 1936252,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 1660292⟩
def Lp : Lay := ⟨209,10,4,79⟩
def tp : List (List T) := [[⟨[[[.ofNat 6701214,.negSucc 2306362],[.negSucc 10923528,.negSucc 22225887,.ofNat 5556472],[.ofNat 114356427,.ofNat 108847680,.negSucc 54423839,.ofNat 9070640],[.negSucc 436189857],[.ofNat 451244142],[.negSucc 199480158],[.ofNat 29666356]],[[.ofNat 848043,.ofNat 0,.ofNat 5556472],[.ofNat 89278711,.negSucc 91665263,.negSucc 49449073,.ofNat 9070640],[.negSucc 277786924,.ofNat 245071759,.ofNat 182275444,.negSucc 29453161],[.ofNat 1012008783,.negSucc 906995384],[.negSucc 1508049732,.ofNat 896391236],[.ofNat 1383398782,.negSucc 710159701],[.negSucc 598440476,.ofNat 303767319],[.ofNat 88999068,.negSucc 41939529]],[[.negSucc 31179974,.ofNat 0,.ofNat 0,.ofNat 9070640],[.ofNat 36130567,.negSucc 850812,.ofNat 5556472,.negSucc 29453161],[.ofNat 436576125,.negSucc 486182475,.ofNat 55404894,.ofNat 77436531],[.negSucc 1607497983,.ofNat 2137862418,.negSucc 630963585],[.ofNat 1944163423,.negSucc 2524150471,.ofNat 731374211],[.negSucc 1907010050,.ofNat 2096549791,.negSucc 536215382],[.ofNat 1442731494,.negSucc 1462258933,.ofNat 350277800],[.negSucc 598440476,.ofNat 607534638,.negSucc 149007883],[.ofNat 88999068,.negSucc 83879059,.ofNat 17394965]],[[.ofNat 31884812],[.negSucc 69435748,.negSucc 24572892],[.negSucc 400950175,.ofNat 513111126,.negSucc 129381141],[.ofNat 2020001943,.negSucc 2834369353,.ofNat 1246423525,.negSucc 179822005],[.negSucc 1940159467,.ofNat 2717285382,.negSucc 1167178968,.ofNat 162431736],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.negSucc 25041609],[.ofNat 110627011,.negSucc 2711815],[.ofNat 189171493,.negSucc 304254599,.ofNat 62637521],[.negSucc 1940159467,.ofNat 2717285382,.negSucc 1167178968,.ofNat 162431736],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.ofNat 9548943],[.negSucc 66130237,.negSucc 4558729],[.negSucc 125730680,.ofNat 251430795,.negSucc 63207410],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.negSucc 122867],[.ofNat 20597263,.ofNat 4024783],[.ofNat 36711290,.negSucc 107492557,.ofNat 25695098],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[.negSucc 9179191,.ofNat 4405294],[.ofNat 9094161,.ofNat 11503102,.negSucc 863383],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[],[.ofNat 5120008,.negSucc 14299199,.ofNat 5777447],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[],[],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]]],9,9,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 61]],[[.ofNat 62],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,1,1,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,8⟩,⟨2,1,1,8,8,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,8,8,16⟩,⟨3,1,1,8,8,16⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,8,8,32⟩,⟨4,2,1,1,1,1⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,8,8,2⟩,⟨5,2,1,1,1,2⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,8⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,4,4,8⟩,⟨6,3,1,1,1,8⟩,⟨6,4,1,1,1,16⟩,⟨6,5,1,1,1,16⟩,⟨6,6,1,2,2,32⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,4,4,16,32⟩,⟨7,3,1,1,1,16⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,32⟩,⟨7,7,1,1,1,32⟩]
theorem up0 : Upto Lp tp lp 7 :=
  Upto.step Upto.zero (n := 7) (by decide +kernel)
theorem up1 : Upto Lp tp lp 11 :=
  Upto.step up0 (n := 4) (by decide +kernel)
theorem up2 : Upto Lp tp lp 16 :=
  Upto.step up1 (n := 5) (by decide +kernel)
theorem up3 : Upto Lp tp lp 30 :=
  Upto.step up2 (n := 14) (by decide +kernel)
theorem up4 : Upto Lp tp lp 31 :=
  Upto.step up3 (n := 1) (by decide +kernel)
theorem up5 : Upto Lp tp lp 32 :=
  Upto.step up4 (n := 1) (by decide +kernel)
theorem up6 : Upto Lp tp lp 33 :=
  Upto.step up5 (n := 1) (by decide +kernel)
theorem up7 : Upto Lp tp lp 35 :=
  Upto.step up6 (n := 2) (by decide +kernel)
theorem up8 : Upto Lp tp lp 39 :=
  Upto.step up7 (n := 4) (by decide +kernel)
def Lm : Lay := ⟨201,10,4,81⟩
def tm : List (List T) := [[⟨[[[.ofNat 6701214,.negSucc 2306362],[.ofNat 848043,.ofNat 0,.ofNat 5556472],[.negSucc 31179974,.ofNat 0,.ofNat 0,.ofNat 9070640],[.ofNat 31884812],[.negSucc 25041609],[.ofNat 9548943],[.negSucc 122867]],[[.negSucc 10923528,.negSucc 22225887,.ofNat 5556472],[.ofNat 89278711,.negSucc 91665263,.negSucc 49449073,.ofNat 9070640],[.ofNat 36130567,.negSucc 850812,.ofNat 5556472,.negSucc 29453161],[.negSucc 69435748,.negSucc 24572892],[.ofNat 110627011,.negSucc 2711815],[.negSucc 66130237,.negSucc 4558729],[.ofNat 20597263,.ofNat 4024783],[.negSucc 9179191,.ofNat 4405294]],[[.ofNat 114356427,.ofNat 108847680,.negSucc 54423839,.ofNat 9070640],[.negSucc 277786924,.ofNat 245071759,.ofNat 182275444,.negSucc 29453161],[.ofNat 436576125,.negSucc 486182475,.ofNat 55404894,.ofNat 77436531],[.negSucc 400950175,.ofNat 513111126,.negSucc 129381141],[.ofNat 189171493,.negSucc 304254599,.ofNat 62637521],[.negSucc 125730680,.ofNat 251430795,.negSucc 63207410],[.ofNat 36711290,.negSucc 107492557,.ofNat 25695098],[.ofNat 9094161,.ofNat 11503102,.negSucc 863383],[.ofNat 5120008,.negSucc 14299199,.ofNat 5777447]],[[.negSucc 436189857],[.ofNat 1012008783,.negSucc 906995384],[.negSucc 1607497983,.ofNat 2137862418,.negSucc 630963585],[.ofNat 2020001943,.negSucc 2834369353,.ofNat 1246423525,.negSucc 179822005],[.negSucc 1940159467,.ofNat 2717285382,.negSucc 1167178968,.ofNat 162431736],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.ofNat 451244142],[.negSucc 1508049732,.ofNat 896391236],[.ofNat 1944163423,.negSucc 2524150471,.ofNat 731374211],[.negSucc 1940159467,.ofNat 2717285382,.negSucc 1167178968,.ofNat 162431736],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.negSucc 199480158],[.ofNat 1383398782,.negSucc 710159701],[.negSucc 1907010050,.ofNat 2096549791,.negSucc 536215382],[.ofNat 1629653041,.negSucc 2369254318,.ofNat 1081652011,.negSucc 165553231],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[.ofNat 29666356],[.negSucc 598440476,.ofNat 303767319],[.ofNat 1442731494,.negSucc 1462258933,.ofNat 350277800],[.negSucc 1034630334,.ofNat 1503925874,.negSucc 685223266,.ofNat 103525412],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[.ofNat 88999068,.negSucc 41939529],[.negSucc 598440476,.ofNat 607534638,.negSucc 149007883],[.ofNat 540243210,.negSucc 794038761,.ofNat 367672765,.negSucc 56033369],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[],[.ofNat 88999068,.negSucc 83879059,.ofNat 17394965],[.negSucc 199480158,.ofNat 303767319,.negSucc 149007883,.ofNat 24690750],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]],[[],[],[],[.ofNat 29666356,.negSucc 41939529,.ofNat 17394965,.negSucc 1936252]]],9,9,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 61]],[[.ofNat 62],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,2,2,1⟩,⟨1,0,1,2,2,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,32,32,1⟩,⟨2,1,1,1,1,1⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,4,4,2⟩,⟨3,1,1,1,1,4⟩,⟨3,2,1,1,1,4⟩,⟨3,3,1,1,1,2⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,1,1,16⟩,⟨4,2,1,1,1,4⟩,⟨4,3,1,1,1,4⟩,⟨4,4,1,1,1,4⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,4⟩,⟨5,2,1,1,1,4⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,4⟩,⟨5,5,1,1,1,8⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,1,1,2⟩,⟨6,3,1,1,1,4⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,32⟩,⟨6,6,1,2,2,32⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,2,2,8⟩,⟨7,3,1,1,1,4⟩,⟨7,4,1,1,1,16⟩,⟨7,5,1,1,1,16⟩,⟨7,6,1,1,1,32⟩,⟨7,7,1,1,1,32⟩]
theorem um0 : Upto Lm tm lm 36 :=
  Upto.step Upto.zero (n := 36) (by decide +kernel)
def Lr : Lay := ⟨127,1,4,62⟩
def tr : List (List T) := [[⟨[[[.ofNat 8729656,.negSucc 2306362]],[[.negSucc 66298833,.ofNat 0,.ofNat 11112944]],[[.ofNat 636603161,.negSucc 310218881,.negSucc 49449073,.ofNat 27211920]],[[.negSucc 1811058265,.ofNat 1241471182,.negSucc 11112943,.negSucc 58906323]],[[.ofNat 2816985351,.negSucc 2720986154,.ofNat 564498388,.ofNat 23012691]],[[.negSucc 2941640385,.ofNat 3585564944,.negSucc 1250814227,.ofNat 117812648]],[[.ofNat 2463885202,.negSucc 3550798509,.ofNat 1629624245,.negSucc 253059307]],[[.negSucc 1196880953,.ofNat 1822603914,.negSucc 894047303,.ofNat 148144500]],[[.ofNat 207664492,.negSucc 293576709,.ofNat 121764755,.negSucc 13553770]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,4⟩,⟨4,0,1,1,1,4⟩,⟨5,0,1,1,1,8⟩,⟨6,0,1,2,1,16⟩,⟨7,0,1,8,1,128⟩]
theorem ur0 : Upto Lr tr lr 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def Ls : Lay := ⟨130,1,4,69⟩
def ts : List (List T) := [[⟨[[[.ofNat 4672772,.negSucc 2306362]],[[.ofNat 46147862,.negSucc 44451775,.ofNat 11112944]],[[.negSucc 318497690,.ofNat 353809166,.negSucc 158296753,.ofNat 27211920]],[[.ofNat 559437402,.negSucc 664125737,.ofNat 342325000,.negSucc 58906323]],[[.ofNat 144104663,.negSucc 197083194,.negSucc 38196943,.ofNat 23012691]],[[.negSucc 1726571109,.ofNat 2393501872,.negSucc 954525227,.ofNat 117812648]],[[.ofNat 2296127082,.negSucc 3411638789,.ofNat 1606389209,.negSucc 253059307]],[[.negSucc 1196880953,.ofNat 1822603914,.negSucc 894047303,.ofNat 148144500]],[[.ofNat 207664492,.negSucc 293576709,.ofNat 121764755,.negSucc 13553770]]],8,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,2,1,4⟩,⟨3,0,1,2,1,16⟩,⟨4,0,1,1,1,8⟩,⟨5,0,1,4,1,8⟩,⟨6,0,1,16,1,64⟩,⟨7,0,1,1,1,64⟩]
theorem us0 : Upto Ls ts ls 8 :=
  Upto.step Upto.zero (n := 8) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 9070640000]],[[.negSucc 23896689999]],[[.negSucc 34786601999]],[[.ofNat 162659823784]],[[.negSucc 100846945999]],[[.negSucc 119054323999]],[[.ofNat 154252859000]],[[.negSucc 27511406999]],[[.negSucc 35328869999]],[[.ofNat 20029974000]],[[.negSucc 3185537999]]],10,0,0,0⟩
theorem cert : FarCert v 62 64 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 8) (by decide +kernel) up8 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 8) (by decide +kernel) um0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 8) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 8) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨118,1,1,77⟩) (t := tt) (m := 1) (n := 2) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert62
