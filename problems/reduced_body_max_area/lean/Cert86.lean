module

-- The import of another certificate only makes the build compile them one at a time (memory).
public import problems.reduced_body_max_area.lean.Far
public import problems.reduced_body_max_area.lean.Cert80

@[expose] public section

/-! Generated certificate: largest gap `g` with `86 ≤ 32 cot (g / 2) ≤ 92`. -/

namespace ReducedBody.Cert86
open Pack

def v : VP := ⟨[.ofNat 0,.ofNat 36494901,.negSucc 3076200,.negSucc 11849794,.ofNat 8295042,.negSucc 2402563,.ofNat 270320],[.negSucc 522519,.negSucc 714155,.ofNat 2699263,.negSucc 3939845,.ofNat 2429585,.negSucc 528656,.ofNat 0],[.negSucc 972004,.ofNat 3385636,.negSucc 216760,.negSucc 2013149,.ofNat 944433,.ofNat 0,.ofNat 0],[.negSucc 4044492,.negSucc 1936999,.ofNat 2429344,.negSucc 1151699,.ofNat 0,.ofNat 0,.ofNat 0],.ofNat 858067⟩
def Lp : Lay := ⟨180,9,4,68⟩
def tp : List (List T) := [[⟨[[[.ofNat 4134083,.negSucc 1193613],[.ofNat 553970,.negSucc 3888019,.ofNat 972005],[.negSucc 39474872,.ofNat 48533916,.negSucc 24266957,.ofNat 4044493],[.ofNat 13955127],[.negSucc 9274642],[.ofNat 2895110]],[[.negSucc 4762361,.ofNat 0,.ofNat 972005],[.ofNat 76072652,.negSucc 74397689,.ofNat 18035317,.ofNat 4044493],[.negSucc 7655002,.ofNat 11268510,.negSucc 10649994,.ofNat 1937000],[.negSucc 30631429,.negSucc 2461570],[.ofNat 44760491,.negSucc 15189946],[.negSucc 27823928,.ofNat 13743917],[.ofNat 8685330,.negSucc 5872622]],[[.negSucc 9809388,.ofNat 0,.ofNat 0,.ofNat 4044493],[.ofNat 13599417,.negSucc 12842533,.ofNat 972005,.ofNat 1937000],[.ofNat 75436919,.negSucc 93302948,.ofNat 39368945,.ofNat 9704135],[.ofNat 34758341,.negSucc 31364886,.ofNat 14616006],[.negSucc 49180715,.ofNat 8820775,.negSucc 3083248],[.ofNat 50550711,.negSucc 36252516,.ofNat 14393305],[.negSucc 27823928,.ofNat 27487834,.negSucc 9301181],[.ofNat 8685330,.negSucc 11745245,.ofNat 4399533]],[[.ofNat 2201435],[.negSucc 35041697,.ofNat 3028373],[.ofNat 5627493,.ofNat 24188449,.negSucc 15538193],[.ofNat 23107271,.negSucc 76732230,.ofNat 52208231,.negSucc 4845446],[.ofNat 47216661,.negSucc 44339986,.ofNat 29009311,.negSucc 9266099],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[.ofNat 443215],[.ofNat 30697219,.negSucc 12279258],[.negSucc 44386963,.ofNat 4540379,.ofNat 1801921],[.ofNat 47216661,.negSucc 44339986,.ofNat 29009311,.negSucc 9266099],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[.negSucc 465603],[.negSucc 10052988,.ofNat 5691317],[.ofNat 14317931,.ofNat 17542971,.negSucc 11049094],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[.ofNat 2792970,.negSucc 2094890],[.negSucc 336094,.negSucc 9716893,.ofNat 5274882],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[],[.negSucc 3059915,.ofNat 5852886,.negSucc 2510666],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[],[],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]]],8,8,3,0⟩],
  [⟨[[[],[.negSucc 1,.ofNat 1]],[],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 0,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 2,.ofNat 1]],[[.ofNat 1]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.negSucc 0,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 2,.negSucc 0]],[[.negSucc 1]],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[],[[.ofNat 0,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]],[[.negSucc 0]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 0,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 85]],[[.ofNat 86],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lp : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,8,8,4⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,8,8,4⟩,⟨2,1,1,1,1,8⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,2⟩,⟨3,2,1,1,1,1⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,2⟩,⟨4,2,1,16,16,8⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,16,16,8⟩,⟨5,3,1,1,1,4⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,16⟩,⟨6,3,1,8,8,16⟩,⟨6,4,1,1,1,2⟩,⟨6,5,1,1,1,2⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,4,4,8⟩,⟨7,4,1,1,1,2⟩,⟨7,5,1,1,1,2⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,2,2,4⟩,⟨8,4,1,1,1,2⟩,⟨8,5,1,1,1,2⟩,⟨8,6,1,1,1,4⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,4⟩,⟨9,5,1,1,1,4⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,2,2,4⟩,⟨10,5,1,1,1,8⟩,⟨10,6,1,1,1,8⟩,⟨10,7,1,1,1,16⟩,⟨10,8,1,1,1,16⟩,⟨10,9,1,1,1,16⟩,⟨10,10,1,1,1,16⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,2,2,16⟩,⟨11,5,1,1,1,16⟩,⟨11,6,1,1,1,8⟩,⟨11,7,1,1,1,16⟩,⟨11,8,1,1,1,16⟩,⟨11,9,1,1,1,16⟩,⟨11,10,1,1,1,16⟩,⟨11,11,1,1,1,16⟩]
theorem up0 : Upto Lp tp lp 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
theorem up1 : Upto Lp tp lp 17 :=
  Upto.step up0 (n := 5) (by decide +kernel)
theorem up2 : Upto Lp tp lp 23 :=
  Upto.step up1 (n := 6) (by decide +kernel)
theorem up3 : Upto Lp tp lp 31 :=
  Upto.step up2 (n := 8) (by decide +kernel)
theorem up4 : Upto Lp tp lp 71 :=
  Upto.step up3 (n := 40) (by decide +kernel)
theorem up5 : Upto Lp tp lp 78 :=
  Upto.step up4 (n := 7) (by decide +kernel)
def Lm : Lay := ⟨178,9,4,67⟩
def tm : List (List T) := [[⟨[[[.ofNat 4134083,.negSucc 1193613],[.negSucc 4762361,.ofNat 0,.ofNat 972005],[.negSucc 9809388,.ofNat 0,.ofNat 0,.ofNat 4044493],[.ofNat 2201435],[.ofNat 443215],[.negSucc 465603]],[[.ofNat 553970,.negSucc 3888019,.ofNat 972005],[.ofNat 76072652,.negSucc 74397689,.ofNat 18035317,.ofNat 4044493],[.ofNat 13599417,.negSucc 12842533,.ofNat 972005,.ofNat 1937000],[.negSucc 35041697,.ofNat 3028373],[.ofNat 30697219,.negSucc 12279258],[.negSucc 10052988,.ofNat 5691317],[.ofNat 2792970,.negSucc 2094890]],[[.negSucc 39474872,.ofNat 48533916,.negSucc 24266957,.ofNat 4044493],[.negSucc 7655002,.ofNat 11268510,.negSucc 10649994,.ofNat 1937000],[.ofNat 75436919,.negSucc 93302948,.ofNat 39368945,.ofNat 9704135],[.ofNat 5627493,.ofNat 24188449,.negSucc 15538193],[.negSucc 44386963,.ofNat 4540379,.ofNat 1801921],[.ofNat 14317931,.ofNat 17542971,.negSucc 11049094],[.negSucc 336094,.negSucc 9716893,.ofNat 5274882],[.negSucc 3059915,.ofNat 5852886,.negSucc 2510666]],[[.ofNat 13955127],[.negSucc 30631429,.negSucc 2461570],[.ofNat 34758341,.negSucc 31364886,.ofNat 14616006],[.ofNat 23107271,.negSucc 76732230,.ofNat 52208231,.negSucc 4845446],[.ofNat 47216661,.negSucc 44339986,.ofNat 29009311,.negSucc 9266099],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[.negSucc 9274642],[.ofNat 44760491,.negSucc 15189946],[.negSucc 49180715,.ofNat 8820775,.negSucc 3083248],[.ofNat 47216661,.negSucc 44339986,.ofNat 29009311,.negSucc 9266099],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[.ofNat 2895110],[.negSucc 27823928,.ofNat 13743917],[.ofNat 50550711,.negSucc 36252516,.ofNat 14393305],[.negSucc 34942857,.ofNat 25026263,.negSucc 12384430,.ofNat 3243539],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[.ofNat 8685330,.negSucc 5872622],[.negSucc 27823928,.ofNat 27487834,.negSucc 9301181],[.ofNat 22640457,.negSucc 26935192,.ofNat 18792838,.negSucc 5392099],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[],[.ofNat 8685330,.negSucc 11745245,.ofNat 4399533],[.negSucc 9274642,.ofNat 13743917,.negSucc 9301181,.ofNat 2429344],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]],[[],[],[],[.ofNat 2895110,.negSucc 5872622,.ofNat 4399533,.negSucc 1151699]]],8,8,3,0⟩],
  [⟨[[[],[.ofNat 0,.ofNat 1]],[[.negSucc 1]],[[],[.negSucc 1,.ofNat 1]]],2,1,1,1⟩],
  [⟨[[],[[.negSucc 1,.ofNat 1],[],[.negSucc 1,.ofNat 1]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]],[[.negSucc 0]],[[],[.negSucc 0,.ofNat 1]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.ofNat 1]],[[],[.negSucc 2,.ofNat 1],[],[.negSucc 0,.ofNat 1]]],1,3,1,1⟩],
  [⟨[[[],[.ofNat 0,.negSucc 0]],[],[[],[.ofNat 0,.negSucc 0]]],2,1,1,1⟩],
  [⟨[[[],[.negSucc 1]],[[.ofNat 2,.negSucc 0],[],[.ofNat 0,.negSucc 0]]],1,2,1,1⟩],
  [⟨[[[.negSucc 0]],[[],[.negSucc 0,.negSucc 0]],[[.ofNat 1]],[[],[.ofNat 1,.negSucc 0]]],3,1,1,1⟩],
  [⟨[[[.negSucc 0],[],[.negSucc 0]],[[],[.ofNat 1,.negSucc 0],[],[.ofNat 1,.negSucc 0]]],1,3,1,1⟩],
  [⟨[[[.negSucc 31],[.negSucc 85]],[[.ofNat 86],[.negSucc 31]]],1,1,0,1⟩],
  [⟨[[[],[.ofNat 1]],[[.negSucc 0]]],1,1,0,1⟩]]
def lm : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,16,16,1⟩,⟨1,1,1,1,1,1⟩,⟨2,0,1,4,4,4⟩,⟨2,1,1,1,1,4⟩,⟨2,2,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨3,1,1,16,16,4⟩,⟨3,2,1,1,1,2⟩,⟨3,3,1,1,1,1⟩,⟨4,0,1,1,1,1⟩,⟨4,1,1,16,16,4⟩,⟨4,2,1,16,16,8⟩,⟨4,3,1,1,1,2⟩,⟨4,4,1,1,1,2⟩,⟨5,0,1,1,1,1⟩,⟨5,1,1,1,1,1⟩,⟨5,2,1,8,8,32⟩,⟨5,3,1,1,1,8⟩,⟨5,4,1,1,1,2⟩,⟨5,5,1,1,1,2⟩,⟨6,0,1,1,1,1⟩,⟨6,1,1,1,1,1⟩,⟨6,2,1,8,8,16⟩,⟨6,3,1,8,8,32⟩,⟨6,4,1,1,1,4⟩,⟨6,5,1,1,1,4⟩,⟨6,6,1,1,1,4⟩,⟨7,0,1,1,1,1⟩,⟨7,1,1,1,1,1⟩,⟨7,2,1,1,1,1⟩,⟨7,3,1,4,4,16⟩,⟨7,4,1,1,1,8⟩,⟨7,5,1,1,1,8⟩,⟨7,6,1,1,1,4⟩,⟨7,7,1,1,1,8⟩,⟨8,0,1,1,1,1⟩,⟨8,1,1,1,1,1⟩,⟨8,2,1,1,1,1⟩,⟨8,3,1,2,2,8⟩,⟨8,4,1,1,1,8⟩,⟨8,5,1,1,1,8⟩,⟨8,6,1,1,1,8⟩,⟨8,7,1,1,1,8⟩,⟨8,8,1,1,1,8⟩,⟨9,0,1,1,1,1⟩,⟨9,1,1,1,1,1⟩,⟨9,2,1,1,1,1⟩,⟨9,3,1,1,1,1⟩,⟨9,4,1,1,1,8⟩,⟨9,5,1,1,1,8⟩,⟨9,6,1,1,1,8⟩,⟨9,7,1,1,1,8⟩,⟨9,8,1,1,1,8⟩,⟨9,9,1,1,1,8⟩,⟨10,0,1,1,1,1⟩,⟨10,1,1,1,1,1⟩,⟨10,2,1,1,1,1⟩,⟨10,3,1,1,1,1⟩,⟨10,4,1,1,1,4⟩,⟨10,5,1,1,1,8⟩,⟨10,6,1,1,1,8⟩,⟨10,7,1,1,1,8⟩,⟨10,8,1,1,1,8⟩,⟨10,9,1,1,1,8⟩,⟨10,10,1,1,1,16⟩,⟨11,0,1,1,1,1⟩,⟨11,1,1,1,1,1⟩,⟨11,2,1,1,1,1⟩,⟨11,3,1,1,1,1⟩,⟨11,4,1,1,1,4⟩,⟨11,5,1,1,1,4⟩,⟨11,6,1,1,1,8⟩,⟨11,7,1,1,1,8⟩,⟨11,8,1,1,1,8⟩,⟨11,9,1,1,1,8⟩,⟨11,10,1,1,1,16⟩,⟨11,11,1,1,1,16⟩]
theorem um0 : Upto Lm tm lm 11 :=
  Upto.step Upto.zero (n := 11) (by decide +kernel)
theorem um1 : Upto Lm tm lm 12 :=
  Upto.step um0 (n := 1) (by decide +kernel)
theorem um2 : Upto Lm tm lm 17 :=
  Upto.step um1 (n := 5) (by decide +kernel)
theorem um3 : Upto Lm tm lm 23 :=
  Upto.step um2 (n := 6) (by decide +kernel)
theorem um4 : Upto Lm tm lm 24 :=
  Upto.step um3 (n := 1) (by decide +kernel)
theorem um5 : Upto Lm tm lm 31 :=
  Upto.step um4 (n := 7) (by decide +kernel)
theorem um6 : Upto Lm tm lm 71 :=
  Upto.step um5 (n := 40) (by decide +kernel)
theorem um7 : Upto Lm tm lm 78 :=
  Upto.step um6 (n := 7) (by decide +kernel)
def Lr : Lay := ⟨87,1,4,37⟩
def tr : List (List T) := [[⟨[[[.ofNat 5179123,.negSucc 1193613]],[[.negSucc 6668099,.ofNat 0,.ofNat 1944010]],[[.ofNat 50931200,.negSucc 85553005,.ofNat 18035317,.ofNat 12133479]],[[.ofNat 49152408,.negSucc 16174939,.negSucc 1944009,.ofNat 3874000]],[[.negSucc 67730001,.negSucc 7384712,.ofNat 37256163,.negSucc 14562822]],[[.ofNat 73191168,.negSucc 60759787,.ofNat 31176022,.negSucc 7747999]],[[.negSucc 46373214,.ofNat 68719585,.negSucc 46505909,.ofNat 12146720]],[[.ofNat 17370660,.negSucc 35235737,.ofNat 26397198,.negSucc 6910199]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def lr : List Tile := [⟨0,0,1,1,1,1⟩,⟨1,0,1,1,1,1⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,1,1,2⟩,⟨5,0,1,1,1,2⟩,⟨6,0,1,1,1,4⟩,⟨7,0,1,1,1,8⟩,⟨8,0,1,1,1,8⟩,⟨9,0,1,1,1,16⟩,⟨10,0,1,1,1,16⟩,⟨11,0,1,1,1,16⟩]
theorem ur0 : Upto Lr tr lr 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
def Ls : Lay := ⟨116,1,4,60⟩
def ts : List (List T) := [[⟨[[[.ofNat 3089043,.negSucc 1193613]],[[.negSucc 1748683,.negSucc 7776039,.ofNat 1944010]],[[.negSucc 13890751,.ofNat 38599914,.negSucc 30498598,.ofNat 12133479]],[[.ofNat 11883112,.ofNat 28578972,.negSucc 25188009,.ofNat 3874000]],[[.negSucc 12754333,.negSucc 81794168,.ofNat 66408291,.negSucc 14562822]],[[.ofNat 49700676,.negSucc 25563523,.ofNat 17355622,.negSucc 7747999]],[[.negSucc 46373214,.ofNat 68719585,.negSucc 46505909,.ofNat 12146720]],[[.ofNat 17370660,.negSucc 35235737,.ofNat 26397198,.negSucc 6910199]]],7,0,3,0⟩],
  [⟨[[[.negSucc 0]],[],[[.negSucc 0,.ofNat 1]]],2,0,1,1⟩],
  [⟨[[[.negSucc 0]],[],[[.ofNat 1,.negSucc 0]]],2,0,1,1⟩]]
def ls : List Tile := [⟨0,0,1,1,1,2⟩,⟨1,0,1,1,1,2⟩,⟨2,0,1,1,1,1⟩,⟨3,0,1,1,1,1⟩,⟨4,0,1,4,1,8⟩,⟨5,0,1,16,1,64⟩,⟨6,0,1,4,1,128⟩,⟨7,0,1,1,1,32⟩,⟨8,0,1,1,1,16⟩,⟨9,0,1,1,1,16⟩,⟨10,0,1,1,1,16⟩,⟨11,0,1,1,1,16⟩]
theorem us0 : Upto Ls ts ls 12 :=
  Upto.step Upto.zero (n := 12) (by decide +kernel)
def tt : T := ⟨[[[.ofNat 4044493000]],[[.ofNat 2909005000]],[[.negSucc 37130757999]],[[.ofNat 56591791784]],[[.negSucc 37181013999]],[[.ofNat 6071614000]],[[.ofNat 9420210000]],[[.negSucc 7766384999]],[[.ofNat 2402564000]],[[.negSucc 270319999]]],9,0,0,0⟩
theorem cert : FarCert v 86 92 (fun _ => []) where
  hl := by norm_num
  k0 := by decide
  v0 := by decide
  gap := by
    rintro σ (rfl | rfl)
    · exact gap_of (n := 12) (by decide +kernel) up5 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact gap_of (n := 12) (by decide +kernel) um7 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  hjb := by
    rintro r (rfl | rfl)
    · exact hjb_of (n := 12) (by decide +kernel) ur0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
    · exact hjb_of (n := 12) (by decide +kernel) us0 (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
  start := start_of (L := ⟨111,1,1,73⟩) (t := tt) (m := 1) (n := 6) (by decide +kernel) (by decide +kernel) (by norm_num)

end ReducedBody.Cert86
