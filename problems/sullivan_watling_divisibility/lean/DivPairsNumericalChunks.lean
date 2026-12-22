module

public import problems.sullivan_watling_divisibility.lean.DivPairsNumerical
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch0
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch1
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch2
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch3
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch4
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch5
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch6
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch7
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch8
public import problems.sullivan_watling_divisibility.lean.DivPairsNumBatch9

@[expose] public section
namespace DivPairsFast
 theorem kernel_chunk_eq (M skip s len : ℕ) : DivPairsFast.chunk M skip s len = DivPairsKernel.chunk M skip s len := rfl

set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c800_2 : chunk 800 0 2 20 = 458923496115594 := (kernel_chunk_eq 800 0 2 20).trans DivPairsKernel.c800_2
theorem c800_22 : chunk 800 0 22 20 = 21539038684435 := (kernel_chunk_eq 800 0 22 20).trans DivPairsKernel.c800_22
theorem c800_42 : chunk 800 0 42 20 = 7373334650942 := (kernel_chunk_eq 800 0 42 20).trans DivPairsKernel.c800_42
theorem c800_62 : chunk 800 0 62 20 = 3657800190477 := (kernel_chunk_eq 800 0 62 20).trans DivPairsKernel.c800_62
theorem c800_82 : chunk 800 0 82 20 = 2245229749499 := (kernel_chunk_eq 800 0 82 20).trans DivPairsKernel.c800_82
theorem c800_102 : chunk 800 0 102 20 = 1464875725584 := (kernel_chunk_eq 800 0 102 20).trans DivPairsKernel.c800_102
theorem c800_122 : chunk 800 0 122 20 = 1036921864118 := (kernel_chunk_eq 800 0 122 20).trans DivPairsKernel.c800_122
theorem c800_142 : chunk 800 0 142 20 = 773254737755 := (kernel_chunk_eq 800 0 142 20).trans DivPairsKernel.c800_142
theorem c800_162 : chunk 800 0 162 20 = 595353513931 := (kernel_chunk_eq 800 0 162 20).trans DivPairsKernel.c800_162
theorem c800_182 : chunk 800 0 182 20 = 463217735862 := (kernel_chunk_eq 800 0 182 20).trans DivPairsKernel.c800_182
theorem c800_202 : chunk 800 0 202 20 = 366140486755 := (kernel_chunk_eq 800 0 202 20).trans DivPairsKernel.c800_202
theorem c800_222 : chunk 800 0 222 20 = 312829171093 := (kernel_chunk_eq 800 0 222 20).trans DivPairsKernel.c800_222
theorem c800_242 : chunk 800 0 242 20 = 254422384532 := (kernel_chunk_eq 800 0 242 20).trans DivPairsKernel.c800_242
theorem c800_262 : chunk 800 0 262 20 = 214700542806 := (kernel_chunk_eq 800 0 262 20).trans DivPairsKernel.c800_262
theorem c800_282 : chunk 800 0 282 20 = 176505945004 := (kernel_chunk_eq 800 0 282 20).trans DivPairsKernel.c800_282
theorem c800_302 : chunk 800 0 302 20 = 156426224352 := (kernel_chunk_eq 800 0 302 20).trans DivPairsKernel.c800_302
theorem c800_322 : chunk 800 0 322 20 = 138177614461 := (kernel_chunk_eq 800 0 322 20).trans DivPairsKernel.c800_322
theorem c800_342 : chunk 800 0 342 20 = 123508019395 := (kernel_chunk_eq 800 0 342 20).trans DivPairsKernel.c800_342
theorem c800_362 : chunk 800 0 362 20 = 107989504828 := (kernel_chunk_eq 800 0 362 20).trans DivPairsKernel.c800_362
theorem c800_382 : chunk 800 0 382 20 = 98934326087 := (kernel_chunk_eq 800 0 382 20).trans DivPairsKernel.c800_382
theorem c800_402 : chunk 800 0 402 20 = 71418596254 := (kernel_chunk_eq 800 0 402 20).trans DivPairsKernel.c800_402
theorem c800_422 : chunk 800 0 422 20 = 63929785435 := (kernel_chunk_eq 800 0 422 20).trans DivPairsKernel.c800_422
theorem c800_442 : chunk 800 0 442 20 = 60654360398 := (kernel_chunk_eq 800 0 442 20).trans DivPairsKernel.c800_442
theorem c800_462 : chunk 800 0 462 20 = 54465526360 := (kernel_chunk_eq 800 0 462 20).trans DivPairsKernel.c800_462
theorem c800_482 : chunk 800 0 482 20 = 49518421606 := (kernel_chunk_eq 800 0 482 20).trans DivPairsKernel.c800_482
theorem c800_502 : chunk 800 0 502 20 = 46905214125 := (kernel_chunk_eq 800 0 502 20).trans DivPairsKernel.c800_502
theorem c800_522 : chunk 800 0 522 20 = 42779584924 := (kernel_chunk_eq 800 0 522 20).trans DivPairsKernel.c800_522
theorem c800_542 : chunk 800 0 542 20 = 39156564861 := (kernel_chunk_eq 800 0 542 20).trans DivPairsKernel.c800_542
theorem c800_562 : chunk 800 0 562 20 = 37873521404 := (kernel_chunk_eq 800 0 562 20).trans DivPairsKernel.c800_562
theorem c800_582 : chunk 800 0 582 20 = 34947043760 := (kernel_chunk_eq 800 0 582 20).trans DivPairsKernel.c800_582
theorem c800_602 : chunk 800 0 602 20 = 32071555944 := (kernel_chunk_eq 800 0 602 20).trans DivPairsKernel.c800_602
theorem c800_622 : chunk 800 0 622 20 = 30592682583 := (kernel_chunk_eq 800 0 622 20).trans DivPairsKernel.c800_622
theorem c800_642 : chunk 800 0 642 20 = 28847897663 := (kernel_chunk_eq 800 0 642 20).trans DivPairsKernel.c800_642
theorem c800_662 : chunk 800 0 662 20 = 26358852668 := (kernel_chunk_eq 800 0 662 20).trans DivPairsKernel.c800_662
theorem c800_682 : chunk 800 0 682 20 = 25755619161 := (kernel_chunk_eq 800 0 682 20).trans DivPairsKernel.c800_682
theorem c800_702 : chunk 800 0 702 20 = 23778833048 := (kernel_chunk_eq 800 0 702 20).trans DivPairsKernel.c800_702
theorem c800_722 : chunk 800 0 722 20 = 22451949659 := (kernel_chunk_eq 800 0 722 20).trans DivPairsKernel.c800_722
theorem c800_742 : chunk 800 0 742 20 = 21856217776 := (kernel_chunk_eq 800 0 742 20).trans DivPairsKernel.c800_742
theorem c800_762 : chunk 800 0 762 20 = 20290635791 := (kernel_chunk_eq 800 0 762 20).trans DivPairsKernel.c800_762
theorem c800_782 : chunk 800 0 782 19 = 18142826652 := (kernel_chunk_eq 800 0 782 19).trans DivPairsKernel.c800_782
theorem c200_2 : chunk 200 7 2 20 = 422439445421071 := (kernel_chunk_eq 200 7 2 20).trans DivPairsKernel.c200_2
theorem c200_22 : chunk 200 7 22 20 = 18435161353279 := (kernel_chunk_eq 200 7 22 20).trans DivPairsKernel.c200_22
theorem c200_42 : chunk 200 7 42 20 = 5577772385718 := (kernel_chunk_eq 200 7 42 20).trans DivPairsKernel.c200_42
theorem c200_62 : chunk 200 7 62 20 = 2561118297986 := (kernel_chunk_eq 200 7 62 20).trans DivPairsKernel.c200_62
theorem c200_82 : chunk 200 7 82 20 = 1582849985615 := (kernel_chunk_eq 200 7 82 20).trans DivPairsKernel.c200_82
theorem c200_102 : chunk 200 7 102 20 = 839939269675 := (kernel_chunk_eq 200 7 102 20).trans DivPairsKernel.c200_102
theorem c200_122 : chunk 200 7 122 20 = 618157674852 := (kernel_chunk_eq 200 7 122 20).trans DivPairsKernel.c200_122
theorem c200_142 : chunk 200 7 142 20 = 454526746200 := (kernel_chunk_eq 200 7 142 20).trans DivPairsKernel.c200_142
theorem c200_162 : chunk 200 7 162 20 = 385477576726 := (kernel_chunk_eq 200 7 162 20).trans DivPairsKernel.c200_162
theorem c200_182 : chunk 200 7 182 19 = 270760764135 := (kernel_chunk_eq 200 7 182 19).trans DivPairsKernel.c200_182
theorem combine_chunks (M skip s a next b len av bv total : ℕ)
    (hs : s+a=next) (hl : a+b=len) (ht : av+bv=total)
    (h₁ : chunk M skip s a=av) (h₂ : chunk M skip next b=bv) :
    chunk M skip s len=total := by
  subst next
  subst len
  subst total
  exact (chunk_add M skip s a b).trans (congrArg₂ Nat.add h₁ h₂)
theorem acc800_782 : chunk 800 0 782 19 = 18142826652 := c800_782
theorem acc800_762 : chunk 800 0 762 39 = 38433462443 :=
  combine_chunks 800 0 762 20 782 19 39 20290635791 18142826652 38433462443
    (by decide) (by decide) (by decide) c800_762 acc800_782
theorem acc800_742 : chunk 800 0 742 59 = 60289680219 :=
  combine_chunks 800 0 742 20 762 39 59 21856217776 38433462443 60289680219
    (by decide) (by decide) (by decide) c800_742 acc800_762
theorem acc800_722 : chunk 800 0 722 79 = 82741629878 :=
  combine_chunks 800 0 722 20 742 59 79 22451949659 60289680219 82741629878
    (by decide) (by decide) (by decide) c800_722 acc800_742
theorem acc800_702 : chunk 800 0 702 99 = 106520462926 :=
  combine_chunks 800 0 702 20 722 79 99 23778833048 82741629878 106520462926
    (by decide) (by decide) (by decide) c800_702 acc800_722
theorem acc800_682 : chunk 800 0 682 119 = 132276082087 :=
  combine_chunks 800 0 682 20 702 99 119 25755619161 106520462926 132276082087
    (by decide) (by decide) (by decide) c800_682 acc800_702
theorem acc800_662 : chunk 800 0 662 139 = 158634934755 :=
  combine_chunks 800 0 662 20 682 119 139 26358852668 132276082087 158634934755
    (by decide) (by decide) (by decide) c800_662 acc800_682
theorem acc800_642 : chunk 800 0 642 159 = 187482832418 :=
  combine_chunks 800 0 642 20 662 139 159 28847897663 158634934755 187482832418
    (by decide) (by decide) (by decide) c800_642 acc800_662
theorem acc800_622 : chunk 800 0 622 179 = 218075515001 :=
  combine_chunks 800 0 622 20 642 159 179 30592682583 187482832418 218075515001
    (by decide) (by decide) (by decide) c800_622 acc800_642
theorem acc800_602 : chunk 800 0 602 199 = 250147070945 :=
  combine_chunks 800 0 602 20 622 179 199 32071555944 218075515001 250147070945
    (by decide) (by decide) (by decide) c800_602 acc800_622
theorem acc800_582 : chunk 800 0 582 219 = 285094114705 :=
  combine_chunks 800 0 582 20 602 199 219 34947043760 250147070945 285094114705
    (by decide) (by decide) (by decide) c800_582 acc800_602
theorem acc800_562 : chunk 800 0 562 239 = 322967636109 :=
  combine_chunks 800 0 562 20 582 219 239 37873521404 285094114705 322967636109
    (by decide) (by decide) (by decide) c800_562 acc800_582
theorem acc800_542 : chunk 800 0 542 259 = 362124200970 :=
  combine_chunks 800 0 542 20 562 239 259 39156564861 322967636109 362124200970
    (by decide) (by decide) (by decide) c800_542 acc800_562
theorem acc800_522 : chunk 800 0 522 279 = 404903785894 :=
  combine_chunks 800 0 522 20 542 259 279 42779584924 362124200970 404903785894
    (by decide) (by decide) (by decide) c800_522 acc800_542
theorem acc800_502 : chunk 800 0 502 299 = 451809000019 :=
  combine_chunks 800 0 502 20 522 279 299 46905214125 404903785894 451809000019
    (by decide) (by decide) (by decide) c800_502 acc800_522
theorem acc800_482 : chunk 800 0 482 319 = 501327421625 :=
  combine_chunks 800 0 482 20 502 299 319 49518421606 451809000019 501327421625
    (by decide) (by decide) (by decide) c800_482 acc800_502
theorem acc800_462 : chunk 800 0 462 339 = 555792947985 :=
  combine_chunks 800 0 462 20 482 319 339 54465526360 501327421625 555792947985
    (by decide) (by decide) (by decide) c800_462 acc800_482
theorem acc800_442 : chunk 800 0 442 359 = 616447308383 :=
  combine_chunks 800 0 442 20 462 339 359 60654360398 555792947985 616447308383
    (by decide) (by decide) (by decide) c800_442 acc800_462
theorem acc800_422 : chunk 800 0 422 379 = 680377093818 :=
  combine_chunks 800 0 422 20 442 359 379 63929785435 616447308383 680377093818
    (by decide) (by decide) (by decide) c800_422 acc800_442
theorem acc800_402 : chunk 800 0 402 399 = 751795690072 :=
  combine_chunks 800 0 402 20 422 379 399 71418596254 680377093818 751795690072
    (by decide) (by decide) (by decide) c800_402 acc800_422
theorem acc800_382 : chunk 800 0 382 419 = 850730016159 :=
  combine_chunks 800 0 382 20 402 399 419 98934326087 751795690072 850730016159
    (by decide) (by decide) (by decide) c800_382 acc800_402
theorem acc800_362 : chunk 800 0 362 439 = 958719520987 :=
  combine_chunks 800 0 362 20 382 419 439 107989504828 850730016159 958719520987
    (by decide) (by decide) (by decide) c800_362 acc800_382
theorem acc800_342 : chunk 800 0 342 459 = 1082227540382 :=
  combine_chunks 800 0 342 20 362 439 459 123508019395 958719520987 1082227540382
    (by decide) (by decide) (by decide) c800_342 acc800_362
theorem acc800_322 : chunk 800 0 322 479 = 1220405154843 :=
  combine_chunks 800 0 322 20 342 459 479 138177614461 1082227540382 1220405154843
    (by decide) (by decide) (by decide) c800_322 acc800_342
theorem acc800_302 : chunk 800 0 302 499 = 1376831379195 :=
  combine_chunks 800 0 302 20 322 479 499 156426224352 1220405154843 1376831379195
    (by decide) (by decide) (by decide) c800_302 acc800_322
theorem acc800_282 : chunk 800 0 282 519 = 1553337324199 :=
  combine_chunks 800 0 282 20 302 499 519 176505945004 1376831379195 1553337324199
    (by decide) (by decide) (by decide) c800_282 acc800_302
theorem acc800_262 : chunk 800 0 262 539 = 1768037867005 :=
  combine_chunks 800 0 262 20 282 519 539 214700542806 1553337324199 1768037867005
    (by decide) (by decide) (by decide) c800_262 acc800_282
theorem acc800_242 : chunk 800 0 242 559 = 2022460251537 :=
  combine_chunks 800 0 242 20 262 539 559 254422384532 1768037867005 2022460251537
    (by decide) (by decide) (by decide) c800_242 acc800_262
theorem acc800_222 : chunk 800 0 222 579 = 2335289422630 :=
  combine_chunks 800 0 222 20 242 559 579 312829171093 2022460251537 2335289422630
    (by decide) (by decide) (by decide) c800_222 acc800_242
theorem acc800_202 : chunk 800 0 202 599 = 2701429909385 :=
  combine_chunks 800 0 202 20 222 579 599 366140486755 2335289422630 2701429909385
    (by decide) (by decide) (by decide) c800_202 acc800_222
theorem acc800_182 : chunk 800 0 182 619 = 3164647645247 :=
  combine_chunks 800 0 182 20 202 599 619 463217735862 2701429909385 3164647645247
    (by decide) (by decide) (by decide) c800_182 acc800_202
theorem acc800_162 : chunk 800 0 162 639 = 3760001159178 :=
  combine_chunks 800 0 162 20 182 619 639 595353513931 3164647645247 3760001159178
    (by decide) (by decide) (by decide) c800_162 acc800_182
theorem acc800_142 : chunk 800 0 142 659 = 4533255896933 :=
  combine_chunks 800 0 142 20 162 639 659 773254737755 3760001159178 4533255896933
    (by decide) (by decide) (by decide) c800_142 acc800_162
theorem acc800_122 : chunk 800 0 122 679 = 5570177761051 :=
  combine_chunks 800 0 122 20 142 659 679 1036921864118 4533255896933 5570177761051
    (by decide) (by decide) (by decide) c800_122 acc800_142
theorem acc800_102 : chunk 800 0 102 699 = 7035053486635 :=
  combine_chunks 800 0 102 20 122 679 699 1464875725584 5570177761051 7035053486635
    (by decide) (by decide) (by decide) c800_102 acc800_122
theorem acc800_82 : chunk 800 0 82 719 = 9280283236134 :=
  combine_chunks 800 0 82 20 102 699 719 2245229749499 7035053486635 9280283236134
    (by decide) (by decide) (by decide) c800_82 acc800_102
theorem acc800_62 : chunk 800 0 62 739 = 12938083426611 :=
  combine_chunks 800 0 62 20 82 719 739 3657800190477 9280283236134 12938083426611
    (by decide) (by decide) (by decide) c800_62 acc800_82
theorem acc800_42 : chunk 800 0 42 759 = 20311418077553 :=
  combine_chunks 800 0 42 20 62 739 759 7373334650942 12938083426611 20311418077553
    (by decide) (by decide) (by decide) c800_42 acc800_62
theorem acc800_22 : chunk 800 0 22 779 = 41850456761988 :=
  combine_chunks 800 0 22 20 42 759 779 21539038684435 20311418077553 41850456761988
    (by decide) (by decide) (by decide) c800_22 acc800_42
theorem acc800_2 : chunk 800 0 2 799 = 500773952877582 :=
  combine_chunks 800 0 2 20 22 779 799 458923496115594 41850456761988 500773952877582
    (by decide) (by decide) (by decide) c800_2 acc800_22
theorem certQ800_exact : certQ 800 0 = 500773952877582 :=
  (chunk_eq_certQ 800 0 (by decide)).symm.trans acc800_2
theorem acc200_182 : chunk 200 7 182 19 = 270760764135 := c200_182
theorem acc200_162 : chunk 200 7 162 39 = 656238340861 :=
  combine_chunks 200 7 162 20 182 19 39 385477576726 270760764135 656238340861
    (by decide) (by decide) (by decide) c200_162 acc200_182
theorem acc200_142 : chunk 200 7 142 59 = 1110765087061 :=
  combine_chunks 200 7 142 20 162 39 59 454526746200 656238340861 1110765087061
    (by decide) (by decide) (by decide) c200_142 acc200_162
theorem acc200_122 : chunk 200 7 122 79 = 1728922761913 :=
  combine_chunks 200 7 122 20 142 59 79 618157674852 1110765087061 1728922761913
    (by decide) (by decide) (by decide) c200_122 acc200_142
theorem acc200_102 : chunk 200 7 102 99 = 2568862031588 :=
  combine_chunks 200 7 102 20 122 79 99 839939269675 1728922761913 2568862031588
    (by decide) (by decide) (by decide) c200_102 acc200_122
theorem acc200_82 : chunk 200 7 82 119 = 4151712017203 :=
  combine_chunks 200 7 82 20 102 99 119 1582849985615 2568862031588 4151712017203
    (by decide) (by decide) (by decide) c200_82 acc200_102
theorem acc200_62 : chunk 200 7 62 139 = 6712830315189 :=
  combine_chunks 200 7 62 20 82 119 139 2561118297986 4151712017203 6712830315189
    (by decide) (by decide) (by decide) c200_62 acc200_82
theorem acc200_42 : chunk 200 7 42 159 = 12290602700907 :=
  combine_chunks 200 7 42 20 62 139 159 5577772385718 6712830315189 12290602700907
    (by decide) (by decide) (by decide) c200_42 acc200_62
theorem acc200_22 : chunk 200 7 22 179 = 30725764054186 :=
  combine_chunks 200 7 22 20 42 159 179 18435161353279 12290602700907 30725764054186
    (by decide) (by decide) (by decide) c200_22 acc200_42
theorem acc200_2 : chunk 200 7 2 199 = 453165209475257 :=
  combine_chunks 200 7 2 20 22 179 199 422439445421071 30725764054186 453165209475257
    (by decide) (by decide) (by decide) c200_2 acc200_22
theorem certQ200_exact : certQ 200 7 = 453165209475257 :=
  (chunk_eq_certQ 200 7 (by decide)).symm.trans acc200_2
end DivPairsFast
