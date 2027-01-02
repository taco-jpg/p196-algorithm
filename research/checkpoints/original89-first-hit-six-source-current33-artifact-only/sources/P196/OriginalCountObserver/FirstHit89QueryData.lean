import P196.OriginalCountObserver.FirstHit89ReachData
import P196.OriginalCountObserver.FirstHit89

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def weakWords : List Word :=
  [hitTarget, ⟨[4, 4, 5, 7, 2, 0], some 0⟩,
    ⟨[4, 4, 3, 7, 4, 0], some 0⟩, ⟨[4, 4, 1, 7, 6, 0], some 0⟩]

private def hitSet0 : CodeSet :=
  (.branch 1 2 .empty .empty)

private def hitSet1 : CodeSet :=
  (.branch 3 4 .empty .empty)

private def hitSet2 : CodeSet :=
  (.branch 11642 11643 .empty .empty)

private def hitSet3 : CodeSet :=
  (.branch 12037 12038 .empty .empty)

private def hitSet4 : CodeSet :=
  (.branch 12049 12050 .empty .empty)

private def hitSet5 : CodeSet :=
  (.branch 12072 12073 .empty .empty)

private def hitSet6 : CodeSet :=
  (.branch 12518 12519 .empty .empty)

private def hitSet7 : CodeSet :=
  (.branch 12530 12531 .empty .empty)

private def hitSet8 : CodeSet :=
  (.branch 12553 12554 .empty .empty)

private def hitSet9 : CodeSet :=
  (.branch 21262 21263 .empty .empty)

private def hitSet10 : CodeSet :=
  (.branch 21329 21330 .empty .empty)

private def hitSet11 : CodeSet :=
  (.branch 21454 21455 .empty .empty)

private def hitSet12 : CodeSet :=
  (.branch 22149 22150 .empty .empty)

private def hitSet13 : CodeSet :=
  (.branch 22281 22282 .empty .empty)

private def hitSet14 : CodeSet :=
  (.branch 22523 22524 .empty .empty)

private def hitSet15 : CodeSet :=
  (.branch 22534 22535 .empty .empty)

private def hitSet16 : CodeSet :=
  (.branch 23249 23250 .empty .empty)

private def hitSet17 : CodeSet :=
  (.branch 27451 27452 .empty .empty)

private def hitSet18 : CodeSet :=
  (.branch 27952 27953 .empty .empty)

private def hitSet19 : CodeSet :=
  (.branch 28019 28020 .empty .empty)

private def hitSet20 : CodeSet :=
  (.branch 28466 28467 .empty .empty)

private def hitSet21 : CodeSet :=
  (.branch 28471 28472 .empty .empty)

private def hitSet22 : CodeSet :=
  (.branch 12071 12072 .empty .empty)

private def hitSet23 : CodeSet :=
  (.branch 12137 12138 .empty .empty)

private def hitSet24 : CodeSet :=
  (.branch 21210 21211 .empty .empty)

private def hitSet25 : CodeSet :=
  (.branch 21237 21238 .empty .empty)

private def hitSet26 : CodeSet :=
  (.branch 0 2 .empty .empty)

private def hitSet27 : CodeSet :=
  (.branch 11656 11657 (.branch 11590 11591 .empty .empty) .empty)

private def hitSet28 : CodeSet :=
  (.branch 28084 28085 (.branch 28019 28020 .empty .empty) .empty)

private def hitSet29 : CodeSet :=
  (.branch 21364 21365 (.branch 21329 21330 .empty .empty) (.branch 21454 21455 .empty .empty))

private def hitSet30 : CodeSet :=
  (.branch 27967 27970 (.branch 27952 27953 .empty .empty) .empty)

private def hitSet31 : CodeSet :=
  (.branch 9 10 (.branch 3 6 .empty .empty) .empty)

private def hitSet32 : CodeSet :=
  (.branch 27529 27530 (.branch 27460 27461 (.branch 27451 27453 .empty .empty) (.branch 27468 27469 .empty .empty)) (.branch 27722 27723 (.branch 27719 27720 .empty .empty) .empty))

private def hitSet33 : CodeSet :=
  (.branch 28465 28466 .empty .empty)

private def hitSet34 : CodeSet :=
  (.branch 28472 28473 .empty .empty)

private def hitSet35 : CodeSet :=
  (.branch 2933 2934 .empty .empty)

private def hitSet36 : CodeSet :=
  (.branch 1516 1517 (.branch 1466 1467 .empty .empty) .empty)

private def hitSet37 : CodeSet :=
  (.branch 2570 2571 (.branch 2478 2479 .empty .empty) .empty)

private def hitSet38 : CodeSet :=
  (.branch 28125 28126 (.branch 28008 28009 .empty .empty) .empty)

private def hitSet39 : CodeSet :=
  (.branch 3085 3086 (.branch 2909 2910 .empty .empty) .empty)

private def hitSet40 : CodeSet :=
  (.branch 3051 3052 (.branch 2959 2960 .empty .empty) .empty)

private def hitSet41 : CodeSet :=
  (.branch 27964 27967 (.branch 27952 27953 .empty .empty) .empty)

private def hitSet42 : CodeSet :=
  (.branch 27529 27530 (.branch 27460 27461 (.branch 27451 27453 .empty .empty) (.branch 27467 27469 .empty .empty)) (.branch 27719 27720 (.branch 27552 27554 .empty .empty) (.branch 27722 27723 .empty .empty)))

private def hitSet43 : CodeSet :=
  (.branch 2539 2540 (.branch 2447 2448 (.branch 2428 2429 (.branch 2426 2427 .empty .empty) (.branch 2445 2446 .empty .empty)) (.branch 2499 2500 (.branch 2449 2450 .empty .empty) .empty)) (.branch 13010 13011 (.branch 2543 2544 (.branch 2541 2542 .empty .empty) (.branch 2545 2546 .empty .empty)) (.branch 13051 13052 (.branch 13023 13024 .empty .empty) .empty)))

private def hitSet44 : CodeSet :=
  (.branch 2542 2543 (.branch 2448 2449 (.branch 2444 2445 (.branch 2429 2430 .empty .empty) (.branch 2446 2447 .empty .empty)) (.branch 2540 2541 (.branch 2450 2451 .empty .empty) .empty)) (.branch 13085 13086 (.branch 2592 2593 (.branch 2544 2545 .empty .empty) (.branch 13011 13012 .empty .empty)) (.branch 13232 13233 (.branch 13118 13119 .empty .empty) .empty)))

private def hitSet45 : CodeSet :=
  (.branch 2532 2533 (.branch 2465 2466 (.branch 2458 2459 (.branch 2456 2457 (.branch 2452 2453 .empty .empty) .empty) (.branch 2462 2463 .empty .empty)) (.branch 2526 2527 (.branch 2524 2525 (.branch 2517 2518 .empty .empty) .empty) (.branch 2528 2529 .empty .empty))) (.branch 13034 13035 (.branch 2558 2559 (.branch 2552 2553 (.branch 2550 2551 .empty .empty) .empty) (.branch 2589 2590 .empty .empty)) (.branch 13128 13129 (.branch 13099 13100 .empty .empty) (.branch 13268 13269 .empty .empty))))

private def hitSet46 : CodeSet :=
  (.branch 2549 2550 (.branch 2459 2460 (.branch 2451 2452 (.branch 2433 2440 (.branch 2417 2418 .empty .empty) .empty) (.branch 2457 2458 .empty .empty)) (.branch 2488 2489 (.branch 2461 2462 .empty .empty) (.branch 2501 2502 .empty .empty))) (.branch 13012 13013 (.branch 2555 2556 (.branch 2553 2554 (.branch 2551 2552 .empty .empty) .empty) (.branch 12999 13000 .empty .empty)) (.branch 13035 13036 (.branch 13033 13034 .empty .empty) (.branch 13179 13180 .empty .empty))))

private def hitSet47 : CodeSet :=
  (.branch 28009 28010 .empty .empty)

private def hitSet48 : CodeSet :=
  (.branch 28462 28463 .empty .empty)

private def hitSet49 : CodeSet :=
  (.branch 28473 28474 .empty .empty)

private def hitSet50 : CodeSet :=
  (.branch 14476 14477 (.branch 3894 3895 .empty .empty) .empty)

private def hitSet51 : CodeSet :=
  (.branch 14477 14478 (.branch 3895 3896 .empty .empty) .empty)

private def hitSet52 : CodeSet :=
  (.branch 14542 14543 (.branch 3960 3961 .empty .empty) .empty)

private def hitSet53 : CodeSet :=
  (.branch 27961 27964 (.branch 27952 27953 .empty .empty) .empty)

private def hitSet54 : CodeSet :=
  (.branch 1005 1006 (.branch 1003 1004 (.branch 986 987 .empty .empty) .empty) (.branch 1007 1008 .empty .empty))

private def hitSet55 : CodeSet :=
  (.branch 3514 3515 (.branch 3414 3415 (.branch 3395 3396 (.branch 3379 3380 .empty .empty) .empty) (.branch 3512 3513 .empty .empty)) (.branch 13961 13962 (.branch 3520 3521 (.branch 3518 3519 .empty .empty) .empty) (.branch 13996 13997 .empty .empty)))

private def hitSet56 : CodeSet :=
  (.branch 3463 3464 (.branch 3421 3422 (.branch 3419 3420 (.branch 3413 3414 .empty .empty) .empty) (.branch 3423 3424 .empty .empty)) (.branch 14061 14062 (.branch 13995 13996 (.branch 3479 3480 .empty .empty) .empty) (.branch 14107 14108 .empty .empty)))

private def hitSet57 : CodeSet :=
  (.branch 27480 27481 (.branch 27460 27461 (.branch 27449 27453 (.branch 27435 27437 .empty .empty) .empty) (.branch 27478 27479 (.branch 27465 27469 .empty .empty) .empty)) (.branch 27556 27557 (.branch 27552 27554 (.branch 27527 27531 .empty .empty) .empty) (.branch 27558 27559 .empty .empty)))

private def hitSet58 : CodeSet :=
  (.branch 28470 28471 .empty .empty)

private def hitSet59 : CodeSet :=
  (.branch 28474 28475 .empty .empty)

private def hitSet60 : CodeSet :=
  (.branch 15438 15439 (.branch 4856 4857 .empty .empty) .empty)

private def hitSet61 : CodeSet :=
  (.branch 15504 15505 (.branch 4922 4923 .empty .empty) .empty)

private def hitSet62 : CodeSet :=
  (.branch 28097 28098 (.branch 28022 28023 .empty .empty) (.branch 28128 28129 .empty .empty))

private def hitSet63 : CodeSet :=
  (.branch 4907 4908 (.branch 4857 4858 .empty .empty) (.branch 15439 15440 .empty .empty))

private def hitSet64 : CodeSet :=
  (.branch 11108 11109 (.branch 11104 11105 (.branch 11087 11088 .empty .empty) (.branch 11106 11107 .empty .empty)) (.branch 11168 11169 (.branch 11166 11167 .empty .empty) (.branch 11170 11171 .empty .empty)))

private def hitSet65 : CodeSet :=
  (.branch 4479 4480 (.branch 4475 4476 (.branch 4441 4442 (.branch 4375 4376 .empty .empty) .empty) (.branch 4477 4478 .empty .empty)) (.branch 14959 14960 (.branch 14957 14958 .empty .empty) (.branch 15023 15024 .empty .empty)))

private def hitSet66 : CodeSet :=
  (.branch 4389 4390 (.branch 4376 4377 (.branch 4358 4359 (.branch 4341 4342 .empty .empty) .empty) (.branch 4386 4387 (.branch 4382 4383 .empty .empty) .empty)) (.branch 14958 14959 (.branch 14923 14924 (.branch 4426 4427 .empty .empty) .empty) (.branch 15070 15071 (.branch 15052 15053 .empty .empty) .empty)))

private def hitSet67 : CodeSet :=
  (.branch 27482 27483 (.branch 27463 27469 (.branch 27449 27453 (.branch 27433 27437 .empty .empty) (.branch 27460 27461 .empty .empty)) (.branch 27480 27481 (.branch 27478 27479 .empty .empty) .empty)) (.branch 27558 27559 (.branch 27552 27554 (.branch 27527 27531 .empty .empty) (.branch 27556 27557 .empty .empty)) (.branch 27562 27563 (.branch 27560 27561 .empty .empty) .empty)))

private def hitSet68 : CodeSet :=
  (.branch 28011 28012 .empty .empty)

private def hitSet69 : CodeSet :=
  (.branch 28469 28470 .empty .empty)

private def hitSet70 : CodeSet :=
  (.branch 28475 28476 .empty .empty)

private def hitSet71 : CodeSet :=
  (.branch 16400 16401 (.branch 5818 5819 .empty .empty) .empty)

private def hitSet72 : CodeSet :=
  (.branch 16401 16402 (.branch 5819 5820 .empty .empty) .empty)

private def hitSet73 : CodeSet :=
  (.branch 16466 16467 (.branch 5884 5885 .empty .empty) .empty)

private def hitSet74 : CodeSet :=
  (.branch 5442 5443 (.branch 5338 5339 (.branch 5321 5322 (.branch 5303 5304 .empty .empty) .empty) (.branch 5438 5439 .empty .empty)) (.branch 15920 15921 (.branch 15885 15886 (.branch 5444 5445 .empty .empty) .empty) (.branch 15924 15925 .empty .empty)))

private def hitSet75 : CodeSet :=
  (.branch 5403 5404 (.branch 5347 5348 (.branch 5345 5346 (.branch 5337 5338 .empty .empty) .empty) (.branch 5387 5388 .empty .empty)) (.branch 16017 16018 (.branch 15985 15986 (.branch 15919 15920 .empty .empty) .empty) (.branch 16033 16034 .empty .empty)))

private def hitSet76 : CodeSet :=
  (.branch 27460 27461 (.branch 27448 27449 (.branch 27432 27433 .empty .empty) (.branch 27451 27453 .empty .empty)) (.branch 27528 27531 (.branch 27468 27469 .empty .empty) (.branch 27553 27554 .empty .empty)))

private def hitSet77 : CodeSet :=
  (.branch 1018 1019 (.branch 1010 1011 (.branch 1008 1009 .empty .empty) (.branch 1016 1017 .empty .empty)) (.branch 1074 1076 (.branch 1058 1059 .empty .empty) (.branch 1080 1085 .empty .empty)))

private def hitSet78 : CodeSet :=
  (.branch 28468 28469 .empty .empty)

private def hitSet79 : CodeSet :=
  (.branch 28476 28477 .empty .empty)

private def hitSet80 : CodeSet :=
  (.branch 17362 17363 (.branch 6780 6781 .empty .empty) .empty)

private def hitSet81 : CodeSet :=
  (.branch 17428 17429 (.branch 6846 6847 .empty .empty) .empty)

private def hitSet82 : CodeSet :=
  (.branch 28089 28090 (.branch 28024 28025 .empty .empty) (.branch 28130 28131 .empty .empty))

private def hitSet83 : CodeSet :=
  (.branch 6831 6832 (.branch 6781 6782 .empty .empty) (.branch 17363 17364 .empty .empty))

private def hitSet84 : CodeSet :=
  (.branch 16881 16882 (.branch 6401 6402 (.branch 6365 6366 (.branch 6299 6300 .empty .empty) .empty) (.branch 6403 6404 .empty .empty)) (.branch 16887 16888 (.branch 16883 16884 .empty .empty) (.branch 16947 16948 .empty .empty)))

private def hitSet85 : CodeSet :=
  (.branch 6350 6351 (.branch 6300 6301 (.branch 6284 6285 (.branch 6265 6266 .empty .empty) .empty) (.branch 6313 6314 (.branch 6310 6311 .empty .empty) .empty)) (.branch 16976 16977 (.branch 16882 16883 (.branch 16847 16848 .empty .empty) .empty) (.branch 16996 16997 (.branch 16980 16981 .empty .empty) .empty)))

private def hitSet86 : CodeSet :=
  (.branch 11155 11156 (.branch 11119 11120 (.branch 11117 11118 (.branch 11109 11110 .empty .empty) .empty) (.branch 11153 11154 .empty .empty)) (.branch 11175 11176 (.branch 11159 11160 .empty .empty) (.branch 11181 11187 .empty .empty)))

private def hitSet87 : CodeSet :=
  (.branch 27460 27461 (.branch 27448 27449 (.branch 27436 27437 (.branch 27432 27433 .empty .empty) .empty) (.branch 27451 27453 .empty .empty)) (.branch 27552 27554 (.branch 27528 27531 (.branch 27467 27469 .empty .empty) .empty) (.branch 27556 27557 .empty .empty)))

private def hitSet88 : CodeSet :=
  (.branch 28013 28014 .empty .empty)

private def hitSet89 : CodeSet :=
  (.branch 28467 28468 .empty .empty)

private def hitSet90 : CodeSet :=
  (.branch 28477 28478 .empty .empty)

private def hitSet91 : CodeSet :=
  (.branch 18324 18325 (.branch 7742 7743 .empty .empty) .empty)

private def hitSet92 : CodeSet :=
  (.branch 18325 18326 (.branch 7743 7744 .empty .empty) .empty)

private def hitSet93 : CodeSet :=
  (.branch 18390 18391 (.branch 7808 7809 .empty .empty) .empty)

private def hitSet94 : CodeSet :=
  (.branch 1005 1006 (.branch 986 987 .empty .empty) (.branch 1007 1008 .empty .empty))

private def hitSet95 : CodeSet :=
  (.branch 7368 7369 (.branch 7262 7263 (.branch 7247 7248 (.branch 7227 7228 .empty .empty) .empty) (.branch 7366 7367 .empty .empty)) (.branch 17848 17849 (.branch 17844 17845 (.branch 17809 17810 .empty .empty) .empty) (.branch 17850 17851 .empty .empty)))

private def hitSet96 : CodeSet :=
  (.branch 17843 17844 (.branch 7311 7312 (.branch 7271 7272 (.branch 7261 7262 .empty .empty) .empty) (.branch 7327 7328 .empty .empty)) (.branch 17943 17944 (.branch 17941 17942 (.branch 17909 17910 .empty .empty) .empty) (.branch 17959 17960 .empty .empty)))

private def hitSet97 : CodeSet :=
  (.branch 27466 27469 (.branch 27448 27449 (.branch 27435 27437 (.branch 27432 27433 .empty .empty) .empty) (.branch 27460 27461 (.branch 27451 27453 .empty .empty) .empty)) (.branch 27552 27554 (.branch 27528 27531 (.branch 27478 27479 .empty .empty) .empty) (.branch 27558 27559 (.branch 27556 27557 .empty .empty) .empty)))

private def hitSet98 : CodeSet :=
  (.branch 28478 28479 .empty .empty)

private def hitSet99 : CodeSet :=
  (.branch 19286 19287 (.branch 8704 8705 .empty .empty) .empty)

private def hitSet100 : CodeSet :=
  (.branch 19352 19353 (.branch 8770 8771 .empty .empty) .empty)

private def hitSet101 : CodeSet :=
  (.branch 28091 28092 (.branch 28026 28027 .empty .empty) (.branch 28132 28133 .empty .empty))

private def hitSet102 : CodeSet :=
  (.branch 8755 8756 (.branch 8705 8706 .empty .empty) (.branch 19287 19288 .empty .empty))

private def hitSet103 : CodeSet :=
  (.branch 11108 11109 (.branch 11106 11107 (.branch 11087 11088 .empty .empty) .empty) (.branch 11170 11171 (.branch 11168 11169 .empty .empty) .empty))

private def hitSet104 : CodeSet :=
  (.branch 18807 18808 (.branch 8327 8328 (.branch 8289 8290 (.branch 8223 8224 .empty .empty) .empty) (.branch 18805 18806 .empty .empty)) (.branch 18813 18814 (.branch 18811 18812 .empty .empty) (.branch 18871 18872 .empty .empty)))

private def hitSet105 : CodeSet :=
  (.branch 18771 18772 (.branch 8224 8225 (.branch 8210 8211 (.branch 8189 8190 .empty .empty) .empty) (.branch 8274 8275 (.branch 8234 8235 .empty .empty) .empty)) (.branch 18904 18905 (.branch 18900 18901 (.branch 18806 18807 .empty .empty) .empty) (.branch 18922 18923 (.branch 18906 18907 .empty .empty) .empty)))

private def hitSet106 : CodeSet :=
  (.branch 27478 27479 (.branch 27447 27453 (.branch 27432 27433 (.branch 27430 27431 .empty .empty) (.branch 27434 27437 .empty .empty)) (.branch 27465 27469 (.branch 27460 27461 .empty .empty) .empty)) (.branch 27556 27557 (.branch 27527 27531 (.branch 27480 27481 .empty .empty) (.branch 27552 27554 .empty .empty)) (.branch 27560 27561 (.branch 27558 27559 .empty .empty) .empty)))

private def hitSet107 : CodeSet :=
  (.branch 28479 28480 .empty .empty)

private def hitSet108 : CodeSet :=
  (.branch 20248 20249 (.branch 9666 9667 .empty .empty) .empty)

private def hitSet109 : CodeSet :=
  (.branch 20249 20250 (.branch 9667 9668 .empty .empty) .empty)

private def hitSet110 : CodeSet :=
  (.branch 20314 20315 (.branch 9732 9733 .empty .empty) .empty)

private def hitSet111 : CodeSet :=
  (.branch 28078 28079 (.branch 28015 28016 .empty .empty) (.branch 28110 28111 .empty .empty))

private def hitSet112 : CodeSet :=
  (.branch 6 8 (.branch 3 5 .empty .empty) .empty)

private def hitSet113 : CodeSet :=
  (.branch 19779 19780 (.branch 9251 9252 (.branch 9235 9236 (.branch 9185 9186 .empty .empty) .empty) (.branch 19767 19768 .empty .empty)) (.branch 19867 19868 (.branch 19865 19866 (.branch 19833 19834 .empty .empty) .empty) (.branch 19869 19870 .empty .empty)))

private def hitSet114 : CodeSet :=
  (.branch 19746 19747 (.branch 9186 9187 (.branch 9173 9174 (.branch 9151 9152 .empty .empty) .empty) (.branch 19733 19734 (.branch 9290 9291 .empty .empty) .empty)) (.branch 19774 19775 (.branch 19772 19773 (.branch 19768 19769 .empty .empty) .empty) (.branch 19781 19782 .empty .empty)))

private def hitSet115 : CodeSet :=
  (.branch 1058 1059 (.branch 1010 1011 (.branch 1008 1009 .empty .empty) (.branch 1018 1019 .empty .empty)) (.branch 1082 1085 (.branch 1074 1076 .empty .empty) (.branch 1466 1468 .empty .empty)))

private def hitSet116 : CodeSet :=
  (.branch 27482 27483 (.branch 27460 27461 (.branch 27432 27437 (.branch 27430 27431 .empty .empty) (.branch 27447 27453 .empty .empty)) (.branch 27478 27479 (.branch 27463 27469 .empty .empty) (.branch 27480 27481 .empty .empty))) (.branch 27558 27559 (.branch 27552 27554 (.branch 27527 27531 .empty .empty) (.branch 27556 27557 .empty .empty)) (.branch 27562 27563 (.branch 27560 27561 .empty .empty) .empty)))

private def hitSet117 : CodeSet :=
  (.branch 28464 28465 .empty .empty)

private def hitSet118 : CodeSet :=
  (.branch 3895 3896 .empty .empty)

private def hitSet119 : CodeSet :=
  (.branch 28031 28032 (.branch 28021 28022 .empty .empty) .empty)

private def hitSet120 : CodeSet :=
  (.branch 4047 4048 (.branch 3871 3872 .empty .empty) .empty)

private def hitSet121 : CodeSet :=
  (.branch 4086 4087 (.branch 3946 3947 .empty .empty) .empty)

private def hitSet122 : CodeSet :=
  (.branch 14114 14115 (.branch 14022 14023 .empty .empty) (.branch 14195 14196 .empty .empty))

private def hitSet123 : CodeSet :=
  (.branch 11616 11618 (.branch 11567 11568 .empty .empty) (.branch 11708 11709 .empty .empty))

private def hitSet124 : CodeSet :=
  (.branch 3503 3504 (.branch 3411 3412 (.branch 3407 3408 (.branch 3390 3391 .empty .empty) (.branch 3409 3410 .empty .empty)) (.branch 3501 3502 (.branch 3461 3462 .empty .empty) .empty)) (.branch 13972 13973 (.branch 3507 3508 (.branch 3505 3506 .empty .empty) (.branch 3627 3628 .empty .empty)) (.branch 14083 14084 (.branch 13985 13986 .empty .empty) .empty)))

private def hitSet125 : CodeSet :=
  (.branch 27529 27530 (.branch 27460 27461 (.branch 27451 27453 (.branch 27436 27437 .empty .empty) .empty) (.branch 27478 27479 (.branch 27466 27469 .empty .empty) .empty)) (.branch 27719 27720 (.branch 27556 27557 (.branch 27552 27554 .empty .empty) .empty) (.branch 27722 27723 .empty .empty)))

private def hitSet126 : CodeSet :=
  (.branch 3502 3503 (.branch 3410 3411 (.branch 3406 3407 (.branch 3391 3392 .empty .empty) (.branch 3408 3409 .empty .empty)) (.branch 3465 3466 (.branch 3412 3413 .empty .empty) (.branch 3468 3469 .empty .empty))) (.branch 13973 13974 (.branch 3506 3507 (.branch 3504 3505 .empty .empty) (.branch 3554 3555 .empty .empty)) (.branch 14014 14015 (.branch 13988 13989 .empty .empty) (.branch 14080 14081 .empty .empty))))

private def hitSet127 : CodeSet :=
  (.branch 3512 3513 (.branch 3454 3455 (.branch 3420 3421 (.branch 3418 3419 (.branch 3414 3415 .empty .empty) .empty) (.branch 3427 3428 (.branch 3424 3425 .empty .empty) .empty)) (.branch 3487 3488 (.branch 3485 3486 (.branch 3479 3480 .empty .empty) .empty) (.branch 3489 3490 .empty .empty))) (.branch 14000 14001 (.branch 3551 3552 (.branch 3520 3521 (.branch 3514 3515 .empty .empty) .empty) (.branch 13996 13997 .empty .empty)) (.branch 14142 14143 (.branch 14090 14091 (.branch 14061 14063 .empty .empty) .empty) (.branch 14231 14232 .empty .empty))))

private def hitSet128 : CodeSet :=
  (.branch 3511 3512 (.branch 3423 3424 (.branch 3413 3414 (.branch 3395 3402 (.branch 3379 3380 .empty .empty) .empty) (.branch 3421 3422 (.branch 3419 3420 .empty .empty) .empty)) (.branch 3450 3451 (.branch 3442 3443 (.branch 3425 3426 .empty .empty) .empty) (.branch 3463 3464 .empty .empty))) (.branch 13974 13975 (.branch 3517 3518 (.branch 3515 3516 (.branch 3513 3514 .empty .empty) .empty) (.branch 13961 13962 (.branch 3636 3637 .empty .empty) .empty)) (.branch 13997 13998 (.branch 13995 13996 (.branch 13977 13978 .empty .empty) .empty) (.branch 14093 14094 .empty .empty))))

private def hitSet129 : CodeSet :=
  (.branch 12618 12619 .empty .empty)

private def hitSet130 : CodeSet :=
  (.branch 21187 21188 .empty .empty)

private def hitSet131 : CodeSet :=
  (.branch 12050 12051 (.branch 12037 12038 .empty .empty) .empty)

private def hitSet132 : CodeSet :=
  (.branch 11656 11657 (.branch 11630 11631 (.branch 11590 11591 .empty .empty) .empty) (.branch 11668 11669 .empty .empty))

private def hitSet133 : CodeSet :=
  (.branch 27478 27479 (.branch 27460 27461 (.branch 27451 27453 (.branch 27436 27437 .empty .empty) .empty) (.branch 27466 27469 .empty .empty)) (.branch 27552 27554 (.branch 27529 27530 .empty .empty) (.branch 27556 27557 .empty .empty)))

private def hitSet134 : CodeSet :=
  (.branch 28008 28009 .empty .empty)

private def hitSet135 : CodeSet :=
  (.branch 1480 1481 (.branch 1467 1468 .empty .empty) .empty)

private def hitSet136 : CodeSet :=
  (.branch 2529 2530 (.branch 2517 2518 .empty .empty) (.branch 13099 13100 .empty .empty))

private def hitSet137 : CodeSet :=
  (.branch 13491 13492 (.branch 2909 2910 .empty .empty) (.branch 13600 13601 .empty .empty))

private def hitSet138 : CodeSet :=
  (.branch 13492 13493 (.branch 2910 2911 .empty .empty) (.branch 13505 13506 .empty .empty))

private def hitSet139 : CodeSet :=
  (.branch 3010 3011 (.branch 2998 2999 .empty .empty) (.branch 13580 13581 .empty .empty))

private def hitSet140 : CodeSet :=
  (.branch 2449 2450 (.branch 2445 2446 (.branch 2428 2429 (.branch 2417 2418 .empty .empty) .empty) (.branch 2447 2448 .empty .empty)) (.branch 13010 13011 (.branch 12999 13000 (.branch 2499 2500 .empty .empty) .empty) (.branch 13119 13120 .empty .empty)))

private def hitSet141 : CodeSet :=
  (.branch 14061 14062 (.branch 3479 3480 .empty .empty) .empty)

private def hitSet142 : CodeSet :=
  (.branch 14453 14454 (.branch 3871 3872 .empty .empty) .empty)

private def hitSet143 : CodeSet :=
  (.branch 11568 11569 (.branch 11566 11567 .empty .empty) (.branch 11645 11646 .empty .empty))

private def hitSet144 : CodeSet :=
  (.branch 28086 28087 (.branch 28021 28022 .empty .empty) (.branch 28127 28128 .empty .empty))

private def hitSet145 : CodeSet :=
  (.branch 3872 3873 (.branch 3870 3871 .empty .empty) (.branch 14454 14455 .empty .empty))

private def hitSet146 : CodeSet :=
  (.branch 3507 3508 (.branch 3503 3504 (.branch 3390 3391 (.branch 3379 3380 .empty .empty) .empty) (.branch 3505 3506 .empty .empty)) (.branch 13972 13973 (.branch 13961 13962 .empty .empty) (.branch 13985 13986 .empty .empty)))

private def hitSet147 : CodeSet :=
  (.branch 28010 28011 .empty .empty)

private def hitSet148 : CodeSet :=
  (.branch 15023 15024 (.branch 4441 4442 .empty .empty) .empty)

private def hitSet149 : CodeSet :=
  (.branch 15415 15416 (.branch 4833 4834 .empty .empty) (.branch 15524 15525 .empty .empty))

private def hitSet150 : CodeSet :=
  (.branch 15416 15417 (.branch 4834 4835 .empty .empty) (.branch 15429 15430 .empty .empty))

private def hitSet151 : CodeSet :=
  (.branch 1555 1556 (.branch 1493 1494 (.branch 1489 1490 .empty .empty) .empty) (.branch 1557 1560 .empty .empty))

private def hitSet152 : CodeSet :=
  (.branch 4373 4374 (.branch 4358 4359 (.branch 4352 4353 (.branch 4341 4342 .empty .empty) .empty) (.branch 4371 4372 .empty .empty)) (.branch 14934 14935 (.branch 14923 14924 (.branch 4423 4424 .empty .empty) .empty) (.branch 15043 15044 .empty .empty)))

private def hitSet153 : CodeSet :=
  (.branch 15985 15986 (.branch 5403 5404 .empty .empty) .empty)

private def hitSet154 : CodeSet :=
  (.branch 16377 16378 (.branch 5795 5796 .empty .empty) .empty)

private def hitSet155 : CodeSet :=
  (.branch 28088 28089 (.branch 28023 28024 .empty .empty) (.branch 28129 28130 .empty .empty))

private def hitSet156 : CodeSet :=
  (.branch 5796 5797 (.branch 5794 5795 .empty .empty) (.branch 16378 16379 .empty .empty))

private def hitSet157 : CodeSet :=
  (.branch 11632 11633 (.branch 11594 11595 (.branch 11590 11591 .empty .empty) (.branch 11630 11631 .empty .empty)) (.branch 11668 11669 (.branch 11656 11657 .empty .empty) .empty))

private def hitSet158 : CodeSet :=
  (.branch 5431 5432 (.branch 5321 5322 (.branch 5314 5315 (.branch 5303 5304 .empty .empty) .empty) (.branch 5429 5430 (.branch 5427 5428 .empty .empty) .empty)) (.branch 15909 15910 (.branch 15896 15897 (.branch 15885 15886 .empty .empty) .empty) (.branch 15913 15914 .empty .empty)))

private def hitSet159 : CodeSet :=
  (.branch 28012 28013 .empty .empty)

private def hitSet160 : CodeSet :=
  (.branch 16947 16948 (.branch 6365 6366 .empty .empty) .empty)

private def hitSet161 : CodeSet :=
  (.branch 1480 1481 (.branch 1467 1468 .empty .empty) (.branch 1482 1483 .empty .empty))

private def hitSet162 : CodeSet :=
  (.branch 17339 17340 (.branch 6757 6758 .empty .empty) (.branch 17448 17449 .empty .empty))

private def hitSet163 : CodeSet :=
  (.branch 17340 17341 (.branch 6758 6759 .empty .empty) (.branch 17353 17354 .empty .empty))

private def hitSet164 : CodeSet :=
  (.branch 6347 6348 (.branch 6284 6285 (.branch 6276 6277 (.branch 6265 6266 .empty .empty) .empty) (.branch 6297 6298 .empty .empty)) (.branch 16967 16968 (.branch 16858 16859 (.branch 16847 16848 .empty .empty) .empty) (.branch 16971 16972 .empty .empty)))

private def hitSet165 : CodeSet :=
  (.branch 17909 17910 (.branch 7327 7328 .empty .empty) .empty)

private def hitSet166 : CodeSet :=
  (.branch 18301 18302 (.branch 7719 7720 .empty .empty) .empty)

private def hitSet167 : CodeSet :=
  (.branch 28090 28091 (.branch 28030 28031 .empty .empty) (.branch 28131 28132 .empty .empty))

private def hitSet168 : CodeSet :=
  (.branch 7720 7721 (.branch 7718 7719 .empty .empty) (.branch 18302 18303 .empty .empty))

private def hitSet169 : CodeSet :=
  (.branch 11583 11584 (.branch 11568 11569 (.branch 11566 11567 .empty .empty) .empty) (.branch 11647 11648 (.branch 11645 11646 .empty .empty) .empty))

private def hitSet170 : CodeSet :=
  (.branch 17809 17810 (.branch 7247 7248 (.branch 7238 7239 (.branch 7227 7228 .empty .empty) .empty) (.branch 7355 7356 (.branch 7353 7354 .empty .empty) .empty)) (.branch 17837 17838 (.branch 17833 17834 (.branch 17820 17821 .empty .empty) .empty) (.branch 17839 17840 .empty .empty)))

private def hitSet171 : CodeSet :=
  (.branch 28014 28015 .empty .empty)

private def hitSet172 : CodeSet :=
  (.branch 18871 18872 (.branch 8289 8290 .empty .empty) .empty)

private def hitSet173 : CodeSet :=
  (.branch 19263 19264 (.branch 8681 8682 .empty .empty) (.branch 19372 19373 .empty .empty))

private def hitSet174 : CodeSet :=
  (.branch 19264 19265 (.branch 8682 8683 .empty .empty) (.branch 19277 19278 .empty .empty))

private def hitSet175 : CodeSet :=
  (.branch 1555 1556 (.branch 1493 1494 (.branch 1489 1490 .empty .empty) (.branch 1495 1496 .empty .empty)) (.branch 1561 1562 (.branch 1557 1560 .empty .empty) (.branch 1570 1571 .empty .empty)))

private def hitSet176 : CodeSet :=
  (.branch 18771 18772 (.branch 8210 8211 (.branch 8200 8201 (.branch 8189 8190 .empty .empty) .empty) (.branch 8271 8272 .empty .empty)) (.branch 18895 18896 (.branch 18891 18892 (.branch 18782 18783 .empty .empty) .empty) (.branch 18897 18898 .empty .empty)))

private def hitSet177 : CodeSet :=
  (.branch 28463 28464 .empty .empty)

private def hitSet178 : CodeSet :=
  (.branch 4857 4858 .empty .empty)

private def hitSet179 : CodeSet :=
  (.branch 5009 5010 (.branch 4833 4834 .empty .empty) .empty)

private def hitSet180 : CodeSet :=
  (.branch 4975 4976 (.branch 4883 4884 .empty .empty) .empty)

private def hitSet181 : CodeSet :=
  (.branch 28124 28125 (.branch 28010 28011 .empty .empty) (.branch 28216 28217 .empty .empty))

private def hitSet182 : CodeSet :=
  (.branch 4446 4447 (.branch 4402 4403 .empty .empty) (.branch 4494 4495 .empty .empty))

private def hitSet183 : CodeSet :=
  (.branch 1505 1506 (.branch 1492 1493 (.branch 1490 1491 .empty .empty) .empty) (.branch 1634 1635 (.branch 1516 1517 .empty .empty) .empty))

private def hitSet184 : CodeSet :=
  (.branch 4465 4466 (.branch 4371 4372 (.branch 4352 4353 (.branch 4350 4351 .empty .empty) (.branch 4369 4370 .empty .empty)) (.branch 4423 4424 (.branch 4373 4374 .empty .empty) (.branch 4431 4432 .empty .empty))) (.branch 14947 14948 (.branch 4469 4470 (.branch 4467 4468 .empty .empty) (.branch 14934 14935 .empty .empty)) (.branch 14977 14978 (.branch 14951 14952 .empty .empty) (.branch 15045 15046 .empty .empty))))

private def hitSet185 : CodeSet :=
  (.branch 4516 4517 (.branch 4374 4375 (.branch 4370 4371 (.branch 4353 4354 .empty .empty) (.branch 4372 4373 .empty .empty)) (.branch 4466 4467 (.branch 4464 4465 .empty .empty) (.branch 4468 4469 .empty .empty))) (.branch 15009 15010 (.branch 14935 14936 (.branch 4590 4591 .empty .empty) (.branch 14950 14951 .empty .empty)) (.branch 15046 15047 (.branch 15042 15043 .empty .empty) (.branch 15158 15159 .empty .empty))))

private def hitSet186 : CodeSet :=
  (.branch 4482 4483 (.branch 4448 4449 (.branch 4386 4387 (.branch 4382 4383 (.branch 4376 4377 .empty .empty) .empty) (.branch 4441 4442 (.branch 4389 4390 .empty .empty) .empty)) (.branch 4474 4475 (.branch 4452 4453 (.branch 4450 4451 .empty .empty) .empty) (.branch 4476 4477 .empty .empty))) (.branch 15023 15024 (.branch 14958 14959 (.branch 4599 4600 (.branch 4513 4514 .empty .empty) .empty) (.branch 14962 14963 .empty .empty)) (.branch 15056 15057 (.branch 15052 15053 (.branch 15027 15028 .empty .empty) .empty) (.branch 15194 15195 .empty .empty))))

private def hitSet187 : CodeSet :=
  (.branch 27527 27531 (.branch 27465 27469 (.branch 27449 27453 (.branch 27435 27437 .empty .empty) (.branch 27460 27461 .empty .empty)) (.branch 27480 27481 (.branch 27478 27479 .empty .empty) .empty)) (.branch 27558 27559 (.branch 27556 27557 (.branch 27552 27554 .empty .empty) .empty) (.branch 27722 27723 (.branch 27718 27720 .empty .empty) .empty)))

private def hitSet188 : CodeSet :=
  (.branch 4475 4476 (.branch 4385 4386 (.branch 4375 4376 (.branch 4358 4364 (.branch 4341 4342 .empty .empty) .empty) (.branch 4383 4384 (.branch 4381 4382 .empty .empty) .empty)) (.branch 4417 4418 (.branch 4412 4413 (.branch 4405 4406 .empty .empty) .empty) (.branch 4425 4426 .empty .empty))) (.branch 14957 14958 (.branch 14923 14924 (.branch 4479 4480 (.branch 4477 4478 .empty .empty) .empty) (.branch 14939 14941 (.branch 14936 14937 .empty .empty) .empty)) (.branch 15055 15056 (.branch 14963 14964 (.branch 14959 14960 .empty .empty) .empty) (.branch 15105 15106 .empty .empty))))

private def hitSet189 : CodeSet :=
  (.branch 28007 28008 .empty .empty)

private def hitSet190 : CodeSet :=
  (.branch 21329 21330 (.branch 12618 12619 .empty .empty) .empty)

private def hitSet191 : CodeSet :=
  (.branch 12050 12051 (.branch 12037 12038 .empty .empty) (.branch 12072 12073 .empty .empty))

private def hitSet192 : CodeSet :=
  (.branch 12137 12138 (.branch 12071 12072 .empty .empty) (.branch 12181 12182 .empty .empty))

private def hitSet193 : CodeSet :=
  (.branch 21210 21211 (.branch 12662 12663 (.branch 12552 12553 .empty .empty) .empty) (.branch 21214 21215 .empty .empty))

private def hitSet194 : CodeSet :=
  (.branch 1002 1003 (.branch 998 999 (.branch 985 986 .empty .empty) (.branch 1000 1001 .empty .empty)) (.branch 1006 1007 (.branch 1004 1005 .empty .empty) (.branch 1056 1057 .empty .empty)))

private def hitSet195 : CodeSet :=
  (.branch 13514 13515 (.branch 2932 2933 .empty .empty) .empty)

private def hitSet196 : CodeSet :=
  (.branch 28085 28086 (.branch 28020 28021 .empty .empty) (.branch 28126 28127 .empty .empty))

private def hitSet197 : CodeSet :=
  (.branch 13515 13516 (.branch 2933 2934 .empty .empty) (.branch 13625 13626 .empty .empty))

private def hitSet198 : CodeSet :=
  (.branch 2462 2463 (.branch 2452 2453 (.branch 2432 2433 (.branch 2417 2418 .empty .empty) .empty) (.branch 2458 2459 .empty .empty)) (.branch 13034 13035 (.branch 12999 13000 (.branch 2465 2466 .empty .empty) .empty) (.branch 13128 13129 .empty .empty)))

private def hitSet199 : CodeSet :=
  (.branch 2553 2554 (.branch 2529 2530 (.branch 2517 2518 (.branch 2451 2452 .empty .empty) .empty) (.branch 2551 2552 .empty .empty)) (.branch 13035 13036 (.branch 13033 13034 (.branch 2555 2556 .empty .empty) .empty) (.branch 13099 13100 .empty .empty)))

private def hitSet200 : CodeSet :=
  (.branch 11107 11108 (.branch 11101 11102 (.branch 11086 11087 (.branch 11084 11085 .empty .empty) .empty) (.branch 11105 11106 (.branch 11103 11104 .empty .empty) .empty)) (.branch 11167 11168 (.branch 11165 11166 (.branch 11157 11158 .empty .empty) .empty) (.branch 11171 11172 (.branch 11169 11170 .empty .empty) .empty)))

private def hitSet201 : CodeSet :=
  (.branch 14476 14477 (.branch 3894 3895 .empty .empty) (.branch 14572 14573 .empty .empty))

private def hitSet202 : CodeSet :=
  (.branch 14477 14478 (.branch 3895 3896 .empty .empty) (.branch 14479 14480 .empty .empty))

private def hitSet203 : CodeSet :=
  (.branch 3520 3521 (.branch 3514 3515 (.branch 3414 3415 (.branch 3379 3380 .empty .empty) .empty) (.branch 3518 3519 .empty .empty)) (.branch 13996 13997 (.branch 13961 13962 .empty .empty) (.branch 13998 13999 .empty .empty)))

private def hitSet204 : CodeSet :=
  (.branch 3479 3480 (.branch 3423 3424 (.branch 3421 3422 (.branch 3413 3414 .empty .empty) .empty) (.branch 3463 3464 .empty .empty)) (.branch 14061 14062 (.branch 13995 13996 .empty .empty) (.branch 14091 14092 .empty .empty)))

private def hitSet205 : CodeSet :=
  (.branch 1022 1023 (.branch 1015 1016 (.branch 1013 1014 (.branch 1009 1010 .empty .empty) .empty) (.branch 1019 1020 .empty .empty)) (.branch 1078 1079 (.branch 1074 1076 .empty .empty) (.branch 1080 1085 .empty .empty)))

private def hitSet206 : CodeSet :=
  (.branch 27460 27461 (.branch 27432 27433 (.branch 27430 27431 .empty .empty) (.branch 27447 27453 .empty .empty)) (.branch 27527 27531 (.branch 27468 27469 .empty .empty) (.branch 27553 27554 .empty .empty)))

private def hitSet207 : CodeSet :=
  (.branch 15438 15439 (.branch 4856 4857 .empty .empty) (.branch 15442 15443 .empty .empty))

private def hitSet208 : CodeSet :=
  (.branch 15439 15440 (.branch 4907 4908 (.branch 4857 4858 .empty .empty) .empty) (.branch 15535 15536 .empty .empty))

private def hitSet209 : CodeSet :=
  (.branch 4479 4480 (.branch 4475 4476 (.branch 4441 4442 (.branch 4375 4376 .empty .empty) .empty) (.branch 4477 4478 .empty .empty)) (.branch 14961 14962 (.branch 14959 14960 (.branch 14957 14958 .empty .empty) .empty) (.branch 15023 15024 .empty .empty)))

private def hitSet210 : CodeSet :=
  (.branch 4426 4427 (.branch 4382 4383 (.branch 4376 4377 (.branch 4341 4342 .empty .empty) .empty) (.branch 4389 4390 (.branch 4386 4387 .empty .empty) .empty)) (.branch 15052 15053 (.branch 14958 14959 (.branch 14923 14924 .empty .empty) .empty) (.branch 15070 15071 (.branch 15054 15055 .empty .empty) .empty)))

private def hitSet211 : CodeSet :=
  (.branch 11152 11153 (.branch 11116 11117 (.branch 11114 11115 (.branch 11110 11111 .empty .empty) .empty) (.branch 11123 11124 (.branch 11120 11121 .empty .empty) .empty)) (.branch 11175 11176 (.branch 11156 11157 (.branch 11154 11155 .empty .empty) .empty) (.branch 11181 11187 .empty .empty)))

private def hitSet212 : CodeSet :=
  (.branch 27460 27461 (.branch 27436 27437 (.branch 27432 27433 (.branch 27430 27431 .empty .empty) .empty) (.branch 27447 27453 .empty .empty)) (.branch 27552 27554 (.branch 27527 27531 (.branch 27467 27469 .empty .empty) .empty) (.branch 27556 27557 .empty .empty)))

private def hitSet213 : CodeSet :=
  (.branch 16400 16401 (.branch 5818 5819 .empty .empty) (.branch 16496 16497 .empty .empty))

private def hitSet214 : CodeSet :=
  (.branch 16401 16402 (.branch 5819 5820 .empty .empty) (.branch 16403 16404 .empty .empty))

private def hitSet215 : CodeSet :=
  (.branch 1004 1005 (.branch 998 999 (.branch 985 986 .empty .empty) (.branch 1002 1003 .empty .empty)) (.branch 1056 1057 (.branch 1006 1007 .empty .empty) .empty))

private def hitSet216 : CodeSet :=
  (.branch 5442 5443 (.branch 5338 5339 (.branch 5321 5322 (.branch 5303 5304 .empty .empty) .empty) (.branch 5438 5439 .empty .empty)) (.branch 15920 15921 (.branch 15885 15886 (.branch 5444 5445 .empty .empty) .empty) (.branch 15922 15923 .empty .empty)))

private def hitSet217 : CodeSet :=
  (.branch 5403 5404 (.branch 5347 5348 (.branch 5345 5346 (.branch 5337 5338 .empty .empty) .empty) (.branch 5387 5388 .empty .empty)) (.branch 16015 16016 (.branch 15985 15986 (.branch 15919 15920 .empty .empty) .empty) (.branch 16033 16034 .empty .empty)))

private def hitSet218 : CodeSet :=
  (.branch 17362 17363 (.branch 6780 6781 .empty .empty) (.branch 17366 17367 .empty .empty))

private def hitSet219 : CodeSet :=
  (.branch 17363 17364 (.branch 6831 6832 (.branch 6781 6782 .empty .empty) .empty) (.branch 17459 17460 .empty .empty))

private def hitSet220 : CodeSet :=
  (.branch 16881 16882 (.branch 6401 6402 (.branch 6365 6366 (.branch 6299 6300 .empty .empty) .empty) (.branch 6403 6404 .empty .empty)) (.branch 16885 16886 (.branch 16883 16884 .empty .empty) (.branch 16947 16948 .empty .empty)))

private def hitSet221 : CodeSet :=
  (.branch 11107 11108 (.branch 11103 11104 (.branch 11086 11087 (.branch 11084 11085 .empty .empty) .empty) (.branch 11105 11106 .empty .empty)) (.branch 11169 11170 (.branch 11167 11168 (.branch 11157 11158 .empty .empty) .empty) (.branch 11171 11172 .empty .empty)))

private def hitSet222 : CodeSet :=
  (.branch 6350 6351 (.branch 6300 6301 (.branch 6284 6285 (.branch 6265 6266 .empty .empty) .empty) (.branch 6313 6314 (.branch 6310 6311 .empty .empty) .empty)) (.branch 16976 16977 (.branch 16882 16883 (.branch 16847 16848 .empty .empty) .empty) (.branch 16996 16997 (.branch 16978 16979 .empty .empty) .empty)))

private def hitSet223 : CodeSet :=
  (.branch 28076 28077 (.branch 28013 28014 .empty .empty) (.branch 28108 28109 .empty .empty))

private def hitSet224 : CodeSet :=
  (.branch 18324 18325 (.branch 7742 7743 .empty .empty) (.branch 18420 18421 .empty .empty))

private def hitSet225 : CodeSet :=
  (.branch 18325 18326 (.branch 7743 7744 .empty .empty) (.branch 18327 18328 .empty .empty))

private def hitSet226 : CodeSet :=
  (.branch 7368 7369 (.branch 7262 7263 (.branch 7247 7248 (.branch 7227 7228 .empty .empty) .empty) (.branch 7366 7367 .empty .empty)) (.branch 17846 17847 (.branch 17844 17845 (.branch 17809 17810 .empty .empty) .empty) (.branch 17850 17851 .empty .empty)))

private def hitSet227 : CodeSet :=
  (.branch 17843 17844 (.branch 7311 7312 (.branch 7271 7272 (.branch 7261 7262 .empty .empty) .empty) (.branch 7327 7328 .empty .empty)) (.branch 17943 17944 (.branch 17939 17940 (.branch 17909 17910 .empty .empty) .empty) (.branch 17959 17960 .empty .empty)))

private def hitSet228 : CodeSet :=
  (.branch 1074 1076 (.branch 1019 1020 (.branch 1015 1016 (.branch 1009 1010 .empty .empty) .empty) (.branch 1022 1023 .empty .empty)) (.branch 1466 1467 (.branch 1082 1085 (.branch 1080 1081 .empty .empty) .empty) (.branch 1537 1538 .empty .empty)))

private def hitSet229 : CodeSet :=
  (.branch 5819 5820 .empty .empty)

private def hitSet230 : CodeSet :=
  (.branch 28029 28030 (.branch 28023 28024 .empty .empty) .empty)

private def hitSet231 : CodeSet :=
  (.branch 5971 5972 (.branch 5795 5796 .empty .empty) .empty)

private def hitSet232 : CodeSet :=
  (.branch 6010 6011 (.branch 5870 5871 .empty .empty) .empty)

private def hitSet233 : CodeSet :=
  (.branch 16038 16039 (.branch 15946 15947 .empty .empty) (.branch 16121 16122 .empty .empty))

private def hitSet234 : CodeSet :=
  (.branch 11641 11642 (.branch 11606 11607 (.branch 11591 11592 .empty .empty) (.branch 11617 11618 .empty .empty)) (.branch 11771 11772 (.branch 11708 11709 .empty .empty) .empty))

private def hitSet235 : CodeSet :=
  (.branch 5431 5432 (.branch 5385 5386 (.branch 5333 5334 (.branch 5314 5315 .empty .empty) (.branch 5335 5336 .empty .empty)) (.branch 5429 5430 (.branch 5427 5428 .empty .empty) .empty)) (.branch 15913 15914 (.branch 15896 15897 (.branch 5553 5554 .empty .empty) (.branch 15909 15910 .empty .empty)) (.branch 16009 16010 (.branch 16007 16008 .empty .empty) .empty)))

private def hitSet236 : CodeSet :=
  (.branch 5430 5431 (.branch 5336 5337 (.branch 5332 5333 (.branch 5315 5316 .empty .empty) (.branch 5334 5335 .empty .empty)) (.branch 5394 5395 (.branch 5389 5390 .empty .empty) (.branch 5428 5429 .empty .empty))) (.branch 15914 15915 (.branch 15897 15898 (.branch 5478 5479 .empty .empty) (.branch 15912 15913 .empty .empty)) (.branch 16004 16005 (.branch 15940 15941 .empty .empty) (.branch 16008 16009 .empty .empty))))

private def hitSet237 : CodeSet :=
  (.branch 5475 5476 (.branch 5403 5404 (.branch 5348 5349 (.branch 5344 5345 (.branch 5338 5339 .empty .empty) .empty) (.branch 5380 5381 (.branch 5351 5352 .empty .empty) .empty)) (.branch 5438 5439 (.branch 5413 5414 (.branch 5411 5412 .empty .empty) .empty) (.branch 5444 5445 .empty .empty))) (.branch 16000 16001 (.branch 15926 15927 (.branch 15924 15925 (.branch 15920 15921 .empty .empty) .empty) (.branch 15985 15987 .empty .empty)) (.branch 16068 16069 (.branch 16018 16019 (.branch 16014 16015 .empty .empty) .empty) (.branch 16157 16158 .empty .empty))))

private def hitSet238 : CodeSet :=
  (.branch 5439 5440 (.branch 5349 5350 (.branch 5337 5338 (.branch 5321 5326 (.branch 5303 5304 .empty .empty) .empty) (.branch 5347 5348 (.branch 5345 5346 .empty .empty) .empty)) (.branch 5387 5388 (.branch 5374 5375 (.branch 5368 5369 .empty .empty) .empty) (.branch 5437 5438 .empty .empty))) (.branch 15919 15920 (.branch 15885 15886 (.branch 5562 5563 (.branch 5441 5442 .empty .empty) .empty) (.branch 15901 15904 (.branch 15898 15899 .empty .empty) .empty)) (.branch 16017 16018 (.branch 15925 15926 (.branch 15921 15922 .empty .empty) .empty) (.branch 16019 16020 .empty .empty))))

private def hitSet239 : CodeSet :=
  (.branch 27527 27531 (.branch 27464 27469 (.branch 27449 27453 (.branch 27434 27437 .empty .empty) (.branch 27460 27461 .empty .empty)) (.branch 27480 27481 (.branch 27478 27479 .empty .empty) (.branch 27482 27483 .empty .empty))) (.branch 27560 27561 (.branch 27556 27557 (.branch 27552 27554 .empty .empty) (.branch 27558 27559 .empty .empty)) (.branch 27722 27723 (.branch 27718 27720 .empty .empty) .empty)))

private def hitSet240 : CodeSet :=
  (.branch 11582 11583 (.branch 11567 11568 .empty .empty) (.branch 11644 11645 .empty .empty))

private def hitSet241 : CodeSet :=
  (.branch 13492 13493 (.branch 3019 3020 (.branch 2910 2911 .empty .empty) .empty) (.branch 13505 13506 .empty .empty))

private def hitSet242 : CodeSet :=
  (.branch 1494 1495 (.branch 1492 1493 (.branch 1490 1491 .empty .empty) .empty) (.branch 1557 1560 (.branch 1555 1556 .empty .empty) .empty))

private def hitSet243 : CodeSet :=
  (.branch 2449 2450 (.branch 2432 2433 (.branch 2428 2429 (.branch 2417 2418 .empty .empty) .empty) (.branch 2447 2448 .empty .empty)) (.branch 13010 13011 (.branch 12999 13000 (.branch 2499 2500 .empty .empty) .empty) (.branch 13119 13120 .empty .empty)))

private def hitSet244 : CodeSet :=
  (.branch 14454 14455 (.branch 3872 3873 (.branch 3870 3871 .empty .empty) .empty) (.branch 14563 14564 .empty .empty))

private def hitSet245 : CodeSet :=
  (.branch 14453 14454 (.branch 3982 3983 (.branch 3871 3872 .empty .empty) .empty) (.branch 14468 14469 .empty .empty))

private def hitSet246 : CodeSet :=
  (.branch 11641 11642 (.branch 11595 11596 (.branch 11591 11592 .empty .empty) (.branch 11631 11632 .empty .empty)) (.branch 11668 11669 (.branch 11656 11657 .empty .empty) .empty))

private def hitSet247 : CodeSet :=
  (.branch 3507 3508 (.branch 3395 3396 (.branch 3390 3391 (.branch 3379 3380 .empty .empty) .empty) (.branch 3505 3506 (.branch 3501 3502 .empty .empty) .empty)) (.branch 13985 13986 (.branch 13972 13973 (.branch 13961 13962 .empty .empty) .empty) (.branch 13987 13988 .empty .empty)))

private def hitSet248 : CodeSet :=
  (.branch 1481 1482 (.branch 1466 1467 .empty .empty) (.branch 1483 1484 .empty .empty))

private def hitSet249 : CodeSet :=
  (.branch 15524 15525 (.branch 15415 15416 (.branch 4833 4834 .empty .empty) .empty) (.branch 15526 15527 .empty .empty))

private def hitSet250 : CodeSet :=
  (.branch 15429 15430 (.branch 15416 15417 (.branch 4834 4835 .empty .empty) .empty) (.branch 15431 15432 .empty .empty))

private def hitSet251 : CodeSet :=
  (.branch 4423 4424 (.branch 4371 4372 (.branch 4352 4353 (.branch 4341 4342 .empty .empty) .empty) (.branch 4373 4374 .empty .empty)) (.branch 15043 15044 (.branch 14934 14935 (.branch 14923 14924 .empty .empty) .empty) (.branch 15045 15046 .empty .empty)))

private def hitSet252 : CodeSet :=
  (.branch 16377 16378 (.branch 5795 5796 .empty .empty) (.branch 16392 16393 .empty .empty))

private def hitSet253 : CodeSet :=
  (.branch 16378 16379 (.branch 5796 5797 (.branch 5794 5795 .empty .empty) .empty) (.branch 16487 16488 .empty .empty))

private def hitSet254 : CodeSet :=
  (.branch 11584 11585 (.branch 11582 11583 (.branch 11567 11568 .empty .empty) .empty) (.branch 11646 11647 (.branch 11644 11645 .empty .empty) .empty))

private def hitSet255 : CodeSet :=
  (.branch 15885 15886 (.branch 5429 5430 (.branch 5314 5315 (.branch 5303 5304 .empty .empty) .empty) (.branch 5431 5432 .empty .empty)) (.branch 15909 15910 (.branch 15896 15897 .empty .empty) (.branch 15911 15912 .empty .empty)))

private def hitSet256 : CodeSet :=
  (.branch 17448 17449 (.branch 17339 17340 (.branch 6757 6758 .empty .empty) .empty) (.branch 17450 17451 .empty .empty))

private def hitSet257 : CodeSet :=
  (.branch 17353 17354 (.branch 17340 17341 (.branch 6758 6759 .empty .empty) .empty) (.branch 17355 17356 .empty .empty))

private def hitSet258 : CodeSet :=
  (.branch 6347 6348 (.branch 6284 6285 (.branch 6276 6277 (.branch 6265 6266 .empty .empty) .empty) (.branch 6297 6298 .empty .empty)) (.branch 16967 16968 (.branch 16858 16859 (.branch 16847 16848 .empty .empty) .empty) (.branch 16969 16970 .empty .empty)))

private def hitSet259 : CodeSet :=
  (.branch 1555 1556 (.branch 1494 1495 (.branch 1492 1493 (.branch 1490 1491 .empty .empty) .empty) (.branch 1496 1497 .empty .empty)) (.branch 1561 1562 (.branch 1557 1560 .empty .empty) (.branch 1570 1571 .empty .empty)))

private def hitSet260 : CodeSet :=
  (.branch 6781 6782 .empty .empty)

private def hitSet261 : CodeSet :=
  (.branch 6933 6934 (.branch 6757 6758 .empty .empty) .empty)

private def hitSet262 : CodeSet :=
  (.branch 6899 6900 (.branch 6807 6808 .empty .empty) .empty)

private def hitSet263 : CodeSet :=
  (.branch 28122 28123 (.branch 28012 28013 .empty .empty) (.branch 28218 28219 .empty .empty))

private def hitSet264 : CodeSet :=
  (.branch 6381 6382 (.branch 6326 6327 .empty .empty) (.branch 6418 6419 .empty .empty))

private def hitSet265 : CodeSet :=
  (.branch 1507 1508 (.branch 1481 1482 (.branch 1466 1467 .empty .empty) (.branch 1505 1506 .empty .empty)) (.branch 1543 1544 (.branch 1516 1517 .empty .empty) (.branch 1598 1599 .empty .empty)))

private def hitSet266 : CodeSet :=
  (.branch 27468 27469 (.branch 27451 27453 (.branch 27448 27449 (.branch 27432 27433 .empty .empty) .empty) (.branch 27460 27461 .empty .empty)) (.branch 27719 27720 (.branch 27553 27554 (.branch 27528 27531 .empty .empty) .empty) (.branch 27722 27723 .empty .empty)))

private def hitSet267 : CodeSet :=
  (.branch 6393 6394 (.branch 6297 6298 (.branch 6276 6277 (.branch 6274 6275 .empty .empty) (.branch 6295 6296 .empty .empty)) (.branch 6357 6358 (.branch 6347 6348 .empty .empty) (.branch 6391 6392 .empty .empty))) (.branch 16877 16878 (.branch 16871 16872 (.branch 16858 16859 .empty .empty) (.branch 16875 16876 .empty .empty)) (.branch 16969 16970 (.branch 16903 16904 .empty .empty) (.branch 16971 16972 .empty .empty))))

private def hitSet268 : CodeSet :=
  (.branch 16859 16860 (.branch 6390 6391 (.branch 6296 6297 (.branch 6277 6278 .empty .empty) (.branch 6298 6299 .empty .empty)) (.branch 6440 6441 (.branch 6392 6393 .empty .empty) (.branch 6516 6517 .empty .empty))) (.branch 16966 16967 (.branch 16876 16877 (.branch 16874 16875 .empty .empty) (.branch 16933 16934 .empty .empty)) (.branch 16972 16973 (.branch 16970 16971 .empty .empty) (.branch 17084 17085 .empty .empty))))

private def hitSet269 : CodeSet :=
  (.branch 16882 16883 (.branch 6376 6377 (.branch 6313 6314 (.branch 6310 6311 (.branch 6300 6301 .empty .empty) .empty) (.branch 6374 6375 (.branch 6365 6366 .empty .empty) .empty)) (.branch 6437 6438 (.branch 6406 6407 (.branch 6400 6401 .empty .empty) .empty) (.branch 6525 6526 .empty .empty))) (.branch 16953 16954 (.branch 16947 16948 (.branch 16888 16889 (.branch 16886 16887 .empty .empty) .empty) (.branch 16951 16952 .empty .empty)) (.branch 16982 16983 (.branch 16980 16981 (.branch 16976 16977 .empty .empty) .empty) (.branch 17120 17121 .empty .empty))))

private def hitSet270 : CodeSet :=
  (.branch 6403 6404 (.branch 6331 6332 (.branch 6299 6300 (.branch 6284 6288 (.branch 6265 6266 .empty .empty) .empty) (.branch 6309 6310 (.branch 6307 6308 .empty .empty) .empty)) (.branch 6349 6350 (.branch 6343 6344 (.branch 6336 6337 .empty .empty) .empty) (.branch 6401 6402 .empty .empty))) (.branch 16887 16888 (.branch 16863 16867 (.branch 16860 16861 (.branch 16847 16848 .empty .empty) .empty) (.branch 16883 16884 (.branch 16881 16882 .empty .empty) .empty)) (.branch 16981 16982 (.branch 16979 16980 (.branch 16889 16890 .empty .empty) .empty) (.branch 17031 17032 .empty .empty))))

private def hitSet271 : CodeSet :=
  (.branch 21210 21211 (.branch 12662 12663 (.branch 12552 12553 .empty .empty) .empty) (.branch 21216 21217 (.branch 21214 21215 .empty .empty) .empty))

private def hitSet272 : CodeSet :=
  (.branch 1018 1019 (.branch 1012 1013 (.branch 1010 1011 (.branch 1008 1009 .empty .empty) .empty) (.branch 1016 1017 .empty .empty)) (.branch 1077 1079 (.branch 1074 1076 (.branch 1058 1059 .empty .empty) .empty) (.branch 1080 1085 .empty .empty)))

private def hitSet273 : CodeSet :=
  (.branch 3030 3031 (.branch 2932 2933 .empty .empty) (.branch 13514 13515 .empty .empty))

private def hitSet274 : CodeSet :=
  (.branch 13515 13516 (.branch 2937 2938 (.branch 2933 2934 .empty .empty) .empty) (.branch 13625 13626 .empty .empty))

private def hitSet275 : CodeSet :=
  (.branch 2553 2554 (.branch 2529 2530 (.branch 2517 2518 (.branch 2451 2452 .empty .empty) .empty) (.branch 2549 2550 .empty .empty)) (.branch 13035 13036 (.branch 13033 13034 (.branch 2555 2556 .empty .empty) .empty) (.branch 13099 13100 .empty .empty)))

private def hitSet276 : CodeSet :=
  (.branch 2465 2466 (.branch 2452 2453 (.branch 2432 2433 (.branch 2417 2418 .empty .empty) .empty) (.branch 2462 2463 (.branch 2456 2457 .empty .empty) .empty)) (.branch 13128 13129 (.branch 13034 13035 (.branch 12999 13000 .empty .empty) .empty) (.branch 13144 13145 .empty .empty)))

private def hitSet277 : CodeSet :=
  (.branch 11153 11154 (.branch 11117 11118 (.branch 11113 11114 (.branch 11109 11110 .empty .empty) .empty) (.branch 11151 11152 (.branch 11119 11120 .empty .empty) .empty)) (.branch 11175 11176 (.branch 11159 11160 (.branch 11155 11156 .empty .empty) .empty) (.branch 11181 11187 .empty .empty)))

private def hitSet278 : CodeSet :=
  (.branch 14477 14478 (.branch 3993 3994 (.branch 3895 3896 .empty .empty) .empty) (.branch 14479 14480 .empty .empty))

private def hitSet279 : CodeSet :=
  (.branch 1005 1006 (.branch 1001 1002 (.branch 986 987 .empty .empty) .empty) (.branch 1007 1008 .empty .empty))

private def hitSet280 : CodeSet :=
  (.branch 14476 14477 (.branch 3900 3901 (.branch 3894 3895 .empty .empty) .empty) (.branch 14588 14589 (.branch 14572 14573 .empty .empty) .empty))

private def hitSet281 : CodeSet :=
  (.branch 3518 3519 (.branch 3414 3415 (.branch 3395 3396 (.branch 3379 3380 .empty .empty) .empty) (.branch 3512 3513 .empty .empty)) (.branch 13996 13997 (.branch 13961 13962 (.branch 3520 3521 .empty .empty) .empty) (.branch 13998 13999 .empty .empty)))

private def hitSet282 : CodeSet :=
  (.branch 3479 3480 (.branch 3423 3424 (.branch 3419 3420 (.branch 3413 3414 .empty .empty) .empty) (.branch 3463 3464 .empty .empty)) (.branch 14091 14092 (.branch 14061 14062 (.branch 13995 13996 .empty .empty) .empty) (.branch 14107 14108 .empty .empty)))

private def hitSet283 : CodeSet :=
  (.branch 27478 27479 (.branch 27448 27453 (.branch 27435 27437 (.branch 27432 27433 .empty .empty) .empty) (.branch 27466 27469 (.branch 27460 27461 .empty .empty) .empty)) (.branch 27556 27557 (.branch 27552 27554 (.branch 27528 27531 .empty .empty) .empty) (.branch 27558 27559 .empty .empty)))

private def hitSet284 : CodeSet :=
  (.branch 15439 15440 (.branch 4907 4908 (.branch 4857 4858 .empty .empty) .empty) (.branch 15551 15552 (.branch 15535 15536 .empty .empty) .empty))

private def hitSet285 : CodeSet :=
  (.branch 11108 11109 (.branch 11102 11103 (.branch 11087 11088 .empty .empty) (.branch 11106 11107 .empty .empty)) (.branch 11168 11169 (.branch 11166 11167 .empty .empty) (.branch 11170 11171 .empty .empty)))

private def hitSet286 : CodeSet :=
  (.branch 14957 14958 (.branch 4477 4478 (.branch 4441 4442 (.branch 4375 4376 .empty .empty) .empty) (.branch 4479 4480 .empty .empty)) (.branch 14961 14962 (.branch 14959 14960 .empty .empty) (.branch 15023 15024 .empty .empty)))

private def hitSet287 : CodeSet :=
  (.branch 4426 4427 (.branch 4376 4377 (.branch 4358 4359 (.branch 4341 4342 .empty .empty) .empty) (.branch 4389 4390 (.branch 4386 4387 .empty .empty) .empty)) (.branch 15052 15053 (.branch 14958 14959 (.branch 14923 14924 .empty .empty) .empty) (.branch 15054 15055 .empty .empty)))

private def hitSet288 : CodeSet :=
  (.branch 28074 28075 (.branch 28011 28012 .empty .empty) (.branch 28106 28107 .empty .empty))

private def hitSet289 : CodeSet :=
  (.branch 16496 16497 (.branch 16400 16401 (.branch 5818 5819 .empty .empty) .empty) (.branch 16498 16499 .empty .empty))

private def hitSet290 : CodeSet :=
  (.branch 16403 16404 (.branch 16401 16402 (.branch 5819 5820 .empty .empty) .empty) (.branch 16405 16406 .empty .empty))

private def hitSet291 : CodeSet :=
  (.branch 15885 15886 (.branch 5442 5443 (.branch 5338 5339 (.branch 5303 5304 .empty .empty) .empty) (.branch 5444 5445 .empty .empty)) (.branch 15922 15923 (.branch 15920 15921 .empty .empty) (.branch 15924 15925 .empty .empty)))

private def hitSet292 : CodeSet :=
  (.branch 15919 15920 (.branch 5387 5388 (.branch 5347 5348 (.branch 5337 5338 .empty .empty) .empty) (.branch 5403 5404 .empty .empty)) (.branch 16015 16016 (.branch 15985 15986 .empty .empty) (.branch 16017 16018 .empty .empty)))

private def hitSet293 : CodeSet :=
  (.branch 1080 1081 (.branch 1018 1019 (.branch 1010 1011 (.branch 1008 1009 .empty .empty) (.branch 1014 1015 .empty .empty)) (.branch 1074 1076 (.branch 1058 1059 .empty .empty) .empty)) (.branch 1466 1468 (.branch 1089 1090 (.branch 1082 1085 .empty .empty) .empty) (.branch 1537 1538 (.branch 1488 1489 .empty .empty) .empty)))

private def hitSet294 : CodeSet :=
  (.branch 7743 7744 .empty .empty)

private def hitSet295 : CodeSet :=
  (.branch 28030 28031 (.branch 28025 28026 .empty .empty) .empty)

private def hitSet296 : CodeSet :=
  (.branch 7895 7896 (.branch 7719 7720 .empty .empty) .empty)

private def hitSet297 : CodeSet :=
  (.branch 7934 7935 (.branch 7794 7795 .empty .empty) .empty)

private def hitSet298 : CodeSet :=
  (.branch 17962 17963 (.branch 17870 17871 .empty .empty) (.branch 18047 18048 .empty .empty))

private def hitSet299 : CodeSet :=
  (.branch 11644 11645 (.branch 11606 11607 (.branch 11582 11583 (.branch 11567 11568 .empty .empty) .empty) (.branch 11616 11618 .empty .empty)) (.branch 11708 11709 (.branch 11699 11700 .empty .empty) (.branch 11771 11772 .empty .empty)))

private def hitSet300 : CodeSet :=
  (.branch 17820 17821 (.branch 7353 7354 (.branch 7259 7260 (.branch 7238 7239 .empty .empty) (.branch 7309 7310 .empty .empty)) (.branch 7479 7480 (.branch 7355 7356 .empty .empty) .empty)) (.branch 17931 17932 (.branch 17837 17838 (.branch 17833 17834 .empty .empty) (.branch 17839 17840 .empty .empty)) (.branch 17935 17936 (.branch 17933 17934 .empty .empty) .empty)))

private def hitSet301 : CodeSet :=
  (.branch 17821 17822 (.branch 7313 7314 (.branch 7258 7259 (.branch 7239 7240 .empty .empty) (.branch 7260 7261 .empty .empty)) (.branch 7354 7355 (.branch 7320 7321 .empty .empty) (.branch 7402 7403 .empty .empty))) (.branch 17866 17867 (.branch 17838 17839 (.branch 17836 17837 .empty .empty) (.branch 17840 17841 .empty .empty)) (.branch 17932 17933 (.branch 17928 17929 .empty .empty) (.branch 17934 17935 .empty .empty))))

private def hitSet302 : CodeSet :=
  (.branch 27467 27469 (.branch 27448 27449 (.branch 27436 27437 (.branch 27432 27433 .empty .empty) .empty) (.branch 27460 27461 (.branch 27451 27453 .empty .empty) .empty)) (.branch 27556 27557 (.branch 27552 27554 (.branch 27528 27531 .empty .empty) .empty) (.branch 27722 27723 (.branch 27719 27720 .empty .empty) .empty)))

private def hitSet303 : CodeSet :=
  (.branch 17850 17851 (.branch 7337 7338 (.branch 7275 7276 (.branch 7272 7273 (.branch 7262 7263 .empty .empty) .empty) (.branch 7327 7328 (.branch 7306 7307 .empty .empty) .empty)) (.branch 17844 17845 (.branch 7399 7400 (.branch 7368 7369 .empty .empty) .empty) (.branch 17848 17849 .empty .empty))) (.branch 17938 17939 (.branch 17916 17917 (.branch 17909 17911 (.branch 17857 17858 .empty .empty) .empty) (.branch 17924 17925 .empty .empty)) (.branch 17994 17995 (.branch 17944 17945 (.branch 17942 17943 .empty .empty) .empty) (.branch 18083 18084 .empty .empty))))

private def hitSet304 : CodeSet :=
  (.branch 7488 7489 (.branch 7294 7295 (.branch 7261 7262 (.branch 7247 7250 (.branch 7227 7228 .empty .empty) .empty) (.branch 7273 7274 (.branch 7271 7272 .empty .empty) .empty)) (.branch 7363 7364 (.branch 7311 7312 (.branch 7298 7299 .empty .empty) .empty) (.branch 7365 7366 .empty .empty))) (.branch 17849 17850 (.branch 17825 17830 (.branch 17822 17823 (.branch 17809 17810 .empty .empty) .empty) (.branch 17845 17846 (.branch 17843 17844 .empty .empty) .empty)) (.branch 17943 17944 (.branch 17941 17942 (.branch 17851 17852 .empty .empty) .empty) (.branch 17945 17946 .empty .empty))))

private def hitSet305 : CodeSet :=
  (.branch 13491 13492 (.branch 2926 2927 (.branch 2909 2910 .empty .empty) .empty) (.branch 13600 13601 .empty .empty))

private def hitSet306 : CodeSet :=
  (.branch 3021 3022 (.branch 3019 3020 (.branch 2910 2911 .empty .empty) .empty) (.branch 13505 13506 (.branch 13492 13493 .empty .empty) .empty))

private def hitSet307 : CodeSet :=
  (.branch 2449 2450 (.branch 2432 2433 (.branch 2428 2429 (.branch 2417 2418 .empty .empty) .empty) (.branch 2445 2446 .empty .empty)) (.branch 13010 13011 (.branch 12999 13000 (.branch 2499 2500 .empty .empty) .empty) (.branch 13119 13120 .empty .empty)))

private def hitSet308 : CodeSet :=
  (.branch 3889 3890 (.branch 3872 3873 (.branch 3870 3871 .empty .empty) .empty) (.branch 14563 14564 (.branch 14454 14455 .empty .empty) .empty))

private def hitSet309 : CodeSet :=
  (.branch 3984 3985 (.branch 3982 3983 (.branch 3871 3872 .empty .empty) .empty) (.branch 14468 14469 (.branch 14453 14454 .empty .empty) .empty))

private def hitSet310 : CodeSet :=
  (.branch 3507 3508 (.branch 3395 3396 (.branch 3390 3391 (.branch 3379 3380 .empty .empty) .empty) (.branch 3503 3504 (.branch 3501 3502 .empty .empty) .empty)) (.branch 13985 13986 (.branch 13972 13973 (.branch 13961 13962 .empty .empty) .empty) (.branch 13987 13988 .empty .empty)))

private def hitSet311 : CodeSet :=
  (.branch 15416 15417 (.branch 4945 4946 (.branch 4834 4835 .empty .empty) .empty) (.branch 15431 15432 (.branch 15429 15430 .empty .empty) .empty))

private def hitSet312 : CodeSet :=
  (.branch 4423 4424 (.branch 4358 4359 (.branch 4352 4353 (.branch 4341 4342 .empty .empty) .empty) (.branch 4373 4374 .empty .empty)) (.branch 15043 15044 (.branch 14934 14935 (.branch 14923 14924 .empty .empty) .empty) (.branch 15045 15046 .empty .empty)))

private def hitSet313 : CodeSet :=
  (.branch 8705 8706 .empty .empty)

private def hitSet314 : CodeSet :=
  (.branch 8857 8858 (.branch 8681 8682 .empty .empty) .empty)

private def hitSet315 : CodeSet :=
  (.branch 8823 8824 (.branch 8731 8732 .empty .empty) .empty)

private def hitSet316 : CodeSet :=
  (.branch 28119 28120 (.branch 28014 28015 .empty .empty) (.branch 28220 28221 .empty .empty))

private def hitSet317 : CodeSet :=
  (.branch 8306 8307 (.branch 8250 8251 .empty .empty) (.branch 8342 8343 .empty .empty))

private def hitSet318 : CodeSet :=
  (.branch 1586 1587 (.branch 1494 1495 (.branch 1492 1493 (.branch 1490 1491 .empty .empty) .empty) (.branch 1516 1517 (.branch 1504 1506 .empty .empty) .empty)) (.branch 1636 1637 (.branch 1634 1635 (.branch 1598 1599 .empty .empty) .empty) (.branch 1689 1690 .empty .empty)))

private def hitSet319 : CodeSet :=
  (.branch 18795 18796 (.branch 8271 8272 (.branch 8200 8201 (.branch 8198 8199 .empty .empty) (.branch 8221 8222 .empty .empty)) (.branch 8317 8318 (.branch 8283 8284 .empty .empty) (.branch 18782 18783 .empty .empty))) (.branch 18829 18830 (.branch 18801 18802 (.branch 18799 18800 .empty .empty) (.branch 18803 18804 .empty .empty)) (.branch 18895 18896 (.branch 18893 18894 .empty .empty) (.branch 18897 18898 .empty .empty))))

private def hitSet320 : CodeSet :=
  (.branch 18800 18801 (.branch 8364 8365 (.branch 8222 8223 (.branch 8201 8202 .empty .empty) (.branch 8316 8317 .empty .empty)) (.branch 18783 18784 (.branch 8442 8443 .empty .empty) (.branch 18798 18799 .empty .empty))) (.branch 18894 18895 (.branch 18857 18858 (.branch 18802 18803 .empty .empty) (.branch 18890 18891 .empty .empty)) (.branch 18898 18899 (.branch 18896 18897 .empty .empty) (.branch 19010 19011 .empty .empty))))

private def hitSet321 : CodeSet :=
  (.branch 27478 27479 (.branch 27451 27453 (.branch 27435 27437 (.branch 27432 27433 .empty .empty) (.branch 27448 27449 .empty .empty)) (.branch 27466 27469 (.branch 27460 27461 .empty .empty) .empty)) (.branch 27558 27559 (.branch 27552 27554 (.branch 27528 27531 .empty .empty) (.branch 27556 27557 .empty .empty)) (.branch 27722 27723 (.branch 27719 27720 .empty .empty) .empty)))

private def hitSet322 : CodeSet :=
  (.branch 18819 18820 (.branch 8361 8362 (.branch 8289 8290 (.branch 8234 8235 (.branch 8224 8225 .empty .empty) .empty) (.branch 8330 8331 (.branch 8300 8301 .empty .empty) .empty)) (.branch 18810 18811 (.branch 18806 18807 (.branch 8451 8452 .empty .empty) .empty) (.branch 18812 18813 .empty .empty))) (.branch 18900 18901 (.branch 18877 18878 (.branch 18875 18876 (.branch 18871 18872 .empty .empty) .empty) (.branch 18879 18880 .empty .empty)) (.branch 18912 18913 (.branch 18906 18907 (.branch 18904 18905 .empty .empty) .empty) (.branch 19046 19047 .empty .empty))))

private def hitSet323 : CodeSet :=
  (.branch 18784 18785 (.branch 8260 8261 (.branch 8223 8224 (.branch 8210 8212 (.branch 8189 8190 .empty .empty) .empty) (.branch 8257 8258 (.branch 8233 8234 .empty .empty) .empty)) (.branch 8327 8328 (.branch 8273 8274 (.branch 8269 8270 .empty .empty) .empty) (.branch 18771 18772 .empty .empty))) (.branch 18815 18816 (.branch 18807 18808 (.branch 18805 18806 (.branch 18787 18793 .empty .empty) .empty) (.branch 18813 18814 (.branch 18811 18812 .empty .empty) .empty)) (.branch 18907 18908 (.branch 18905 18906 (.branch 18903 18904 .empty .empty) .empty) (.branch 18957 18958 .empty .empty))))

private def hitSet324 : CodeSet :=
  (.branch 21214 21215 (.branch 12662 12663 (.branch 12552 12553 .empty .empty) (.branch 21210 21211 .empty .empty)) (.branch 21218 21219 (.branch 21216 21217 .empty .empty) .empty))

private def hitSet325 : CodeSet :=
  (.branch 27482 27483 (.branch 27463 27469 (.branch 27448 27453 (.branch 27432 27437 .empty .empty) (.branch 27460 27461 .empty .empty)) (.branch 27480 27481 (.branch 27478 27479 .empty .empty) .empty)) (.branch 27558 27559 (.branch 27552 27554 (.branch 27528 27531 .empty .empty) (.branch 27556 27557 .empty .empty)) (.branch 27562 27563 (.branch 27560 27561 .empty .empty) .empty)))

private def hitSet326 : CodeSet :=
  (.branch 3032 3033 (.branch 3030 3031 (.branch 2932 2933 .empty .empty) .empty) (.branch 13514 13515 .empty .empty))

private def hitSet327 : CodeSet :=
  (.branch 2939 2940 (.branch 2937 2938 (.branch 2933 2934 .empty .empty) .empty) (.branch 13625 13626 (.branch 13515 13516 .empty .empty) .empty))

private def hitSet328 : CodeSet :=
  (.branch 2551 2552 (.branch 2529 2530 (.branch 2517 2518 (.branch 2451 2452 .empty .empty) .empty) (.branch 2549 2550 .empty .empty)) (.branch 13035 13036 (.branch 13033 13034 (.branch 2555 2556 .empty .empty) .empty) (.branch 13099 13100 .empty .empty)))

private def hitSet329 : CodeSet :=
  (.branch 2462 2463 (.branch 2452 2453 (.branch 2432 2433 (.branch 2417 2418 .empty .empty) .empty) (.branch 2458 2459 (.branch 2456 2457 .empty .empty) .empty)) (.branch 13128 13129 (.branch 13034 13035 (.branch 12999 13000 .empty .empty) .empty) (.branch 13144 13145 .empty .empty)))

private def hitSet330 : CodeSet :=
  (.branch 28072 28073 (.branch 28009 28010 .empty .empty) (.branch 28104 28105 .empty .empty))

private def hitSet331 : CodeSet :=
  (.branch 3995 3996 (.branch 3993 3994 (.branch 3895 3896 .empty .empty) .empty) (.branch 14479 14480 (.branch 14477 14478 .empty .empty) .empty))

private def hitSet332 : CodeSet :=
  (.branch 14476 14477 (.branch 3900 3901 (.branch 3894 3895 .empty .empty) (.branch 3902 3903 .empty .empty)) (.branch 14588 14589 (.branch 14572 14573 .empty .empty) .empty))

private def hitSet333 : CodeSet :=
  (.branch 3514 3515 (.branch 3414 3415 (.branch 3395 3396 (.branch 3379 3380 .empty .empty) .empty) (.branch 3512 3513 .empty .empty)) (.branch 13996 13997 (.branch 13961 13962 (.branch 3518 3519 .empty .empty) .empty) (.branch 13998 13999 .empty .empty)))

private def hitSet334 : CodeSet :=
  (.branch 3479 3480 (.branch 3421 3422 (.branch 3419 3420 (.branch 3413 3414 .empty .empty) .empty) (.branch 3463 3464 .empty .empty)) (.branch 14091 14092 (.branch 14061 14062 (.branch 13995 13996 .empty .empty) .empty) (.branch 14107 14108 .empty .empty)))

private def hitSet335 : CodeSet :=
  (.branch 1078 1079 (.branch 1019 1020 (.branch 1013 1014 (.branch 1009 1010 .empty .empty) (.branch 1015 1016 .empty .empty)) (.branch 1074 1076 (.branch 1022 1023 .empty .empty) .empty)) (.branch 1466 1467 (.branch 1082 1085 (.branch 1080 1081 .empty .empty) (.branch 1089 1090 .empty .empty)) (.branch 1537 1538 (.branch 1487 1488 .empty .empty) .empty)))

private def hitSet336 : CodeSet :=
  (.branch 9667 9668 .empty .empty)

private def hitSet337 : CodeSet :=
  (.branch 28065 28066 (.branch 28027 28028 .empty .empty) .empty)

private def hitSet338 : CodeSet :=
  (.branch 9819 9820 (.branch 9643 9644 .empty .empty) .empty)

private def hitSet339 : CodeSet :=
  (.branch 9858 9859 (.branch 9718 9719 .empty .empty) .empty)

private def hitSet340 : CodeSet :=
  (.branch 19886 19887 (.branch 19794 19795 .empty .empty) (.branch 19973 19974 .empty .empty))

private def hitSet341 : CodeSet :=
  (.branch 11641 11642 (.branch 11605 11607 (.branch 11595 11596 (.branch 11591 11592 .empty .empty) .empty) (.branch 11631 11632 (.branch 11617 11618 .empty .empty) .empty)) (.branch 11771 11772 (.branch 11708 11709 (.branch 11699 11700 .empty .empty) .empty) (.branch 11773 11774 .empty .empty)))

private def hitSet342 : CodeSet :=
  (.branch 19761 19762 (.branch 9405 9406 (.branch 9233 9234 (.branch 9162 9163 .empty .empty) (.branch 9279 9280 .empty .empty)) (.branch 19757 19758 (.branch 19744 19745 .empty .empty) .empty)) (.branch 19857 19858 (.branch 19765 19766 (.branch 19763 19764 .empty .empty) (.branch 19855 19856 .empty .empty)) (.branch 19861 19862 (.branch 19859 19860 .empty .empty) .empty)))

private def hitSet343 : CodeSet :=
  (.branch 19762 19763 (.branch 9246 9247 (.branch 9184 9185 (.branch 9163 9164 .empty .empty) (.branch 9237 9238 .empty .empty)) (.branch 19745 19746 (.branch 9326 9327 .empty .empty) (.branch 19760 19761 .empty .empty))) (.branch 19852 19853 (.branch 19766 19767 (.branch 19764 19765 .empty .empty) (.branch 19792 19793 .empty .empty)) (.branch 19858 19859 (.branch 19856 19857 .empty .empty) (.branch 19860 19861 .empty .empty))))

private def hitSet344 : CodeSet :=
  (.branch 19833 19834 (.branch 19768 19769 (.branch 9232 9233 (.branch 9196 9197 (.branch 9186 9187 .empty .empty) .empty) (.branch 9323 9324 (.branch 9251 9252 .empty .empty) .empty)) (.branch 19778 19779 (.branch 19774 19775 (.branch 19772 19773 .empty .empty) .empty) (.branch 19781 19782 .empty .empty))) (.branch 19866 19867 (.branch 19848 19849 (.branch 19842 19843 (.branch 19840 19841 .empty .empty) .empty) (.branch 19862 19863 .empty .empty)) (.branch 19874 19875 (.branch 19872 19873 (.branch 19868 19869 .empty .empty) .empty) (.branch 20009 20010 .empty .empty))))

private def hitSet345 : CodeSet :=
  (.branch 19746 19747 (.branch 9222 9223 (.branch 9185 9186 (.branch 9173 9174 (.branch 9151 9152 .empty .empty) .empty) (.branch 9220 9221 (.branch 9197 9198 .empty .empty) .empty)) (.branch 9414 9415 (.branch 9289 9290 (.branch 9235 9236 .empty .empty) .empty) (.branch 19733 19734 .empty .empty))) (.branch 19777 19778 (.branch 19769 19770 (.branch 19767 19768 (.branch 19749 19756 .empty .empty) .empty) (.branch 19775 19776 (.branch 19773 19774 .empty .empty) .empty)) (.branch 19869 19870 (.branch 19867 19868 (.branch 19865 19866 .empty .empty) .empty) (.branch 19871 19872 .empty .empty))))

private def hitSet346 : CodeSet :=
  (.branch 27480 27481 (.branch 27447 27453 (.branch 27432 27433 (.branch 27430 27431 .empty .empty) (.branch 27434 27437 .empty .empty)) (.branch 27465 27469 (.branch 27460 27461 .empty .empty) (.branch 27478 27479 .empty .empty))) (.branch 27558 27559 (.branch 27552 27554 (.branch 27527 27531 .empty .empty) (.branch 27556 27557 .empty .empty)) (.branch 27718 27720 (.branch 27560 27561 .empty .empty) (.branch 27722 27723 .empty .empty))))

private def hitSet347 : CodeSet :=
  (.branch 2928 2929 (.branch 2926 2927 (.branch 2909 2910 .empty .empty) .empty) (.branch 13600 13601 (.branch 13491 13492 .empty .empty) .empty))

private def hitSet348 : CodeSet :=
  (.branch 3023 3024 (.branch 3019 3020 (.branch 2910 2911 .empty .empty) (.branch 3021 3022 .empty .empty)) (.branch 13505 13506 (.branch 13492 13493 .empty .empty) .empty))

private def hitSet349 : CodeSet :=
  (.branch 2447 2448 (.branch 2432 2433 (.branch 2428 2429 (.branch 2417 2418 .empty .empty) .empty) (.branch 2445 2446 .empty .empty)) (.branch 13010 13011 (.branch 12999 13000 (.branch 2499 2500 .empty .empty) .empty) (.branch 13119 13120 .empty .empty)))

private def hitSet350 : CodeSet :=
  (.branch 1642 1643 .empty .empty)

private def hitSet351 : CodeSet :=
  (.branch 12999 13000 (.branch 2417 2418 .empty .empty) .empty)

private def hitSet352 : CodeSet :=
  (.branch 13011 13012 (.branch 2429 2430 .empty .empty) .empty)

private def hitSet353 : CodeSet :=
  (.branch 13033 13034 (.branch 2451 2452 .empty .empty) .empty)

private def hitSet354 : CodeSet :=
  (.branch 13034 13035 (.branch 2452 2453 .empty .empty) .empty)

private def hitSet355 : CodeSet :=
  (.branch 13099 13100 (.branch 2517 2518 .empty .empty) .empty)

private def hitSet356 : CodeSet :=
  (.branch 2998 2999 (.branch 2932 2933 .empty .empty) .empty)

private def hitSet357 : CodeSet :=
  (.branch 3192 3193 (.branch 2959 2960 .empty .empty) .empty)

private def hitSet358 : CodeSet :=
  (.branch 3086 3087 (.branch 3051 3052 .empty .empty) (.branch 3176 3177 .empty .empty))

private def hitSet359 : CodeSet :=
  (.branch 11767 11768 (.branch 11743 11744 .empty .empty) .empty)

private def hitSet360 : CodeSet :=
  (.branch 28127 28128 (.branch 28021 28022 .empty .empty) .empty)

private def hitSet361 : CodeSet :=
  (.branch 13961 13962 (.branch 3379 3380 .empty .empty) .empty)

private def hitSet362 : CodeSet :=
  (.branch 13973 13974 (.branch 3391 3392 .empty .empty) .empty)

private def hitSet363 : CodeSet :=
  (.branch 13995 13996 (.branch 3413 3414 .empty .empty) .empty)

private def hitSet364 : CodeSet :=
  (.branch 13996 13997 (.branch 3414 3415 .empty .empty) .empty)

private def hitSet365 : CodeSet :=
  (.branch 3960 3961 (.branch 3894 3895 .empty .empty) .empty)

private def hitSet366 : CodeSet :=
  (.branch 4154 4155 (.branch 3921 3922 .empty .empty) .empty)

private def hitSet367 : CodeSet :=
  (.branch 4138 4139 (.branch 4048 4049 .empty .empty) .empty)

private def hitSet368 : CodeSet :=
  (.branch 28010 28011 (.branch 27985 27986 .empty .empty) .empty)

private def hitSet369 : CodeSet :=
  (.branch 14923 14924 (.branch 4341 4342 .empty .empty) .empty)

private def hitSet370 : CodeSet :=
  (.branch 14935 14936 (.branch 4353 4354 .empty .empty) .empty)

private def hitSet371 : CodeSet :=
  (.branch 14957 14958 (.branch 4375 4376 .empty .empty) .empty)

private def hitSet372 : CodeSet :=
  (.branch 14958 14959 (.branch 4376 4377 .empty .empty) .empty)

private def hitSet373 : CodeSet :=
  (.branch 4922 4923 (.branch 4856 4857 .empty .empty) .empty)

private def hitSet374 : CodeSet :=
  (.branch 5116 5117 (.branch 4883 4884 .empty .empty) .empty)

private def hitSet375 : CodeSet :=
  (.branch 5010 5011 (.branch 4975 4976 .empty .empty) (.branch 5100 5101 .empty .empty))

private def hitSet376 : CodeSet :=
  (.branch 1617 1618 (.branch 1557 1558 (.branch 1555 1556 .empty .empty) .empty) (.branch 1723 1724 .empty .empty))

private def hitSet377 : CodeSet :=
  (.branch 28129 28130 (.branch 28023 28024 .empty .empty) .empty)

private def hitSet378 : CodeSet :=
  (.branch 15885 15886 (.branch 5303 5304 .empty .empty) .empty)

private def hitSet379 : CodeSet :=
  (.branch 15897 15898 (.branch 5315 5316 .empty .empty) .empty)

private def hitSet380 : CodeSet :=
  (.branch 15919 15920 (.branch 5337 5338 .empty .empty) .empty)

private def hitSet381 : CodeSet :=
  (.branch 15920 15921 (.branch 5338 5339 .empty .empty) .empty)

private def hitSet382 : CodeSet :=
  (.branch 5884 5885 (.branch 5818 5819 .empty .empty) .empty)

private def hitSet383 : CodeSet :=
  (.branch 6078 6079 (.branch 5845 5846 .empty .empty) .empty)

private def hitSet384 : CodeSet :=
  (.branch 6062 6063 (.branch 5972 5973 .empty .empty) .empty)

private def hitSet385 : CodeSet :=
  (.branch 11668 11669 (.branch 11656 11657 .empty .empty) (.branch 11718 11719 .empty .empty))

private def hitSet386 : CodeSet :=
  (.branch 27482 27483 (.branch 27464 27469 (.branch 27460 27461 (.branch 27451 27453 .empty .empty) .empty) (.branch 27480 27481 (.branch 27478 27479 .empty .empty) .empty)) (.branch 27719 27720 (.branch 27552 27553 (.branch 27528 27530 .empty .empty) .empty) (.branch 27722 27723 .empty .empty)))

private def hitSet387 : CodeSet :=
  (.branch 28012 28013 (.branch 27987 27988 .empty .empty) .empty)

private def hitSet388 : CodeSet :=
  (.branch 16847 16848 (.branch 6265 6266 .empty .empty) .empty)

private def hitSet389 : CodeSet :=
  (.branch 16859 16860 (.branch 6277 6278 .empty .empty) .empty)

private def hitSet390 : CodeSet :=
  (.branch 16881 16882 (.branch 6299 6300 .empty .empty) .empty)

private def hitSet391 : CodeSet :=
  (.branch 16882 16883 (.branch 6300 6301 .empty .empty) .empty)

private def hitSet392 : CodeSet :=
  (.branch 6846 6847 (.branch 6780 6781 .empty .empty) .empty)

private def hitSet393 : CodeSet :=
  (.branch 7040 7041 (.branch 6807 6808 .empty .empty) .empty)

private def hitSet394 : CodeSet :=
  (.branch 6934 6935 (.branch 6899 6900 .empty .empty) (.branch 7024 7025 .empty .empty))

private def hitSet395 : CodeSet :=
  (.branch 1656 1657 (.branch 1645 1646 (.branch 1642 1643 .empty .empty) .empty) (.branch 1782 1783 (.branch 1667 1668 .empty .empty) .empty))

private def hitSet396 : CodeSet :=
  (.branch 28131 28132 (.branch 28030 28031 .empty .empty) .empty)

private def hitSet397 : CodeSet :=
  (.branch 17809 17810 (.branch 7227 7228 .empty .empty) .empty)

private def hitSet398 : CodeSet :=
  (.branch 17821 17822 (.branch 7239 7240 .empty .empty) .empty)

private def hitSet399 : CodeSet :=
  (.branch 17843 17844 (.branch 7261 7262 .empty .empty) .empty)

private def hitSet400 : CodeSet :=
  (.branch 17844 17845 (.branch 7262 7263 .empty .empty) .empty)

private def hitSet401 : CodeSet :=
  (.branch 7808 7809 (.branch 7742 7743 .empty .empty) .empty)

private def hitSet402 : CodeSet :=
  (.branch 8002 8003 (.branch 7769 7770 .empty .empty) .empty)

private def hitSet403 : CodeSet :=
  (.branch 7986 7987 (.branch 7896 7897 .empty .empty) .empty)

private def hitSet404 : CodeSet :=
  (.branch 11746 11748 (.branch 11743 11744 .empty .empty) (.branch 11767 11769 .empty .empty))

private def hitSet405 : CodeSet :=
  (.branch 28014 28015 (.branch 27989 27990 .empty .empty) .empty)

private def hitSet406 : CodeSet :=
  (.branch 18771 18772 (.branch 8189 8190 .empty .empty) .empty)

private def hitSet407 : CodeSet :=
  (.branch 18783 18784 (.branch 8201 8202 .empty .empty) .empty)

private def hitSet408 : CodeSet :=
  (.branch 18805 18806 (.branch 8223 8224 .empty .empty) .empty)

private def hitSet409 : CodeSet :=
  (.branch 18806 18807 (.branch 8224 8225 .empty .empty) .empty)

private def hitSet410 : CodeSet :=
  (.branch 8770 8771 (.branch 8704 8705 .empty .empty) .empty)

private def hitSet411 : CodeSet :=
  (.branch 8964 8965 (.branch 8731 8732 .empty .empty) .empty)

private def hitSet412 : CodeSet :=
  (.branch 8858 8859 (.branch 8823 8824 .empty .empty) (.branch 8948 8949 .empty .empty))

private def hitSet413 : CodeSet :=
  (.branch 1617 1618 (.branch 1557 1560 (.branch 1555 1556 .empty .empty) .empty) (.branch 1723 1726 .empty .empty))

private def hitSet414 : CodeSet :=
  (.branch 28133 28134 (.branch 28027 28028 .empty .empty) .empty)

private def hitSet415 : CodeSet :=
  (.branch 19733 19734 (.branch 9151 9152 .empty .empty) .empty)

private def hitSet416 : CodeSet :=
  (.branch 19745 19746 (.branch 9163 9164 .empty .empty) .empty)

private def hitSet417 : CodeSet :=
  (.branch 19767 19768 (.branch 9185 9186 .empty .empty) .empty)

private def hitSet418 : CodeSet :=
  (.branch 19768 19769 (.branch 9186 9187 .empty .empty) .empty)

private def hitSet419 : CodeSet :=
  (.branch 19833 19834 (.branch 9251 9252 .empty .empty) .empty)

private def hitSet420 : CodeSet :=
  (.branch 9732 9733 (.branch 9666 9667 .empty .empty) .empty)

private def hitSet421 : CodeSet :=
  (.branch 9926 9927 (.branch 9693 9694 .empty .empty) .empty)

private def hitSet422 : CodeSet :=
  (.branch 9910 9911 (.branch 9820 9821 .empty .empty) .empty)

private def hitSet423 : CodeSet :=
  (.branch 11668 11669 (.branch 11659 11661 (.branch 11656 11657 .empty .empty) .empty) (.branch 11718 11721 .empty .empty))

def query0 : Query CompactNode :=
  makeQuery reach6 (.split 78 (.split 39 (.split 19 (.split 9 (.split 4 (.split 2 (.split 1 (.leaf 10) (.leaf 0)) (.split 3 (.leaf 0) (.leaf 0))) (.split 6 (.split 5 (.leaf 0) (.leaf 0)) (.split 7 (.leaf 0) (.split 8 (.leaf 0) (.leaf 0))))) (.split 14 (.split 11 (.split 10 (.leaf 0) (.leaf 0)) (.split 12 (.leaf 0) (.split 13 (.leaf 0) (.leaf 0)))) (.split 16 (.split 15 (.leaf 0) (.leaf 0)) (.split 17 (.leaf 0) (.split 18 (.leaf 0) (.leaf 0)))))) (.split 29 (.split 24 (.split 21 (.split 20 (.leaf 0) (.leaf 0)) (.split 22 (.leaf 0) (.split 23 (.leaf 0) (.leaf 0)))) (.split 26 (.split 25 (.leaf 0) (.leaf 0)) (.split 27 (.leaf 0) (.split 28 (.leaf 0) (.leaf 0))))) (.split 34 (.split 31 (.split 30 (.leaf 0) (.leaf 0)) (.split 32 (.leaf 0) (.split 33 (.leaf 0) (.leaf 0)))) (.split 36 (.split 35 (.leaf 0) (.leaf 0)) (.split 37 (.leaf 0) (.split 38 (.leaf 0) (.leaf 0))))))) (.split 58 (.split 48 (.split 43 (.split 41 (.split 40 (.leaf 0) (.leaf 0)) (.split 42 (.leaf 0) (.leaf 0))) (.split 45 (.split 44 (.leaf 0) (.leaf 0)) (.split 46 (.leaf 0) (.split 47 (.leaf 0) (.leaf 0))))) (.split 53 (.split 50 (.split 49 (.leaf 562949953421312) (.leaf 0)) (.split 51 (.leaf 0) (.split 52 (.leaf 0) (.leaf 9359042975663360)))) (.split 55 (.split 54 (.leaf 0) (.leaf 0)) (.split 56 (.leaf 0) (.split 57 (.leaf 0) (.leaf 0)))))) (.split 68 (.split 63 (.split 60 (.split 59 (.leaf 0) (.leaf 0)) (.split 61 (.leaf 0) (.split 62 (.leaf 0) (.leaf 0)))) (.split 65 (.split 64 (.leaf 0) (.leaf 0)) (.split 66 (.leaf 0) (.split 67 (.leaf 0) (.leaf 0))))) (.split 73 (.split 70 (.split 69 (.leaf 0) (.leaf 0)) (.split 71 (.leaf 0) (.split 72 (.leaf 0) (.leaf 0)))) (.split 75 (.split 74 (.leaf 0) (.leaf 0)) (.split 76 (.leaf 0) (.split 77 (.leaf 0) (.leaf 0)))))))) (.split 117 (.split 97 (.split 87 (.split 82 (.split 80 (.split 79 (.leaf 0) (.leaf 0)) (.split 81 (.leaf 0) (.leaf 0))) (.split 84 (.split 83 (.leaf 0) (.leaf 0)) (.split 85 (.leaf 0) (.split 86 (.leaf 0) (.leaf 4503599761588224))))) (.split 92 (.split 89 (.split 88 (.leaf 8192) (.leaf 2305843009213693952)) (.split 90 (.leaf 0) (.split 91 (.leaf 9007199254740992) (.leaf 0)))) (.split 94 (.split 93 (.leaf 0) (.leaf 0)) (.split 95 (.leaf 134348800) (.split 96 (.leaf 0) (.leaf 0)))))) (.split 107 (.split 102 (.split 99 (.split 98 (.leaf 0) (.leaf 0)) (.split 100 (.leaf 0) (.split 101 (.leaf 0) (.leaf 0)))) (.split 104 (.split 103 (.leaf 0) (.leaf 0)) (.split 105 (.leaf 137438953472) (.split 106 (.leaf 0) (.leaf 0))))) (.split 112 (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 0) (.split 111 (.leaf 0) (.leaf 0)))) (.split 114 (.split 113 (.leaf 0) (.leaf 0)) (.split 115 (.leaf 0) (.split 116 (.leaf 0) (.leaf 0))))))) (.split 137 (.split 127 (.split 122 (.split 119 (.split 118 (.leaf 0) (.leaf 0)) (.split 120 (.leaf 0) (.split 121 (.leaf 0) (.leaf 0)))) (.split 124 (.split 123 (.leaf 0) (.leaf 0)) (.split 125 (.leaf 0) (.split 126 (.leaf 0) (.leaf 0))))) (.split 132 (.split 129 (.split 128 (.leaf 0) (.leaf 0)) (.split 130 (.leaf 0) (.split 131 (.leaf 0) (.leaf 0)))) (.split 134 (.split 133 (.leaf 0) (.leaf 0)) (.split 135 (.leaf 0) (.split 136 (.leaf 0) (.leaf 0)))))) (.split 147 (.split 142 (.split 139 (.split 138 (.leaf 0) (.leaf 0)) (.split 140 (.leaf 0) (.split 141 (.leaf 0) (.leaf 4)))) (.split 144 (.split 143 (.leaf 0) (.leaf 0)) (.split 145 (.leaf 0) (.split 146 (.leaf 0) (.leaf 0))))) (.split 152 (.split 149 (.split 148 (.leaf 0) (.leaf 4503599627370496)) (.split 150 (.leaf 1073741824) (.split 151 (.leaf 0) (.leaf 0)))) (.split 154 (.split 153 (.leaf 0) (.leaf 0)) (.split 155 (.leaf 0) (.split 156 (.leaf 37154696925806592) (.leaf 0)))))))))
    [hitSet0, hitSet1, hitSet2, hitSet3, hitSet4, hitSet5, hitSet6, hitSet7, hitSet8, hitSet9, hitSet10, hitSet11, hitSet12, hitSet13, hitSet14, hitSet15, hitSet16, hitSet17, hitSet18, hitSet19, hitSet20, hitSet21]

def answers0 : List (List Nat) := [[8, 8, 1, 3, 2, 0], [4, 4, 5, 7, 2, 0], [4, 4, 3, 7, 4, 0], [4, 4, 1, 7, 6, 0]]

def query1 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 0)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 18446744073707454464)) (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 21 (.split 17 (.split 15 (.leaf 18446744073709551615) (.split 16 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 19 (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 20 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 25 (.split 23 (.split 22 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 24 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 27 (.split 26 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 28 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 40 (.split 38 (.split 37 (.leaf 18446744073709551615) (.leaf 4503599627370495)) (.split 39 (.leaf 9223372036854776832) (.leaf 0))) (.split 42 (.split 41 (.leaf 0) (.leaf 4530675101204480)) (.split 43 (.leaf 18446744073709551608) (.leaf 18446744073709551615))))) (.split 51 (.split 47 (.split 45 (.leaf 18446744073709551615) (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 49 (.split 48 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 50 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 55 (.split 53 (.split 52 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 54 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 73183493945295360) (.leaf 18446744073709420800))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 288230376151711743) (.split 106 (.leaf 538980352) (.leaf 67108864))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 16777216) (.leaf 33554432))) (.split 117 (.split 116 (.leaf 0) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 9070970929152))))))))
    [hitSet3, hitSet4, hitSet22, hitSet5, hitSet23, hitSet24, hitSet25, hitSet20, hitSet21, hitSet26, hitSet27, hitSet28, hitSet29, hitSet30, hitSet31, hitSet32]

def answers1 : List (List Nat) := [[8, 8, 1, 3, 2], [4, 4, 5, 7, 2], [4, 4, 3, 7, 4], [4, 4, 1, 7, 6]]

def query2 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 4398046511104) (.leaf 67108864))) (.split 6 (.split 5 (.leaf 0) (.leaf 17149707381026848752)) (.split 7 (.leaf 108051065802309615) (.leaf 9223372045453099024)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709549584) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 18446742974197923840) (.leaf 18446744073709551615)))) (.split 28 (.split 26 (.split 25 (.leaf 18446744073709551615) (.leaf 11285457720532008959)) (.split 27 (.leaf 18446744073709544011) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 67108863) (.leaf 18446744073707454464)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 13980017669361893375) (.leaf 1125899906842624)) (.split 57 (.leaf 1536) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 316659348799488) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 9223387979773378560))) (.split 64 (.split 63 (.leaf 0) (.leaf 4503599627370496)) (.split 65 (.leaf 0) (.split 66 (.leaf 4647714815446351872) (.leaf 0))))))))
    [hitSet33, hitSet34, hitSet35, hitSet26, hitSet36, hitSet37, hitSet38, hitSet39, hitSet40, hitSet41, hitSet31, hitSet42, hitSet43, hitSet44, hitSet45, hitSet46]

def answers2 : List (List Nat) := []

def query3 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 5637149243) (.split 2 (.leaf 18446744073709550592) (.leaf 18446744073709551615))) (.split 4 (.leaf 73671574028287) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18374686574323957759)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 2815784885683743) (.split 21 (.leaf 2920302899101696) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 8796108226560)) (.split 25 (.leaf 0) (.leaf 17600775979008))))))
    [hitSet47, hitSet48, hitSet49, hitSet26, hitSet50, hitSet51, hitSet52, hitSet53, hitSet31, hitSet54, hitSet55, hitSet56, hitSet57]

def answers3 : List (List Nat) := []

def query4 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 101453823) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 176161311) (.leaf 18446744073701163680))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 6968739881216376831)) (.split 12 (.leaf 18446744073692774402) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 72057594053132288)) (.split 25 (.leaf 288230376151711744) (.leaf 37383428898816))))))
    [hitSet58, hitSet59, hitSet26, hitSet60, hitSet61, hitSet62, hitSet63, hitSet53, hitSet31, hitSet64, hitSet65, hitSet66, hitSet67]

def answers4 : List (List Nat) := []

def query5 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 1738400494230962747) (.split 2 (.leaf 18446744073709550654) (.leaf 18446744073709551615))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 1733885856537640959) (.leaf 18446741874686296065)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 17293822589517920255) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 554076995679) (.split 21 (.leaf 70368758857728) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 35184387293184)) (.split 25 (.leaf 0) (.leaf 71468255805440))))))
    [hitSet68, hitSet69, hitSet70, hitSet26, hitSet71, hitSet72, hitSet73, hitSet53, hitSet31, hitSet74, hitSet75, hitSet76, hitSet77]

def answers5 : List (List Nat) := []

def query6 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 104706605055)))) (.split 9 (.split 7 (.leaf 18446744073709551488) (.split 8 (.leaf 10664524003781115935) (.leaf 18446744073702203392))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 12 (.leaf 998655625183363071) (.leaf 18446744004990075020))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 828954903647) (.split 21 (.leaf 668503084367872) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 288230376166916096)) (.split 25 (.leaf 1125899906842624) (.leaf 141287378386944))))))
    [hitSet78, hitSet79, hitSet26, hitSet80, hitSet81, hitSet82, hitSet83, hitSet53, hitSet31, hitSet84, hitSet85, hitSet86, hitSet87]

def answers6 : List (List Nat) := []

def query7 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 5368713787) (.split 2 (.leaf 18446744073709550592) (.leaf 18446744073709551615))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 13907115649320091647)))) (.split 9 (.split 7 (.leaf 18446744065119617028) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 307927126114303))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709486080) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 563916347278943) (.split 21 (.leaf 2920302898053120) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 140737503559680)) (.split 25 (.leaf 0) (.leaf 281749854617600))))))
    [hitSet88, hitSet89, hitSet90, hitSet26, hitSet91, hitSet92, hitSet93, hitSet94, hitSet53, hitSet31, hitSet95, hitSet96, hitSet97]

def answers7 : List (List Nat) := []

def query8 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18410715278352580607) (.split 8 (.leaf 167772703) (.leaf 18446744073701163648))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 17293822569102704639))))) (.split 19 (.split 16 (.split 14 (.leaf 562098039) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 2815784887256959) (.split 21 (.leaf 11927502153842688) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 1152921504622051328)) (.split 25 (.leaf 4503599627370496) (.leaf 563087929245696))))))
    [hitSet20, hitSet98, hitSet26, hitSet99, hitSet100, hitSet101, hitSet102, hitSet53, hitSet31, hitSet103, hitSet104, hitSet105, hitSet106]

def answers8 : List (List Nat) := []

def query9 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 1738398295207706843) (.split 2 (.leaf 6200) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 6210041673678847) (.split 8 (.leaf 0) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 17221193229018333183) (.split 15 (.leaf 144115188042334976) (.leaf 18446744073709551552))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 562949968625664)) (.split 25 (.leaf 549755813888) (.leaf 1125968626319488))))))
    [hitSet33, hitSet107, hitSet26, hitSet108, hitSet109, hitSet110, hitSet111, hitSet53, hitSet112, hitSet113, hitSet114, hitSet115, hitSet116]

def answers9 : List (List Nat) := []

def query10 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 18446742974197923840) (.leaf 18446744073709551615))) (.split 6 (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 7 (.leaf 18446744073709551615) (.leaf 1)))) (.split 12 (.split 10 (.split 9 (.leaf 18437661557908301824) (.leaf 4503633987420255)) (.split 11 (.leaf 18446744073707589632) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 4398046511104) (.leaf 12288)))) (.split 28 (.split 26 (.split 25 (.leaf 1048576) (.leaf 18446744073709518848)) (.split 27 (.leaf 16688616184802738175) (.leaf 18446744073709526219))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 16285860712935325695) (.leaf 1125899906843136)) (.split 57 (.leaf 9728) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 316659348799488) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 4198400) (.leaf 0)) (.split 65 (.leaf 0) (.split 66 (.leaf 9241386435364257792) (.leaf 0))))))))
    [hitSet117, hitSet49, hitSet118, hitSet26, hitSet119, hitSet120, hitSet121, hitSet122, hitSet123, hitSet41, hitSet31, hitSet124, hitSet125, hitSet126, hitSet127, hitSet128]

def answers10 : List (List Nat) := [[8, 8, 1, 3], [4, 4, 5, 7]]

def query11 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 8388096))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 70368752566271))) (.split 11 (.split 10 (.leaf 19419851395170560) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18302635482703462399) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 563916346229791) (.split 21 (.leaf 668503073882112) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 9007199269945344)) (.split 25 (.leaf 35184372088832) (.leaf 4406636445696))))))
    [hitSet23, hitSet7, hitSet129, hitSet130, hitSet48, hitSet21, hitSet26, hitSet131, hitSet28, hitSet132, hitSet53, hitSet31, hitSet133]

def answers11 : List (List Nat) := []

def query12 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 16782335) (.leaf 9225323665632001536))) (.split 4 (.leaf 18410715276690587649) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446741874686302439)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 4398061715456)) (.split 25 (.leaf 0) (.leaf 10995116277760))))))
    [hitSet134, hitSet58, hitSet34, hitSet26, hitSet135, hitSet136, hitSet137, hitSet138, hitSet139, hitSet53, hitSet31, hitSet140, hitSet67]

def answers12 : List (List Nat) := [[8, 8, 1]]

def query13 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 70433151901695) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 176160767))) (.split 11 (.split 10 (.leaf 18446741874688393216) (.leaf 70564446207)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 36028797034168320)) (.split 25 (.leaf 140737488355328) (.leaf 18691714449408))))))
    [hitSet69, hitSet49, hitSet26, hitSet141, hitSet142, hitSet52, hitSet143, hitSet144, hitSet145, hitSet53, hitSet31, hitSet146, hitSet67]

def answers13 : List (List Nat) := []

def query14 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 16717361962828170239) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 67137535) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 1057747778106556415)) (.split 12 (.leaf 18446741874686296070) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 554076995679) (.split 21 (.leaf 70368758857728) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 17592201248768)) (.split 25 (.leaf 0) (.leaf 35734127902720))))))
    [hitSet147, hitSet78, hitSet59, hitSet26, hitSet148, hitSet61, hitSet149, hitSet150, hitSet53, hitSet31, hitSet151, hitSet152, hitSet76]

def answers14 : List (List Nat) := []

def query15 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 67553994410557439) (.leaf 18446741874686296065)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 351843729276927))) (.split 11 (.split 10 (.leaf 18446742151711687936) (.leaf 18446744073709551615)) (.split 12 (.leaf 17292523519) (.leaf 18446744073709518848))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 828954903647) (.split 21 (.leaf 668503084367872) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 144115188091060224)) (.split 25 (.leaf 562949953421312) (.leaf 70643689193472))))))
    [hitSet89, hitSet70, hitSet26, hitSet153, hitSet154, hitSet73, hitSet155, hitSet156, hitSet53, hitSet31, hitSet157, hitSet158, hitSet87]

def answers15 : List (List Nat) := []

def query16 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 83891199) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 68836917247)))) (.split 9 (.split 7 (.leaf 18446744073709551488) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 17130531898238435327) (.leaf 18302628885633696128))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 563916347278943) (.split 21 (.leaf 2920302898053120) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 70368759382016)) (.split 25 (.leaf 0) (.leaf 140874927308800))))))
    [hitSet159, hitSet20, hitSet79, hitSet26, hitSet160, hitSet81, hitSet161, hitSet162, hitSet163, hitSet53, hitSet31, hitSet164, hitSet97]

def answers16 : List (List Nat) := [[4, 4, 5]]

def query17 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 1080863910568919039)))) (.split 9 (.split 7 (.leaf 18446744065119617028) (.split 8 (.leaf 18446744073709551615) (.leaf 549931974655))) (.split 11 (.split 10 (.leaf 18446741874696781824) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 281946852163583))))) (.split 19 (.split 16 (.split 14 (.leaf 18446743523953737728) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 15204352)) (.split 25 (.leaf 2251799813685249) (.leaf 281543964622848))))))
    [hitSet33, hitSet90, hitSet26, hitSet165, hitSet166, hitSet93, hitSet167, hitSet168, hitSet53, hitSet31, hitSet169, hitSet170, hitSet116]

def answers17 : List (List Nat) := []

def query18 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709550811) (.split 2 (.leaf 16717362512583984127) (.leaf 18446744073709551170))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18410715277771669503) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 16140901064495857663))))) (.split 19 (.split 16 (.split 14 (.leaf 1611591415) (.split 15 (.leaf 18446744073675997184) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 281474991915008)) (.split 25 (.leaf 0) (.leaf 562984313159680))))))
    [hitSet171, hitSet117, hitSet98, hitSet26, hitSet172, hitSet100, hitSet173, hitSet174, hitSet53, hitSet112, hitSet175, hitSet176, hitSet116]

def answers18 : List (List Nat) := []

def query19 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 0) (.leaf 67174420))) (.split 6 (.split 5 (.leaf 268435456) (.leaf 18446744073709551600)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 65535)) (.split 11 (.leaf 18427533406538563584) (.leaf 70643631265791))) (.split 14 (.split 13 (.leaf 18446744073709031680) (.leaf 18446744073709551615)) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 18446742974197923840) (.leaf 18446744073709551615)))) (.split 28 (.split 26 (.split 25 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 27 (.leaf 18446744073709551615) (.leaf 4170333254945210367))) (.split 30 (.split 29 (.leaf 18446744073202986911) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 17438993340954574847) (.leaf 4222124650662400)) (.split 57 (.leaf 42496) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 334251534843904) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 2) (.leaf 2251799813685248)) (.split 65 (.leaf 0) (.split 66 (.leaf 9007199254741120) (.leaf 1))))))))
    [hitSet177, hitSet59, hitSet178, hitSet26, hitSet179, hitSet180, hitSet181, hitSet182, hitSet41, hitSet31, hitSet183, hitSet184, hitSet185, hitSet186, hitSet187, hitSet188]

def answers19 : List (List Nat) := []

def query20 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 2251802674203195) (.split 2 (.leaf 18446744073709550592) (.leaf 8388607))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 104143542359687168) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18374741455253012479) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 2199038459904)) (.split 25 (.leaf 0) (.leaf 5497558138880))))))
    [hitSet8, hitSet189, hitSet69, hitSet21, hitSet26, hitSet190, hitSet191, hitSet192, hitSet193, hitSet53, hitSet31, hitSet194, hitSet67]

def answers20 : List (List Nat) := []

def query21 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 9331720107249892864))) (.split 4 (.leaf 18410715276690587649) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 4611686018516517215) (.leaf 18446744073701164368))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446741874686315271)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 18014398524686336)) (.split 25 (.leaf 70368744177664) (.leaf 9345857224704))))))
    [hitSet78, hitSet34, hitSet26, hitSet195, hitSet196, hitSet197, hitSet139, hitSet53, hitSet31, hitSet198, hitSet199, hitSet200, hitSet67]

def answers21 : List (List Nat) := []

def query22 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 10952843646264672827) (.split 2 (.leaf 18446744073709550654) (.leaf 18446744073709551615))) (.split 4 (.leaf 73671288283135) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 678739050495)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 554083811455) (.split 21 (.leaf 70368759906304) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 8796108226560)) (.split 25 (.leaf 0) (.leaf 17867063951360))))))
    [hitSet47, hitSet89, hitSet49, hitSet26, hitSet52, hitSet201, hitSet202, hitSet53, hitSet31, hitSet203, hitSet204, hitSet205, hitSet206]

def answers22 : List (List Nat) := []

def query23 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18158513697557839871) (.split 5 (.leaf 101453759) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 3026419648062029855) (.leaf 18446744073702203392))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 6985047837679550463)) (.split 12 (.leaf 18446741874686296099) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 828961719423) (.split 21 (.leaf 668503085416448) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 72057594053132288)) (.split 25 (.leaf 288230376151711744) (.leaf 35321844596736))))))
    [hitSet20, hitSet59, hitSet26, hitSet61, hitSet62, hitSet207, hitSet53, hitSet31, hitSet208, hitSet209, hitSet210, hitSet211, hitSet212]

def answers23 : List (List Nat) := []

def query24 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 2251802640648763) (.split 2 (.leaf 18446744073709550592) (.leaf 18446744073709551615))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 1733885856537640959) (.leaf 18446741874686296065)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 299585433599) (.leaf 18446744073709518848))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 35184387293184)) (.split 25 (.leaf 0) (.leaf 70437463654400))))))
    [hitSet68, hitSet33, hitSet70, hitSet26, hitSet73, hitSet213, hitSet214, hitSet53, hitSet31, hitSet215, hitSet216, hitSet217, hitSet116]

def answers24 : List (List Nat) := []

def query25 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 104706605055)))) (.split 9 (.split 7 (.leaf 18446744073709551488) (.split 8 (.leaf 4611686018515468639) (.leaf 18446744073701164352))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 12 (.leaf 844389745759879167) (.leaf 18302628885633700012))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 288230376166916096)) (.split 25 (.leaf 1125899906842624) (.leaf 140771982311424))))))
    [hitSet117, hitSet79, hitSet26, hitSet81, hitSet82, hitSet218, hitSet53, hitSet31, hitSet219, hitSet220, hitSet221, hitSet222, hitSet116]

def answers25 : List (List Nat) := []

def query26 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 1729471334531989723) (.split 2 (.leaf 2251799813687354) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 13907115649320091647)))) (.split 9 (.split 7 (.leaf 18446744065119617028) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 18446744073709551615) (.leaf 9350305903804415))))) (.split 19 (.split 16 (.split 14 (.leaf 18446743523953737728) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 140737503559680)) (.split 25 (.leaf 137438953472) (.leaf 281492156579872))))))
    [hitSet177, hitSet90, hitSet26, hitSet93, hitSet223, hitSet224, hitSet225, hitSet53, hitSet112, hitSet226, hitSet227, hitSet228, hitSet116]

def answers26 : List (List Nat) := []

def query27 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 18446742974197923840) (.leaf 18446744073709551615))) (.split 6 (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 1048575))) (.split 14 (.split 13 (.leaf 18428428409012486144) (.leaf 2305847407394442251)) (.split 15 (.leaf 18446744073709551586) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 9223372036854775808) (.leaf 68719486976)))) (.split 28 (.split 26 (.split 25 (.leaf 2305843009214742528) (.leaf 18446744073709518848)) (.split 27 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 2147483647) (.leaf 18415111604810522112)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 18015454101847932927) (.leaf 4222124650670592)) (.split 57 (.leaf 173568) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 334251534843904) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 1064960) (.leaf 0)) (.split 65 (.leaf 0) (.split 66 (.leaf 4503599627370496) (.leaf 2))))))))
    [hitSet48, hitSet70, hitSet229, hitSet26, hitSet230, hitSet231, hitSet232, hitSet233, hitSet41, hitSet31, hitSet234, hitSet235, hitSet236, hitSet237, hitSet238, hitSet239]

def answers27 : List (List Nat) := [[4, 4, 3, 7]]

def query28 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 8388096))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 274953404415))) (.split 11 (.split 10 (.leaf 19701049347538944) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18302635482703462399) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035680032671) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 9007199269945344)) (.split 25 (.leaf 35184372088832) (.leaf 4672924418048))))))
    [hitSet23, hitSet7, hitSet129, hitSet130, hitSet89, hitSet21, hitSet26, hitSet131, hitSet28, hitSet240, hitSet53, hitSet31, hitSet67]

def answers28 : List (List Nat) := []

def query29 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 16717362177576535039) (.leaf 9225304969572253184))) (.split 4 (.leaf 18410715276690587651) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446741874686302447)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 554083811455) (.split 21 (.leaf 70368759906304) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 4398061715456)) (.split 25 (.leaf 0) (.leaf 8933531975680))))))
    [hitSet134, hitSet20, hitSet34, hitSet26, hitSet136, hitSet137, hitSet139, hitSet53, hitSet241, hitSet31, hitSet242, hitSet243, hitSet206]

def answers29 : List (List Nat) := []

def query30 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 211170354511871) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 703687450165247))) (.split 11 (.split 10 (.leaf 18446742151711949312) (.leaf 349637181439)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 36028797034168320)) (.split 25 (.leaf 140737488355328) (.leaf 17660922298368))))))
    [hitSet33, hitSet49, hitSet26, hitSet141, hitSet52, hitSet144, hitSet53, hitSet31, hitSet244, hitSet245, hitSet246, hitSet247, hitSet116]

def answers30 : List (List Nat) := []

def query31 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 167775231) (.leaf 18446744073709551104))) (.split 4 (.leaf 8935141660703064063) (.split 5 (.leaf 67136959) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 2197756618156802047)) (.split 12 (.leaf 18446741874686296078) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 17592201248768)) (.split 25 (.leaf 0) (.leaf 35218731827200))))))
    [hitSet147, hitSet117, hitSet59, hitSet26, hitSet148, hitSet61, hitSet248, hitSet53, hitSet31, hitSet249, hitSet250, hitSet251, hitSet116]

def answers31 : List (List Nat) := [[4, 4, 3]]

def query32 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 67483488227426303) (.leaf 18446741874686296065)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 1374465032191))) (.split 11 (.split 10 (.leaf 18446741874691538944) (.leaf 18446744073709551615)) (.split 12 (.leaf 86284169215) (.leaf 18446744073709518848))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 144115188091060224)) (.split 25 (.leaf 562949953421312) (.leaf 70385991155712))))))
    [hitSet177, hitSet70, hitSet26, hitSet153, hitSet73, hitSet155, hitSet252, hitSet53, hitSet31, hitSet253, hitSet254, hitSet255, hitSet116]

def answers32 : List (List Nat) := []

def query33 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709550811) (.split 2 (.leaf 16717363277088162815) (.leaf 18446744073709551170))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 18446744073709551615) (.leaf 68836917247)))) (.split 9 (.split 7 (.leaf 18446744073709551488) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 16967241227374166015) (.leaf 18302628885633696641))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 70368759382016)) (.split 25 (.leaf 0) (.leaf 140746078289920))))))
    [hitSet159, hitSet48, hitSet79, hitSet26, hitSet160, hitSet81, hitSet53, hitSet112, hitSet256, hitSet257, hitSet258, hitSet259, hitSet116]

def answers33 : List (List Nat) := []

def query34 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 144119586122366976) (.leaf 68786913280))) (.split 6 (.split 5 (.leaf 8192) (.leaf 18446744073709551600)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 4095)) (.split 15 (.leaf 631348368181821280) (.leaf 18446735423645421632))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 18446742974197923840) (.leaf 18446744073709551615)))) (.split 28 (.split 26 (.split 25 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 27 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 144115188075855871)) (.split 31 (.leaf 11515596495046836224) (.split 32 (.leaf 18446744073189061567) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 9368366837454077951) (.leaf 3940649673949184)) (.split 57 (.leaf 1024) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 316659348799488) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 8) (.leaf 562949953421312)) (.split 65 (.leaf 0) (.split 66 (.leaf 1152921504606847488) (.leaf 4))))))))
    [hitSet58, hitSet79, hitSet260, hitSet26, hitSet261, hitSet262, hitSet263, hitSet264, hitSet41, hitSet31, hitSet265, hitSet266, hitSet267, hitSet268, hitSet269, hitSet270]

def answers34 : List (List Nat) := []

def query35 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 15573458686952079931) (.split 2 (.leaf 18446744073709550654) (.leaf 8388607))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 104143542359687168) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18374811823997190143) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 554076995679) (.split 21 (.leaf 70368758857728) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 2199038459904)) (.split 25 (.leaf 0) (.leaf 4466765987840))))))
    [hitSet8, hitSet189, hitSet33, hitSet21, hitSet26, hitSet190, hitSet191, hitSet192, hitSet53, hitSet31, hitSet271, hitSet76, hitSet272]

def answers35 : List (List Nat) := []

def query36 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 9475815499687263744))) (.split 4 (.leaf 18410715276690587681) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 10736581598892785695) (.leaf 18446744073702203392))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446741874686315279)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 828954903647) (.split 21 (.leaf 668503084367872) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 18014398524686336)) (.split 25 (.leaf 70368744177664) (.leaf 8830461149184))))))
    [hitSet117, hitSet34, hitSet26, hitSet196, hitSet273, hitSet139, hitSet53, hitSet274, hitSet31, hitSet275, hitSet276, hitSet87, hitSet277]

def answers36 : List (List Nat) := []

def query37 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 5435822651) (.split 2 (.leaf 18446744073709550592) (.leaf 18446744073709551615))) (.split 4 (.leaf 2329868862734335) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 1778384895999)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 563916353570399) (.split 21 (.leaf 2920302898053120) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 8796108226560)) (.split 25 (.leaf 0) (.leaf 17609365913600))))))
    [hitSet47, hitSet177, hitSet49, hitSet26, hitSet52, hitSet53, hitSet31, hitSet278, hitSet279, hitSet280, hitSet281, hitSet282, hitSet283]

def answers37 : List (List Nat) := []

def query38 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 8646911284551352319) (.split 5 (.leaf 101453183) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 169869855) (.leaf 18446744073701163680))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 6953557824660045823)) (.split 12 (.leaf 18446741874686296163) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 2815784887256959) (.split 21 (.leaf 11927502153842688) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 72057594053132288)) (.split 25 (.leaf 288230376151711744) (.leaf 35192995577856))))))
    [hitSet48, hitSet59, hitSet26, hitSet61, hitSet62, hitSet207, hitSet53, hitSet31, hitSet284, hitSet285, hitSet286, hitSet287, hitSet106]

def answers38 : List (List Nat) := []

def query39 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 1738398844963520731) (.split 2 (.leaf 2251804108658810) (.leaf 18446744073709551104))) (.split 4 (.leaf 18446744073709551615) (.split 5 (.leaf 1733248002354577407) (.leaf 18446741874686296065)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446744073709551615)) (.split 12 (.leaf 857928105983) (.leaf 18446744073709518848))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 35184387293184)) (.split 25 (.leaf 34359738368) (.leaf 72567767433224))))))
    [hitSet58, hitSet70, hitSet26, hitSet73, hitSet288, hitSet53, hitSet112, hitSet289, hitSet290, hitSet291, hitSet292, hitSet293, hitSet116]

def answers39 : List (List Nat) := []

def query40 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 18446742974197923840) (.leaf 18446744073709551615))) (.split 6 (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 15 (.leaf 72057594037927935) (.leaf 13258570914699673600))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 4611967527843626875) (.leaf 18446744073709551586)) (.split 19 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 18018796555993088) (.leaf 274877921280)))) (.split 28 (.split 26 (.split 25 (.leaf 2305843009215266816) (.leaf 18446744073709518848)) (.split 27 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 2147483647) (.leaf 17564012132593303552))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709520883) (.leaf 18446744073709551615)) (.split 36 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 13980052890241204223) (.leaf 3940649673949184)) (.split 57 (.leaf 9728) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 316659348799488) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 2162688) (.leaf 0)) (.split 65 (.leaf 0) (.split 66 (.leaf 576460752303423488) (.leaf 8))))))))
    [hitSet69, hitSet90, hitSet294, hitSet26, hitSet295, hitSet296, hitSet297, hitSet298, hitSet41, hitSet31, hitSet299, hitSet300, hitSet301, hitSet302, hitSet303, hitSet304]

def answers40 : List (List Nat) := [[4, 4, 1, 7]]

def query41 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 8388096))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 351843729276927))) (.split 11 (.split 10 (.leaf 19701326371882240) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18302635482703462399) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 828954903647) (.split 21 (.leaf 668503084367872) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 9007199269945344)) (.split 25 (.leaf 35184372088832) (.leaf 4415226380288))))))
    [hitSet23, hitSet7, hitSet129, hitSet130, hitSet177, hitSet21, hitSet26, hitSet131, hitSet28, hitSet53, hitSet31, hitSet157, hitSet87]

def answers41 : List (List Nat) := []

def query42 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709551163) (.split 2 (.leaf 83891199) (.leaf 9229771159900257792))) (.split 4 (.leaf 18410715276690587655) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446741874686302447)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 563916353570399) (.split 21 (.leaf 2920302898053120) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 4398061715456)) (.split 25 (.leaf 0) (.leaf 8804682956800))))))
    [hitSet134, hitSet48, hitSet34, hitSet26, hitSet161, hitSet136, hitSet139, hitSet53, hitSet305, hitSet31, hitSet306, hitSet307, hitSet283]

def answers42 : List (List Nat) := [[4, 4, 1]]

def query43 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 18446744073709551104))) (.split 4 (.leaf 492782467645439) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 549931974655))) (.split 11 (.split 10 (.leaf 18446741874696781824) (.leaf 349771399167)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 36028797034168320)) (.split 25 (.leaf 140737488355328) (.leaf 19791226077184))))))
    [hitSet58, hitSet49, hitSet26, hitSet141, hitSet52, hitSet144, hitSet53, hitSet31, hitSet169, hitSet308, hitSet309, hitSet310, hitSet116]

def answers43 : List (List Nat) := []

def query44 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709550811) (.split 2 (.leaf 16717362512583984127) (.leaf 18446744073709551170))) (.split 4 (.leaf 17870283321406128127) (.split 5 (.leaf 201354109) (.leaf 18446744073709551488)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 2233785415175766015)) (.split 12 (.leaf 18446741874686296078) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 17592201248768)) (.split 25 (.leaf 0) (.leaf 36283883716608))))))
    [hitSet147, hitSet69, hitSet59, hitSet26, hitSet148, hitSet61, hitSet53, hitSet112, hitSet249, hitSet311, hitSet175, hitSet312, hitSet116]

def answers44 : List (List Nat) := []

def query45 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 0) (.leaf 67207252))) (.split 6 (.split 5 (.leaf 576460753645608962) (.leaf 18446744073709551600)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 16777215) (.leaf 306399118534377312)) (.split 19 (.leaf 18446744073709044736) (.leaf 18446744073709551615))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 18446742974197923840) (.leaf 18446744073709551615)))) (.split 28 (.split 26 (.split 25 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 27 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 131071) (.leaf 4584382533167865856)) (.split 36 (.leaf 18446744073709543551) (.leaf 18446744073709551615))) (.split 39 (.split 38 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 16285895916634767359) (.leaf 3940649673949696)) (.split 57 (.leaf 42496) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 316659348799488) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 32) (.leaf 70368744177664)) (.split 65 (.leaf 0) (.split 66 (.leaf 288230376151713792) (.leaf 16))))))))
    [hitSet78, hitSet98, hitSet313, hitSet26, hitSet314, hitSet315, hitSet316, hitSet317, hitSet41, hitSet31, hitSet318, hitSet319, hitSet320, hitSet321, hitSet322, hitSet323]

def answers45 : List (List Nat) := []

def query46 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 2251802674203195) (.split 2 (.leaf 18446744073709550592) (.leaf 8388607))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 104143542359687168) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18374952561485545471) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681081311) (.split 21 (.leaf 47956299171758080) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 2199038459904)) (.split 25 (.leaf 0) (.leaf 6597069766656))))))
    [hitSet8, hitSet189, hitSet58, hitSet21, hitSet26, hitSet190, hitSet191, hitSet192, hitSet53, hitSet31, hitSet324, hitSet194, hitSet325]

def answers46 : List (List Nat) := []

def query47 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 9764006267382136320))) (.split 4 (.leaf 18410715276690587745) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 4611686018516517215) (.leaf 18446744073701164368))) (.split 11 (.split 10 (.leaf 18446744073709551615) (.leaf 18446741874686315279)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 18014398524686336)) (.split 25 (.leaf 70368744177664) (.leaf 9895613038592))))))
    [hitSet69, hitSet34, hitSet26, hitSet196, hitSet139, hitSet53, hitSet326, hitSet31, hitSet327, hitSet328, hitSet329, hitSet200, hitSet116]

def answers47 : List (List Nat) := []

def query48 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 10952843646264672475) (.split 2 (.leaf 2251801961171066) (.leaf 18446744073709551104))) (.split 4 (.leaf 6842262937894911) (.split 5 (.leaf 18446744065119617024) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 1778384895999)) (.split 12 (.leaf 18446744073709551488) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 8796108226560)) (.split 25 (.leaf 8589934592) (.leaf 18141941858306))))))
    [hitSet78, hitSet49, hitSet26, hitSet52, hitSet330, hitSet53, hitSet112, hitSet331, hitSet332, hitSet333, hitSet334, hitSet335, hitSet116]

def answers48 : List (List Nat) := []

def query49 : Query CompactNode :=
  makeQuery reach4 (.split 33 (.split 16 (.split 8 (.split 4 (.split 2 (.split 1 (.leaf 571) (.leaf 0)) (.split 3 (.leaf 18446742974197923840) (.leaf 18446744073709551615))) (.split 6 (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 7 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 12 (.split 10 (.split 9 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 11 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 14 (.split 13 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 24 (.split 20 (.split 18 (.split 17 (.leaf 18446744073709551615) (.leaf 17592186044415)) (.split 19 (.leaf 597904454027051008) (.leaf 18446744073707618368))) (.split 22 (.split 21 (.leaf 1) (.leaf 0)) (.split 23 (.leaf 9223372036854775808) (.leaf 68786596866)))) (.split 28 (.split 26 (.split 25 (.leaf 11529215046070042624) (.leaf 18446744073709518848)) (.split 27 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 30 (.split 29 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 31 (.leaf 18446744073709551615) (.split 32 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 50 (.split 41 (.split 37 (.split 35 (.split 34 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 36 (.leaf 32767) (.leaf 14951924368142106624))) (.split 39 (.split 38 (.leaf 18446744073705488191) (.leaf 18446744073709551615)) (.split 40 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 45 (.split 43 (.split 42 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 44 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 47 (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 48 (.leaf 18446744073709551615) (.split 49 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 58 (.split 54 (.split 52 (.split 51 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 53 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 56 (.split 55 (.leaf 17439046129323868159) (.leaf 4222124650662400)) (.split 57 (.leaf 173568) (.leaf 0)))) (.split 62 (.split 60 (.split 59 (.leaf 334251534843904) (.leaf 0)) (.split 61 (.leaf 0) (.leaf 15942918602752))) (.split 64 (.split 63 (.leaf 72057594038190080) (.leaf 0)) (.split 65 (.leaf 0) (.split 66 (.leaf 144115188075855872) (.leaf 32))))))))
    [hitSet89, hitSet107, hitSet336, hitSet26, hitSet337, hitSet338, hitSet339, hitSet340, hitSet41, hitSet31, hitSet341, hitSet342, hitSet343, hitSet344, hitSet345, hitSet346]

def answers49 : List (List Nat) := []

def query50 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 8388096))) (.split 4 (.leaf 18446744073709551104) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 18446744073709551615) (.leaf 1374465032191))) (.split 11 (.split 10 (.leaf 19701049351733248) (.leaf 18446744073709518848)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18302635482703462399) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 9007199269945344)) (.split 25 (.leaf 35184372088832) (.leaf 4947802324992))))))
    [hitSet23, hitSet7, hitSet129, hitSet130, hitSet78, hitSet21, hitSet26, hitSet131, hitSet28, hitSet53, hitSet31, hitSet254, hitSet116]

def answers50 : List (List Nat) := []

def query51 : Query CompactNode :=
  makeQuery reach3 (.split 13 (.split 6 (.split 3 (.split 1 (.leaf 18446744073709550811) (.split 2 (.leaf 16717363277088162815) (.leaf 9238703609275743810))) (.split 4 (.leaf 18410715276690587663) (.split 5 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 9 (.split 7 (.leaf 18446744073709551615) (.split 8 (.leaf 31) (.leaf 0))) (.split 11 (.split 10 (.leaf 18446741874686296064) (.leaf 18446741874686302447)) (.split 12 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 19 (.split 16 (.split 14 (.leaf 18446744073709551615) (.split 15 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 17 (.leaf 18446744073709551615) (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 22 (.split 20 (.leaf 11823035681605631) (.split 21 (.leaf 47956299172806656) (.leaf 0))) (.split 24 (.split 23 (.leaf 0) (.leaf 4398061715456)) (.split 25 (.leaf 0) (.leaf 9070970929152))))))
    [hitSet134, hitSet89, hitSet34, hitSet26, hitSet136, hitSet139, hitSet53, hitSet112, hitSet347, hitSet348, hitSet349, hitSet259, hitSet116]

def answers51 : List (List Nat) := []

def query52 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 2097152)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 412318040064))) (.split 12 (.split 11 (.leaf 4) (.leaf 72059793061183488)) (.split 13 (.leaf 18031990695526464) (.leaf 655360))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 18446744073708503040) (.leaf 18446744073709551615))) (.split 19 (.split 18 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 20 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 25 (.split 23 (.split 22 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 24 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 27 (.split 26 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 28 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 0))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 144141653664333824) (.leaf 18446744073575333888))))) (.split 51 (.split 47 (.split 45 (.leaf 18446744073709551615) (.split 46 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 49 (.split 48 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 50 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 55 (.split 53 (.split 52 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 54 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 288230376151711743) (.split 106 (.leaf 807415808) (.leaf 1688849927372800))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 8192) (.leaf 0))) (.split 117 (.split 116 (.leaf 0) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 17729624997888))))))))
    [hitSet350, hitSet134, hitSet33, hitSet34, hitSet26, hitSet351, hitSet352, hitSet353, hitSet354, hitSet355, hitSet356, hitSet357, hitSet358, hitSet30, hitSet31, hitSet42]

def answers52 : List (List Nat) := []

def query53 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 0)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 26388581056512))))) (.split 21 (.split 17 (.split 15 (.leaf 128) (.split 16 (.leaf 4503874505277440) (.leaf 2199023255556))) (.split 19 (.split 18 (.leaf 12) (.leaf 9223372036854775808)) (.split 20 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 25 (.split 23 (.split 22 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 24 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 27 (.split 26 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 28 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 288230376151711744))) (.split 42 (.split 41 (.leaf 32768) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 562975742099456) (.split 46 (.leaf 18446744073642442752) (.leaf 18446744073709551615))) (.split 49 (.split 48 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 50 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 55 (.split 53 (.split 52 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 54 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 9511602413006487551) (.split 106 (.leaf 550697447424) (.leaf 10696049182113792))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 67108864) (.leaf 0))) (.split 117 (.split 116 (.leaf 16) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 35253091565568))))))))
    [hitSet117, hitSet49, hitSet26, hitSet359, hitSet360, hitSet361, hitSet362, hitSet363, hitSet364, hitSet141, hitSet365, hitSet366, hitSet367, hitSet30, hitSet31, hitSet125]

def answers53 : List (List Nat) := []

def query54 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 20480) (.leaf 128)))) (.split 10 (.split 8 (.leaf 2) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 144115194518601728) (.leaf 0)) (.split 20 (.leaf 2199157506048) (.leaf 3298534948928)))) (.split 25 (.split 23 (.split 22 (.leaf 0) (.leaf 18446744073708503040)) (.split 24 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 27 (.split 26 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 28 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 0))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 4611791590871007232))) (.split 49 (.split 48 (.leaf 18446603336221196288) (.leaf 18446744073709551615)) (.split 50 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 55 (.split 53 (.split 52 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 54 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 14123288431433875455) (.split 106 (.leaf 2749787814912) (.leaf 46724846385627136))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 159383552) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 20055092090634240)) (.split 114 (.leaf 32768) (.leaf 0))) (.split 117 (.split 116 (.leaf 0) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 70403103916032))))))))
    [hitSet177, hitSet59, hitSet26, hitSet368, hitSet369, hitSet370, hitSet371, hitSet372, hitSet148, hitSet373, hitSet374, hitSet375, hitSet376, hitSet30, hitSet31, hitSet187]

def answers54 : List (List Nat) := []

def query55 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 0)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 0) (.leaf 0)) (.split 20 (.leaf 0) (.leaf 6918795665036279808)))) (.split 25 (.split 23 (.split 22 (.leaf 4194304) (.leaf 576495953855381504)) (.split 24 (.leaf 211106266087424) (.leaf 0))) (.split 27 (.split 26 (.leaf 18446744073709027328) (.leaf 18446744073709551615)) (.split 28 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 9223372036854775808) (.leaf 2199023256064))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 0))) (.split 49 (.split 48 (.leaf 0) (.leaf 9223372036854775808)) (.split 50 (.leaf 34359836676) (.leaf 18446744073642442752)))) (.split 55 (.split 53 (.split 52 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 54 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 288230376151711743) (.split 106 (.leaf 11545914388480) (.leaf 562950054084608))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 268435456) (.leaf 0))) (.split 117 (.split 116 (.leaf 64) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 140754668224512))))))))
    [hitSet48, hitSet70, hitSet26, hitSet377, hitSet378, hitSet379, hitSet380, hitSet381, hitSet153, hitSet382, hitSet383, hitSet384, hitSet385, hitSet30, hitSet31, hitSet386]

def answers55 : List (List Nat) := []

def query56 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 68872568832)))) (.split 10 (.split 8 (.leaf 34359738368) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 0) (.leaf 0)) (.split 20 (.leaf 0) (.leaf 0)))) (.split 25 (.split 23 (.split 22 (.leaf 0) (.leaf 0)) (.split 24 (.leaf 1297036692682702848) (.leaf 134217824))) (.split 27 (.split 26 (.leaf 9008300913852416) (.leaf 1649267966976)) (.split 28 (.leaf 17293822569102704640) (.leaf 18446744073709551615)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 18446744073709551615) (.split 31 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 0))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 0))) (.split 49 (.split 48 (.leaf 0) (.leaf 0)) (.split 50 (.leaf 0) (.leaf 0)))) (.split 55 (.split 53 (.split 52 (.leaf 81064793292668928) (.leaf 268435840)) (.split 54 (.leaf 18446744073575333888) (.leaf 18446744073709551615))) (.split 57 (.split 56 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 864691128455135231) (.split 106 (.leaf 538980864) (.leaf 1125900141723648))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 74098287619080192)) (.split 114 (.leaf 131072) (.leaf 0))) (.split 117 (.split 116 (.leaf 0) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 285873023221760))))))))
    [hitSet58, hitSet79, hitSet26, hitSet387, hitSet388, hitSet389, hitSet390, hitSet391, hitSet160, hitSet392, hitSet393, hitSet394, hitSet30, hitSet31, hitSet395, hitSet266]

def answers56 : List (List Nat) := []

def query57 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 0)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 0) (.leaf 0)) (.split 20 (.leaf 0) (.leaf 0)))) (.split 25 (.split 23 (.split 22 (.leaf 0) (.leaf 0)) (.split 24 (.leaf 0) (.leaf 0))) (.split 27 (.split 26 (.leaf 0) (.leaf 108403050405691392)) (.split 28 (.leaf 4096) (.leaf 562950087655488)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 12) (.split 31 (.leaf 18446744073709518848) (.leaf 18446744073709551615))) (.split 34 (.split 33 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 3746994889972252672))) (.split 42 (.split 41 (.leaf 98304) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 0))) (.split 49 (.split 48 (.leaf 0) (.leaf 0)) (.split 50 (.leaf 0) (.leaf 0)))) (.split 55 (.split 53 (.split 52 (.leaf 0) (.leaf 0)) (.split 54 (.leaf 0) (.leaf 0))) (.split 57 (.split 56 (.leaf 35184378380306) (.leaf 18445618173802708992)) (.split 58 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 18446744073709551615) (.split 61 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 10088063165309911039) (.split 106 (.leaf 807416320) (.leaf 10696049349885952))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 34359738368) (.leaf 0))) (.split 117 (.split 116 (.leaf 256) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 565148976676864))))))))
    [hitSet69, hitSet90, hitSet26, hitSet396, hitSet397, hitSet398, hitSet399, hitSet400, hitSet165, hitSet401, hitSet402, hitSet403, hitSet30, hitSet31, hitSet404, hitSet302]

def answers57 : List (List Nat) := []

def query58 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 118784) (.leaf 128)))) (.split 10 (.split 8 (.leaf 14) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 0) (.leaf 0)) (.split 20 (.leaf 0) (.leaf 0)))) (.split 25 (.split 23 (.split 22 (.leaf 0) (.leaf 0)) (.split 24 (.leaf 0) (.leaf 0))) (.split 27 (.split 26 (.leaf 0) (.leaf 0)) (.split 28 (.leaf 0) (.leaf 0)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 137440544768) (.split 31 (.leaf 4629702616505384960) (.leaf 49152))) (.split 34 (.split 33 (.leaf 18446744073709547520) (.leaf 18446744073709551615)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 0) (.leaf 0))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 0))) (.split 49 (.split 48 (.leaf 0) (.leaf 0)) (.split 50 (.leaf 0) (.leaf 0)))) (.split 55 (.split 53 (.split 52 (.leaf 0) (.leaf 0)) (.split 54 (.leaf 0) (.leaf 0))) (.split 57 (.split 56 (.leaf 0) (.leaf 0)) (.split 58 (.leaf 0) (.leaf 432345873465212928))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 262144) (.split 61 (.leaf 18446744071562067968) (.leaf 18446744073709551615))) (.split 64 (.split 63 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 65 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 14699749183737298943) (.split 106 (.leaf 550697447936) (.leaf 46724846368849920))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 150994944) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 290271069732864000)) (.split 114 (.leaf 524288) (.leaf 0))) (.split 117 (.split 116 (.leaf 0) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 1126999418470400))))))))
    [hitSet78, hitSet98, hitSet26, hitSet405, hitSet406, hitSet407, hitSet408, hitSet409, hitSet172, hitSet410, hitSet411, hitSet412, hitSet30, hitSet31, hitSet413, hitSet321]

def answers58 : List (List Nat) := []

def query59 : Query CompactNode :=
  makeQuery reach5 (.split 59 (.split 29 (.split 14 (.split 7 (.split 3 (.split 1 (.leaf 571) (.split 2 (.leaf 0) (.leaf 0))) (.split 5 (.split 4 (.leaf 0) (.leaf 0)) (.split 6 (.leaf 0) (.leaf 0)))) (.split 10 (.split 8 (.leaf 0) (.split 9 (.leaf 0) (.leaf 0))) (.split 12 (.split 11 (.leaf 0) (.leaf 0)) (.split 13 (.leaf 0) (.leaf 0))))) (.split 21 (.split 17 (.split 15 (.leaf 0) (.split 16 (.leaf 0) (.leaf 0))) (.split 19 (.split 18 (.leaf 0) (.leaf 0)) (.split 20 (.leaf 0) (.leaf 0)))) (.split 25 (.split 23 (.split 22 (.leaf 0) (.leaf 0)) (.split 24 (.leaf 0) (.leaf 0))) (.split 27 (.split 26 (.leaf 0) (.leaf 0)) (.split 28 (.leaf 0) (.leaf 0)))))) (.split 44 (.split 36 (.split 32 (.split 30 (.leaf 0) (.split 31 (.leaf 0) (.leaf 4398151892992))) (.split 34 (.split 33 (.leaf 13835621039603974144) (.leaf 18446744004990074880)) (.split 35 (.leaf 7) (.leaf 0)))) (.split 40 (.split 38 (.split 37 (.leaf 0) (.leaf 0)) (.split 39 (.leaf 9223372036854775808) (.leaf 15393162789379))) (.split 42 (.split 41 (.leaf 0) (.leaf 0)) (.split 43 (.leaf 0) (.leaf 0))))) (.split 51 (.split 47 (.split 45 (.leaf 0) (.split 46 (.leaf 0) (.leaf 0))) (.split 49 (.split 48 (.leaf 0) (.leaf 0)) (.split 50 (.leaf 0) (.leaf 0)))) (.split 55 (.split 53 (.split 52 (.leaf 0) (.leaf 0)) (.split 54 (.leaf 0) (.leaf 0))) (.split 57 (.split 56 (.leaf 0) (.leaf 0)) (.split 58 (.leaf 0) (.leaf 0))))))) (.split 89 (.split 74 (.split 66 (.split 62 (.split 60 (.leaf 0) (.split 61 (.leaf 0) (.leaf 0))) (.split 64 (.split 63 (.leaf 13510800090071040) (.leaf 65536)) (.split 65 (.leaf 18446744071562067968) (.leaf 18446744073709551615)))) (.split 70 (.split 68 (.split 67 (.leaf 18446744073709551615) (.leaf 288230376151711743)) (.split 69 (.leaf 0) (.leaf 18446744073709420544))) (.split 72 (.split 71 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 73 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 81 (.split 77 (.split 75 (.leaf 18446744073709551615) (.split 76 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 79 (.split 78 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 80 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 85 (.split 83 (.split 82 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 84 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 87 (.split 86 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 88 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))))) (.split 104 (.split 96 (.split 92 (.split 90 (.leaf 18446744073709551615) (.split 91 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 94 (.split 93 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 95 (.leaf 18446744073709551615) (.leaf 18446744073709551615)))) (.split 100 (.split 98 (.split 97 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 99 (.leaf 18446744073709551615) (.leaf 18446744073709551615))) (.split 102 (.split 101 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.split 103 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))) (.split 111 (.split 107 (.split 105 (.leaf 17293822569102704639) (.split 106 (.leaf 2749787815680) (.leaf 190840034461483008))) (.split 109 (.split 108 (.leaf 0) (.leaf 0)) (.split 110 (.leaf 159383552) (.leaf 0)))) (.split 115 (.split 113 (.split 112 (.leaf 0) (.leaf 2040693581152256)) (.split 114 (.leaf 4294967296) (.leaf 0))) (.split 117 (.split 116 (.leaf 1024) (.leaf 0)) (.split 118 (.leaf 0) (.leaf 2252349569499136))))))))
    [hitSet89, hitSet107, hitSet26, hitSet414, hitSet415, hitSet416, hitSet417, hitSet418, hitSet419, hitSet420, hitSet421, hitSet422, hitSet30, hitSet31, hitSet423, hitSet346]

def answers59 : List (List Nat) := []

def choose0_0 (i : Fin query1.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨12, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨14, by decide⟩
  | 3 => ⟨15, by decide⟩
  | 4 => ⟨16, by decide⟩
  | 5 => ⟨9, by decide⟩
  | 6 => ⟨10, by decide⟩
  | 7 => ⟨20, by decide⟩
  | 8 => ⟨21, by decide⟩
  | 9 => ⟨0, by decide⟩
  | 10 => ⟨2, by decide⟩
  | 11 => ⟨19, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_1 (i : Fin query52.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨19, by decide⟩
  | 2 => ⟨20, by decide⟩
  | 3 => ⟨21, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨12, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨14, by decide⟩
  | 8 => ⟨15, by decide⟩
  | 9 => ⟨16, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_2 (i : Fin query53.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨19, by decide⟩
  | 5 => ⟨12, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨14, by decide⟩
  | 8 => ⟨15, by decide⟩
  | 9 => ⟨16, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_3 (i : Fin query54.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨2, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_4 (i : Fin query55.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨2, by decide⟩
  | 13 => ⟨18, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_5 (i : Fin query56.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨18, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨2, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_6 (i : Fin query57.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨18, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨2, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_7 (i : Fin query58.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨18, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨2, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose0_8 (i : Fin query59.count) : Fin query0.count :=
  match i.val with
  | 0 => ⟨20, by decide⟩
  | 1 => ⟨21, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨19, by decide⟩
  | 4 => ⟨12, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨14, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨18, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨2, by decide⟩
  | 15 => ⟨17, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_1 (i : Fin query2.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨10, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨6, by decide⟩
  | 8 => ⟨12, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨14, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨2, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨3, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_2 (i : Fin query10.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨11, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨14, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨15, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨3, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_3 (i : Fin query19.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨12, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨3, by decide⟩
  | 14 => ⟨15, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_4 (i : Fin query27.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨11, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨3, by decide⟩
  | 14 => ⟨0, by decide⟩
  | 15 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_5 (i : Fin query34.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨12, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨2, by decide⟩
  | 13 => ⟨1, by decide⟩
  | 14 => ⟨3, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_6 (i : Fin query40.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨11, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨15, by decide⟩
  | 14 => ⟨3, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_7 (i : Fin query45.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨12, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨15, by decide⟩
  | 14 => ⟨3, by decide⟩
  | 15 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

def choose1_8 (i : Fin query49.count) : Fin query1.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨8, by decide⟩
  | 2 => ⟨5, by decide⟩
  | 3 => ⟨9, by decide⟩
  | 4 => ⟨11, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨12, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨13, by decide⟩
  | 9 => ⟨14, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨2, by decide⟩
  | 12 => ⟨1, by decide⟩
  | 13 => ⟨3, by decide⟩
  | 14 => ⟨0, by decide⟩
  | 15 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_3 (i : Fin query3.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨4, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨13, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_4 (i : Fin query4.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨4, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_5 (i : Fin query5.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_6 (i : Fin query6.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨4, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_7 (i : Fin query7.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨13, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_8 (i : Fin query8.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨4, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose2_9 (i : Fin query9.count) : Fin query2.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨4, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_2 (i : Fin query11.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_3 (i : Fin query12.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨8, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨6, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_4 (i : Fin query13.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_5 (i : Fin query14.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_6 (i : Fin query15.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_7 (i : Fin query16.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_8 (i : Fin query17.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose10_9 (i : Fin query18.count) : Fin query10.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨12, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_3 (i : Fin query20.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨12, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_4 (i : Fin query21.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_5 (i : Fin query22.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_6 (i : Fin query23.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨12, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_7 (i : Fin query24.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_8 (i : Fin query25.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨12, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose19_9 (i : Fin query26.count) : Fin query19.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_4 (i : Fin query28.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨14, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_5 (i : Fin query29.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨2, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_6 (i : Fin query30.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨5, by decide⟩
  | 9 => ⟨2, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_7 (i : Fin query31.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨10, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨2, by decide⟩
  | 10 => ⟨5, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_8 (i : Fin query32.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨2, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose27_9 (i : Fin query33.count) : Fin query27.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨14, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose34_5 (i : Fin query35.count) : Fin query34.count :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨13, by decide⟩
  | 8 => ⟨8, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨4, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨10, by decide⟩
  | _ => ⟨0, by decide⟩

def choose34_6 (i : Fin query36.count) : Fin query34.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨4, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨11, by decide⟩
  | 12 => ⟨10, by decide⟩
  | _ => ⟨0, by decide⟩

def choose34_7 (i : Fin query37.count) : Fin query34.count :=
  match i.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨8, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨4, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨13, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose34_8 (i : Fin query38.count) : Fin query34.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose34_9 (i : Fin query39.count) : Fin query34.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨8, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨13, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨11, by decide⟩
  | _ => ⟨0, by decide⟩

def choose40_6 (i : Fin query41.count) : Fin query40.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨15, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose40_7 (i : Fin query42.count) : Fin query40.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨10, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨6, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨5, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose40_8 (i : Fin query43.count) : Fin query40.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨4, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨2, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose40_9 (i : Fin query44.count) : Fin query40.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨10, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose45_7 (i : Fin query46.count) : Fin query45.count :=
  match i.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨5, by decide⟩
  | 6 => ⟨15, by decide⟩
  | 7 => ⟨12, by decide⟩
  | 8 => ⟨8, by decide⟩
  | 9 => ⟨9, by decide⟩
  | 10 => ⟨4, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose45_8 (i : Fin query47.count) : Fin query45.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨8, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨12, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose45_9 (i : Fin query48.count) : Fin query45.count :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨8, by decide⟩
  | 6 => ⟨9, by decide⟩
  | 7 => ⟨2, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨15, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨13, by decide⟩
  | _ => ⟨0, by decide⟩

def choose49_8 (i : Fin query50.count) : Fin query49.count :=
  match i.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨6, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨0, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨14, by decide⟩
  | 8 => ⟨4, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

def choose49_9 (i : Fin query51.count) : Fin query49.count :=
  match i.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨8, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨14, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

end P196.OriginalCountObserver.FirstHit89FibreCertificate
