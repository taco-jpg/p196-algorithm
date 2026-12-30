# Actual phase20 neutral-nine refinement

The source prefix is exactly Q20.take11 = [12,15,9,3,3,14,2,16,15,8,10], with width at least 12 and the actual next-row coefficient Q21[10] = 0. The first endpoint assumes only those data and the original caps/b premises.

The actual moving edge at source depth 12 gives (D+1)%10 + (10+(D+H)/10)%10 = 0, where D is the actual Q20[11] and H is the actual omitted carry H20(12). A new Fin19/Fin2 kernel-decided lemma gives D=9 and H=0. The exact original source prefix computes L20(12)=1.

The existing MovingNineTail.moving_nine_tail_impossible is applied to the SAME full original20/21 edge at depth 12. Target H21(11)=0 would contradict that theorem. Its actual cap-derived bit bound therefore gives H21(11)=1. Normalizing the actual edge also supplies Q21.take11=[9,5,13,6,8,7,9,13,14,9,0].

The second endpoint retains explicit H21(10)=0 and H22(10)=0 premises. The existing Terminal21NineNextZeroProfile theorem then gives Q22[10]=2*0+1+1=2. No later-row filter, global bridge or guessed carry is introduced.

Verification: the current source passed the qualified local Lean4.19 diagnostic in 2.940870869999344 seconds with a 6 GiB address-space bound, 1200-second wall bound and one thread. The finite helper has no axioms; both public actual-row endpoints report only propext, Classical.choice and Quot.sound. This is not official repository acceptance or ledger adoption. Independent full source review is pending.

The initial failed attempt and full logs remain in diagnostics/attempt-01. Its sole wrapper lambda rewrite issue is corrected by the exact inverse recorded in ALIAS_CORRECTION.json. No successful target or dependency was recompiled.
