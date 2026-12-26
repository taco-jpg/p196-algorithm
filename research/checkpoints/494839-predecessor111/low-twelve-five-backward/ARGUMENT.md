# Original LOW/N12 V5 backward history

Status: Qualified local Lean PASS; independent source review pending; official acceptance pending.

Write Q_s = rows.getD (b+s) [], a_s(i) = Q_s.getD i 0, 和 H_s(d) = highCarry (b+s) Q_s d. Coefficient indices are zero based; carry depths count the preceding cells. The original endpoint assumes capsB, b = 0/80/160, width at least 11, the existing LOW source20 prefix hypotheses, a_20(8) = 15, a_21(8) = 12, 和 a_21(9) = 5. It assumes no phase27/31/36 filter or chosen carry.

The retained forward interface excludes E = 6 at V = 5, gives E = a_20(9) = 15 和 K = H_21(10) = 1, 和 supplies the actual row21/22 prefixes. On the SAME original moving20 edge, the existing finite fifteen-to-five inverse gives a_20(10) = 9 和 H_20(11) = 0. The actual high-carry recurrence gives H_20(10) = 0; the exact prefix gives L_20(11) = 1.

The retained original LOW/N12 history supplies Q_19.take10 = [6,7,9,11,11,6,11,7,17,17], H_19(10) = 0, Q_18.take10 = [1,15,12,8,12,12,17,9,7,9], 和 H_18(10) = 1.

Actual19 is clock0/nonmoving. Its new output equation is

    (x+1)%10 + (x+h)%10 = 9,   (x+h)/10 = 0.

With x at most 18 和 h at most 1, the finite kernel lemma gives x = 4 or 9 和 h = 0. These are the actual a_19(10) 和 H_19(11).

Actual18 is clock1/nonmoving. Its new output equation is

    y%10 + (9+(y+k)/10)%10 = x,   (y+k)/10 = 1.

The second finite kernel lemma gives exactly the following paired consequences:

| a_18(10) | a_19(10) | H_18(11) | L_18(11) | H_19(11) |
|---|---|---|---|---|
| 14 | 4 | 0 or 1 | 1 | 0 |
| 9 | 9 | 1 | 0 | 0 |

The nine crossing remains in the second case: source low0/high1, target high0 on full edge18. No stationary-nine contradiction is asserted there.

The original endpoint also gives Q_20.take11 = [12,15,9,3,3,14,2,16,15,15,9], Q_21.take10 = [9,5,13,6,8,7,9,13,12,5], H_21(9) = 0, 和 Q_22.take10 = [18,11,6,13,16,15,9,7,5,12]. All rows, ports, carries, 和 widths refer to the original caps instance.

The first new-module compile passed once in 112.91589647300134 seconds; the original profiler reports 107 seconds importing retained objects. Both new finite lemmas are axiom-free. Both actual theorems use propext, Classical.choice, 和 Quot.sound. The recovered reported Lean4.19 distribution remains unauthenticated; this result is qualified local evidence. No old proof was compiled/replayed, 和 no census or transition enumeration ran.

Exact files: [source](Terminal20TwelveFiveBackward.lean.txt), [identities](HELPER_IDENTITY.json), [original execution](attempt01.run.json), [original log](attempt01.log), [dependency APIs](DEPENDENCIES.json).
