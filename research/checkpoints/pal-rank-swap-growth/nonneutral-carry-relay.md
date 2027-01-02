# Nonneutral carry-count relay (finite)

The source folded word is even, `[18,15] ++ 9^(8+k) ++ [3,1]`. It is realizable by a positive decimal digit word using digit splits `min(q,9), q-min(q,9)`, with no leading zero. Its digit sum is \(37+9(8+k)\), hence residue 1 mod 9. An ordinary odd raw pair prevents a literal palindrome at the source.

The exact path uses original `Transition`, `emit`, `Terminal`, and `terminalCenter/Extra`. The Lean certificate `NonNeutralCarryRelay.lean` proves every physical transition for arbitrary k via a fixed absolute cut 8, using a full-state self-loop on 9 at each cut. The weighted path adds the actual outgoing low carry and reflected high carry at every ordinary pair, and the odd-center high carry when present. This is a physical path certificate; a separate kernel theorem connecting its new weighted-list relation to the numeric carryCount is not supplied here. Existing physical transducer semantics give the paper interpretation. Original literal arithmetic below is not an all-time proof.

| Clock | kind | count |
|---:|:---:|---:|
| 0 | G | 12+k |
| 1 | G | 12+k |
| 2 | G | 12+k |
| 3 | F | 12+k |
| 4 | F | 15+k |
| 5 | F | 13+k |
| 6 | G | 12+k |
| 7 | F | 14+k |
| 8 | F | 8+k |
| 9 | F | 14+k |
| 10 | F | 6+k |
| 11 | G | 20+k |

When k=3j, every F up to clock 10 has positive count, and the first four genuine growths (0,1,2,6) have count divisible by 3. Thus the original numeric residue carry safety theorem applies across that finite prefix. The fifth G at clock 11 has count 20+3j, so the divisible-by-3 guard fails. This is **not a claim that its actual output is palindromic**. The sharper verified criterion `P196.Foundations.UnequalResidueCarrySafety` only requires unequal residue of carry count and source modulo 3 or 9. At this fifth growth the source residue is 2^11=5 mod 9; hence j≡0 or2 mod3 still passes the sharper mod9 condition. No subsequent trace or recurrence is inferred.

Strict Lean 4.19.0 warnings-as-errors and independent official lean4checker succeeded on the immutable certificate blob c00b0cccccf9ff18f2fad08db2ebf0fbc0fb7fb9, all 13 endpoints, standard axioms only. The stricter original numeric guard and its unequal-residue generalization are in Foundations.
