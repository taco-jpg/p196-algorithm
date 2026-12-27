# GrowingSeventeenZero R1

The original compile reported exactly two failed omega goals. The first treated carry/backCarry at v+1+1 separately from v+2; the second treated backCarry at v+2+1 separately from v+3.

The repair adds simp only [Nat.add_assoc] to the two local pairs of column equations before the existing arithmetic proofs. The complete public12 statement, private scalar helper, Foundation import, all options and full1 literal audit are unchanged. The exact inverse recipes recover the original source.

All prior failed source, raw log, receipt, activation, result and copied-dependency receipt are retained. The failed log's sorryAx diagnostic is historical failure output and is not accepted axiom evidence. This packet grants no native or theorem acceptance.
