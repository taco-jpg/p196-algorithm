# Same original fourth17: verified phase19 fourth bound

P196 remains UNDECIDED.

Module `P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenSeventeenFourth` contains two public endpoints under `UniformCapLeftTailDynamics.PhaseNineteenSeventeenFourth`:

- `zero_zero_high_phase19_fourth`: complete phase16/18 words from `6::0::0::k::N`, with 15<=k<=16, force the actual target fourth coefficient into3..6.
- `returning_nine_nine_seventeen_fourth`: for the SAME original `PhaseFifteenNineteenHeadTrace Q V B` 和 explicit `B=12::9::9::17::J`, retain that trace 和 prove `3 <= (Q 19).tail.tail.tail.headD 0 <= 6`.

The actual successive coefficients are k=15+c, e=k%10+1 in6..7, u=2e+g in12..15, 和 target fourth=u%10+1 in3..6. Here c,g are actual reverse suffix scans, each bounded by1. Complete phase16 terminal 和 phase18 terminal4 remain; the length proof excludes a projected terminal masquerading as the fourth target coefficient. No independent carry assignment is used.

Original repaired compile8.049690413s 和 official same-object replay5.936558952s passed. Both in-module axiom audits contain only propext/Classical.choice/Quot.sound. No separate imported audit is claimed. The216 accepted dependencies were reused without recompilation or replay.

Original source f45fd941 failed solely on scalar reassociation8+(7+c)=15+c in the physical complete-word identity. Current58514c72 adds only one simplification line. Full inverse source comparison preserves every theorem header/import/option/audit. The original failed source, receipt 和 diagnostic are included. Independent source/math peer is pending.

The earlier D11 P.head13→B.fourth17 candidate675c5006 is a separate source-only result; this verified theorem assumes its displayed B equality explicitly 和 does not claim that earlier candidate has passed native verification. The further proposed phase23 second3 consequence is not part of this module.
