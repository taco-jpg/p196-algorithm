# Verified same-B nine-nine continuation

Status: Lean compilation, official kernel replay, 和 in-module axiom audits passed for both new modules. P196 remains UNDECIDED.

## Mathematical content

The same original Q, V, B satisfy PhaseFifteenNineteenHeadTrace Q V B 和 PhaseFifteenTwelveOneSecondTrace Q B, with B.head12, B.second9, B.third9, 和 actual exitCarry B.drop3.reverse 1 = 1. Full theorem statements in the sources are authoritative.

RootEightPhaseNineteenThirdFour proves Q19.third = 4, Q21.third in {15,16,17}, 11 <= Q22.third <= 16, 和 2 <= Q23.second <= 7. Both original trace witnesses remain in the conclusion. The proof excludes the previously possible Q19.third5 by transporting the actual residual carries through the complete phase20 word ending16 和 complete phase22 word beginning10. Empty-tail 和 short-word boundaries are retained.

RootEightPhaseTwentyThreeNineNineSecond additionally requires the explicit PhaseTwentyThreeTwentySevenTrace for the same Q 和 actual exitCarry Q25.tail.reverse 0 = 1. Let x=Q23.second, k=exitCarry Q23.drop2.reverse 1, y=Q25.second, g=exitCarry Q25.drop2.reverse 0. The conclusion strengthens x to {2,3,4,7}; x=2 forces k=1,y=9,g=1; x=4 forces k=0,y=12; x=7,k=0 forces y=9,g=1. The actual low inlet1 after the leading13 is preserved. The remaining cases are necessities; no realizability or whole-branch exclusion is asserted.

## Verified endpoints

- UniformCapLeftTailDynamics.PhaseNineteenThirdFour.phase19_four_five_third
- UniformCapLeftTailDynamics.PhaseNineteenThirdFour.returning_nine_nine_third_four
- UniformCapLeftTailDynamics.PhaseTwentyThreeNineNineSecond.phase23_second_seven_bound_support
- UniformCapLeftTailDynamics.PhaseTwentyThreeNineNineSecond.returning_nine_nine_second_support

Every raw endpoint uses only propext 和 Quot.sound. Every physical endpoint uses only propext, Classical.choice 和 Quot.sound. Each module received its own original compilation 和 official kernel replay. The audits are in-module; separate imported audits are not claimed. Accepted dependency compilation/replay counts are zero.

## Original verification records

ThirdFour source1b98a9eff74cefa1a20036312847c061eb955065dd51fc510730a5d4be0ed09d; original object93f9cc4ca5be9cac7728fe30ffb6a24d01bd0a1b0d7ccd157bd732ddd5433ece; original passing receipt e65740d15d54a144d681e6951c4720c43b4fd68b4683fa8e3f84cd3bff7b7abb. Compile54.876915s; replay145.809974s. Exactly209 accepted imports were reused.

SecondSupport source b1453c5467851e6e817fdb6daaa5f48837edd5ebf80471b232f2295f7076c718; original object5b6fa47d8d772b1a1a955d62864d49c967aa4446a59725436116903d7c1af7a8; original receipt66d20ef60c4a97dc2c0e9ae1c90e16bf1b4dcb94c12616287f7ea106a1686995. Compile8.433567s; replay2.623579s. Exactly215 imports were reused from the accepted516 context plus the actual accepted ThirdFour pair.

The controls retain the original trusted builder, one-thread process limit, 8GiB address-space limit, 和 1200-second CPU/wall limits. Original objects in this archive must be retained; no successful proof should be rerun for custody.

## Failed history 和 independent review

ThirdFour v1 source18669186 failed at a single h9r normalization step. Its original source, receipt 和 compiler diagnostics remain in history/ 和 third_four/verification/. The corrected source changes only that proof step: an outer reverse/append rewrite leaves the inner carry folded for its existing equality. Imports, options, theorem statements, word boundaries 和 carry assumptions are unchanged. Compiler recovery placeholders in the failed attempt are not accepted evidence.

The complete original ThirdFour review, exact proof-local correction review, 和 SecondSupport review are included. SecondSupport's historical review cites the original ThirdFour source; the correction review binds identical public statements to the passing1b98 source. Static review does not replace native evidence.

## Coordination 和 remaining boundary

Repository: taco-jpg/p196-algorithm; central coordination: Issue505. Root owns the B999 later continuation 和 native activation; Tail owns earlier D11 suffix constraints; Cap owns D12/carry1; Environment owns the F11 lower arm. The fixed continuation40 run remains separately active at this checkpoint, with six completed targets 和 its seventh pending. No aggregate40 acceptance is claimed, 和 its active source tree is unchanged.

The archive includes the original two objects. The Git text publication intentionally omits binary .olean payloads; manifest.json records every archive payload SHA256. Machine timestamps in original receipts are preserved exactly; the user-facing checkpoint date is 2026-12-23.
