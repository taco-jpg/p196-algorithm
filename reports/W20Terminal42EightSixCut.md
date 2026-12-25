# W20Terminal42EightSixCut

Status: PENDING CANONICAL VERIFICATION.

## Formal scope

The candidate has one module and one public endpoint: `W20ScalarT240.Terminal42EightSixCut.caps_phase42_eight_six_excluded`. Original `capsB width rows = true` implies that actual row `b+42` cannot begin [4,8,6], separately for b=0,80,160. No B14/B2, mask, or auxiliary carry premise is present.

## Argument

The original41 partial edge forces the same actual predecessor prefix [2,4,3] and actual H41(3)=0. The original moving40 partial edge then forces source prefix [2,0,13,9] and actual H40(4)=0. Its actual low carry at depth4 is1. The accepted MovingNineTail zero-case applies to the full original40 edge at depth4, with the same target's actual high carry at depth3.

Coefficient bounds and inlet bounds come from the physical partial edges. Width4 comes from existing cap necessity. The three offsets use their actual port values; no source or target row is identified with another offset.

## Accounting and limits

Two symbolic inverse proofs replace no existing finite checker or domain. Only trivial closed port/head cases are decided. The registry preview contains one endpoint. The source-only review does not constitute compilation, official replay, or an allowed-axiom audit. No global P196 decision or constructor effect is claimed.

See [README.md](https://github.com/taco-jpg/p196-algorithm/blob/e38a7f9da0616a41897a90be6fd2393e0e77722e/research/checkpoints/494839-predecessor52/phase42-eight-six-cut/README.md) for the full argument and [Terminal42EightSixCut.lean.txt](https://github.com/taco-jpg/p196-algorithm/blob/e38a7f9da0616a41897a90be6fd2393e0e77722e/research/checkpoints/494839-predecessor52/phase42-eight-six-cut/Terminal42EightSixCut.lean.txt) for the complete candidate.
