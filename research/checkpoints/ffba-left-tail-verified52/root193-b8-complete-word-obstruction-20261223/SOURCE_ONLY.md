# Complete phase38 b8 high-tail obstruction

Status: SOURCE_ONLY_NATIVE_PENDING. P196, First228, original196 Entry, and physical realization remain unresolved.

## Intended theorem
For bounded G with 7 <= G.length, retain the complete equation

    paddedScan G 1 0 (7 + exitCarry G.reverse 0) 8
      = [11,6,11,13,10,14,8] ++ F.

Then exitCarry F.reverse 1 is nonzero. If F is bounded, it is exactly 1. In particular this applies to the actual same phase38 word G = aligned T 0 0, without identifying independently witnessed prefixes.

## Complete-word argument
A state (i,s,p) records the actual lower inlet, the reverse-zero carry of the same remaining word, and the actual leading pad. For a digit a in 0..18 and the next reflected carry c in 0..1, a step producing y requires (a+c)/10=s and (a+i)%10+p=y. The next state is ((a+i)/10,c,(a+c)%10).

Starting at (1,0,7) or (1,1,8), the seven fixed output cells [11,6,11,13,10,14,8] force the residual state (1,0,9). The finite certificate retains duplicate derivations; independent inspection finds 32 entries, all that state. This certificate selects a state, not a maximum input length.

For the entire residual paddedScan R 1 0 9 8 with exitCarry R.reverse 0=0, assuming zero reverse-one output carry forces the first input digit to be 9, the next actual reflected carry to be 0, and the output tail carry to be 0. The residual is again in state (1,0,9). Induction on the finite input list reaches the empty residual, whose complete padded output is [18] and whose reverse-one carry is 1. This contradicts the assumed zero port.

## Lean source and exact scope
Module P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightEightHighTail. Source git blob 49091531c524dcb12cffccbfe44c68b951c53681, 8399 bytes, SHA256 e1f9edae9ccecb7dd48696fcd59a444ba883c64e97e7b9457963e16d1ba8c80f.

Seven theorem bodies, four public axiom requests:
- complete_scan_states_cover
- padded_nine_reverse_nonzero
- complete_phase38_eight_tail_nonzero
- aligned_phase38_eight_high_tail

Namespace UniformCapLeftTailDynamics.PhaseThirtyEightEightHighTail. No sorry, admit, custom axiom, or native_decide. This source imports RootEightPhaseFourteenThirtySmallOnePrefixInverse, which is still a pending prerequisite and is not asserted to be in accepted712. Neither a paper argument nor finite arithmetic inspection is being counted as compiled Lean.

Tail has independently read all seven bodies, reproduced the complete state multiplicities and terminal case, and reported no concrete mathematical or API objection so far. The full formal peer and original Lean compilation remain pending. Tail owns attaching the same-T/same-F high-port consequence to the physical late14 adapter. Root continues b8; Tail continues the complementary b9 restrictions. The frozen native660 cohort remains unchanged.

## Corrections and boundaries
The earlier informal scalar expression for a residual phase40 head omitted its lower inlet. The correct expression is (k+1)%10 + 7 + r + s. No source here uses the erroneous expression. The new complete-word argument supersedes the diagnostic zero-port prefix search; finite absence of short words is not used as an unrestricted exclusion.

This excludes the b8 zero-reverse-tail-port subcase once compiled and attached to the actual trace. It does not exclude the b8 high-port subcase or establish a global P196 result.
