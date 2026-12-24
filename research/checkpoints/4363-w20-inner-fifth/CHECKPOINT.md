# W20/T240 next inner coefficient: exact source draft

Status: COMPLETE PHYSICAL PROOF DRAFT / UNCOMPILED / NO CAP OR P196 VERDICT.

This checkpoint follows issue481 comment8027282711. Ownership audit read current comments through8027239581 和 the canonical W20ScalarT240 directory. No existing W20/T240 fifth-from-inner owner or module appeared. The N228 LEFT, neutral-wire fixed-prefix, 和 W20 OUTER-profile lanes remain separate.

## Mathematical purpose

FourthStep tracks (y,z,x) from actual suffix [y,z,x,scalar(t)]. Its stationary branch quantifies a predecessor v with an inlet d. Those witnesses may differ between neighboring edges of the relaxed graph. FifthStep retains that predecessor as the shared coordinate w in actual suffix U++[w,y,z,x,scalar(t)]. The omitted-prefix low exit b is still actual in the intended physical theorem; no independently selected cap inlet is substituted.

The Lean file gives the exact three-case formulas. Put
a=(w+b)/10, l=(y+a)/10, m=(z+l)/10,
h=(x+c)/10, k=(z+h)/10, j=(y+k)/10, f=(x+m)/10.
The low normalized digits are (w+b)%10,(y+a)%10,(z+l)%10,(x+m)%10,(s+f)%10.
The reverse normalized digits at w,y,z,x are (w+j)%10,(y+k)%10,(z+h)%10,(x+c)%10.
Odd phases sum aligned columns 和 require f=c. Moving even phases pair each low digit with the preceding retained high column. Stationary even phases shift the high contribution inward, retain the actual terminal scalar equation, 和 use the same exterior v,d in b=(v+d)/10 and the ww equation.

The draft fifthStep_fourth projects with Fourth's inlet (w+b)/10. Its stationary witness is exactly v=w,d=b. This preserves all old equations; it is a proof draft rather than a verified new theorem.

## Exact outstanding physical obligation

FifthEdgeObligation names the full missing claim with original edgeB, both actual scalar tails, odd-tail carry, explicit width>=5, and t<240. At width5, U is empty. The predecessor must then come from the unchanged penult_width_two_boundary at the W20 cut, and its high carry from the original complete high-exit equality. For nonempty U, use its last actual coefficient and the preceding actual prefix exit. The intended proof directly reuses the normalization and raw-window helpers already used by verified FourthPhysical.

FifthCapsObligation retains original capsB and actual row((t+1)%240), including239->0. Neither obligation is asserted as an axiom or theorem. The checkpoint contains no sorry, admit, or substitute assumption.

## Finite cost and strict limits

If the current computed561-state Fourth graph passes its separate gate, its product with w in0..18 supplies10659 candidate phase-states. Odd and moving successors need only2 possible inlet bits. Stationary successors can be generated from the38 bounded (v,d) pairs, with b determined; no target-state enumeration is necessary. Root's separately owned bounded-normalization witness lemma could reduce this to2 inlets times10 high digits after that lemma is accepted. No such enumeration or simplification proof was run here.

The extra shared coordinate is a structural refinement. Strict extra pruning, graph nonemptiness, and physical realizability remain unknown. Clock reduction modulo12 never identifies cap words12 times apart. The current Fourth finite gate, single cloud constructor, and all optional producer cuts remain unchanged.

## Complete physical draft added

FifthPhysical.lean now contains the full edge_fifth_quint proof term, edge_fifth_of_scalar_tails, and caps_fifth_step. It adds one bounded suffix position to the already accepted FourthPhysical extraction pattern while reusing tail_norm_append, tail_norm_length, tail_norm_carry_le, tail_raw_at, scalar-tail facts, and penult_width_two_boundary. Every original edge guard remains in the input; actual low b is norm U's exit. The width5 empty-prefix branch uses the real W20 predecessor and original high-exit equality; the nonempty branch uses U's last actual coefficient and its preceding actual carry.

The source has no sorry, admit, custom axiom, finite oracle, or reused unverified object. It has NOT been compiled or officially replayed. Root owns the single coordinated gate and the separate projected finite diagnostic. No independent compiler, graph enumeration, or solver was launched by this author. The earlier exact FifthRelation source is unchanged. Any compiler errors must be fixed before canonical publication or producer use.
