# Same-terminal refinement of the nongrowing head-two predecessor

## Status and exact scope

This packet is SOURCE_ONLY_NOT_RUN. Its single public endpoint
strong_four_five_both_terminal_product has eight explicit inputs:
t, L, W, d, e, g, the bound 110<=t, and the complete previously constructed
StrongFourFiveTerminalProduct record. No width, prefix, selected carry, or
independent predecessor is added to the theorem's hypotheses.

The complete input is the first conjunct of the output. The same h and p
are extracted once from that input and retained with their canonical clocks,
width equations, every-column maps, original incoming cover, and the
entire growing-p refinement. The original growing head-nine h alternative
is returned literally. The new result concerns only the conditional
nongrowing p arm; it does not eliminate that entire arm or any other
original first-hit branch.

## Two new necessary conclusions

Write p_i for the folded column sum on the same predecessor p at clock
(t-5)-1. Conditional on its terminal carry being zero, the original
complete cover supplies p_0=2 and p_1=10 or p_1=12. The new conclusions are

- p_1=10 implies p_2<=14.
- p_1=12 implies p_2 is not 8.

Every processed low and high carry on p,h,g remains explicit in
NongrowingTerminalPullbackRows. The inner carries
a=carry p(V-3), b=carry h(U-3), c=carry g(W-3) remain free bits.
No surviving assignment is claimed to extend to a whole word or occur
on the original decimal196 orbit.

## Why the first bound holds

The admissible column bound gives p_2<=18. If p=[2,10,z] with15<=z<=18,
the nongrowing p-to-h map gives h=[5,1,2z-19+a].
The third h column is at least11. The following nongrowing h-to-g map
therefore has g_0=10 and g_1=3. The retained growing g-to-e map gives
e_1=4, contradicting the original StrongFour post_second bound e_1<=3.

This restriction uses the already accepted small-second bound; it does
not require a new whole-word product calculation.

## Why [2,12,8] is impossible under the same terminal product

For p=[2,12,8], the complete carry equations give

h=[5,4,17+a],
g=[10,9,14+2a+b],
e=[1,1,5+2a+b].

Thus the third e column is one of5,6,7,8, independent of c.
The accepted product path is attached to this SAME e, at clock t-4+1.

The accepted one_target theorem sends the first label1 from exterior
state0 to state0 or16. A new finite64-state check proves that label1
cannot depart from16. Applying one_target to the second edge leaves
the SAME state at boundary2 equal to0 or16. The accepted
zero_or_sixteen_label_small theorem then bounds the third label by3.
That contradicts the forced third column5+2a+b.

The proof uses consecutive edges with their shared states. It never
applies e's product directly to p or h.

## Finite proof and exact history bridge

The kernel-decision lemma has exactly2 choices for p's second column,
19 values for its third column, and2 values for each of a,b,c:304 total.
Its premise contains the actual right-carry conditions, output heads,
e_1<=3, and the conditional product consequence e_1=1 -> e_2<=3.
This weaker premise leaves194 assignments and implies both conclusions.

The fuller diagnostic retains all304 records, including all rejected
records. There are230 before the full product filter,148 afterward,
and106 after also consulting the existing forward-prefix table.
Those extra table-membership figures are diagnostic context only:
neither forward-table bound is a premise of the two new Lean conclusions.

The four public port/map helpers are reused from the exact public-port
R1 parent. The result keeps all eight processed ports for each input row.
The same exact predecessor maps supply the first-three equalities.
All widths>=3 come from the accepted late_prefix_mem theorem at their
own actual clocks under110<=t. No extra fit hypothesis is assumed.

## Verification boundary

The source and full8 audit are immutable and readback exact. It uses
decide +kernel for the64-state mask and304-assignment conditional lemma,
with no new axiom, proof hole, native_decide, or resource-option increase.
The accepted product and original dependency proofs are reused.

Independent source/API review and actual Lean4.19 compilation, official
same-object replay, full imported-type checking and axiom auditing remain
pending. No compiled theorem or resolution of P196 is claimed.
