# TenFourFive affine actual incoming cover

## Result and status

The paired Foundation-only module exposes one endpoint, `actual196_ten_four_five_affine_incoming_profile`, with thirteen explicit arguments. Its status is **SOURCE_ONLY_GENUINE_REVIEW_AND_NATIVE_PENDING**. Source and literal full-type audit are paired at `53d296e9c92cee368cd59ed8de22092559aba526`; this packet does not assert that Lean has compiled or accepted them.

The inputs are an actual canonical representation d of orbit 196 k, positive time k, width W>=4, binary naturals a,c, and current prefix [10,4+9a,5+9c]. The conclusion derives W>=6 and returns a single canonical predecessor r at k-1, with its actual width L, admissibility, the exact next-width equality, and equality of every output column below W. That witness is selected once, before the incoming-mode split.

Let p=columnSum r L. Low cuts mean [carry p 0,carry p 1,carry p 2,carry p 3]. Reflected cuts mean [carry p L,carry p (L-1),carry p (L-2),carry p (L-3)].

| Mode | Width and bits | Predecessor prefix | Low cuts | Reflected cuts |
| --- | --- | --- | --- | --- |
| Nongrowing | L=W, L>=6 | [5,2+4a,2+10a+5c] | [0,0,0,a] | [0,0,a,1-c] |
| Growing, zero third | L+1=W, L>=5, a=0, c=0 | [9,14,0] | [0,0,1,0] | [1,1,0,h] |
| Growing, nine third | L+1=W, L>=6, a=0, c=0 | [9,14,9] | [0,0,1,1] | [1,1,1,1] |
| Growing, eighteen third | L+1=W, L>=5, a=0, c=1 | [9,14,18] | [0,0,1,1] | [1,1,1,h] |

Every existential h has h<=1. The nongrowing width-six case satisfies a+c=1. In the growing zero-third case L=5 forces h=1, whereas L=6 forces h=0. In the eighteen-third case either L=5 or L=6 forces h=1. These conditions are in the full public type.

This is a necessary cover. It neither asserts occurrence nor excludes the remaining prefixes. In particular, the nine-third wrap survives.

## Exact accepted reuse

The bounded authenticated catalog already supplied the two required nongrowing arithmetic implications. Accepted FiveNineNine source e4f23b3ad00514e61411bec5047c9d4090eaa231 contains the literal private declarations ng_fourteen_four_second and ng_fourteen_five_third with exactly the required cells. Their names reflect an earlier application, but the mathematical inputs are the same. Both complete declarations, including proof bodies and trailing layout, are copied unchanged. No new nongrowing proof or census is introduced.

Accepted TenNineOne source 586f6bfcb3b5e96c7a82baeb52c5be6d5feb49c8 supplies ten further literal private declarations: NG cell definition and adapter, growing-head definition and adapter, growing emission, reflected transition, canonical-column uniqueness, actual predecessor adapter, NG outer10, and growing head10. All twelve complete blocks are pinned and compared against their complete original source files.

Saved native receipts 7ce6e2e17793f15f1c777912b0c4e311064ef086 and 6cf124d4f520050f9b9ee4775b26fe5dc6cf4376 bind these exact source hashes to three successful stages per donor module. Their full saved texts are in AUTHOR_INPUTS. No accepted proof, object, original endpoint, or old scalar calculation is executed.

No accepted public theorem body is copied. Public Foundation normalization, representation, carry-bound and symmetry APIs are used through their actual interfaces. The source imports only Foundation. The source-only selected-history family motivating this target, and the pending portable ZeroGapTwoElevenIncomingClock object, are not imports or caller assumptions here.

## Nongrowing calculation

The complete actual join supplies all three emitted columns on the same p. Outer10 with low0 and final carry0 gives old outer5, next low0 and reflected1=0. The accepted second-cell lemma gives old second 2+4a, next low0 and reflected2=a. The accepted third-cell lemma gives old third 2+10a+5c, next low=a, and reflected3=1-c.

The mode concerns this same predecessor: carry p L=0 and the next-width definition imply L=W.

## Growing calculation and wrap

The accepted growing-head10 lemma yields old outer9, low1=0 and reflected1=1. The second emitted column therefore equals p1%10. Since a remainder is below ten, 4+9a forces a=0. The same reflected quotient 1=(p1+high2)/10, with high2<=1, excludes old second4 and selects old second14. Its low carry is one.

For the third cell write x=p2, u=high2 and v=high3. The retained equations are

`u=(x+v)/10`

and

`(x+1)%10 + (14+u)%10 = 5+9c`.

The new proof splits only the bits c,u. At c=0,u=0 the equations give x=0. At c=0,u=1 they give x=9 and v=1. The c=1,u=0 combination would require a remainder of ten and is impossible. At c=1,u=1 they give x=18. Each disjunct is formed explicitly and each next low carry follows directly from the carry recurrence.

The x=9 case is essential: its incoming low carry is one, so x+1 crosses a decimal boundary. The packet retains low3=1, high2=1 and high3=1; it does not replace this corner by zero or eighteen.

Only the two new growing scalar statements were diagnosed once: 76 assignments/2 satisfying cases for the second column and 152 assignments/5 satisfying cases for the third. The total is 228 assignments/7 satisfying cases/0 failures. The code and all seven satisfying rows are preserved. The source checker and reproducer inspect that saved record without executing the diagnostic again. These are not Lean acceptance or an orbit census.

## Width and identical-cut arguments

Current width four is excluded before selecting the predecessor. Symmetry at index one would equate 4+9a and 5+9c, impossible for natural a,c. Thus the accepted predecessor adapter's width-five guard is derived from the caller's width-four guard.

In the nongrowing case suppose W=L=5. Both current and predecessor column two are middle columns, so admissibility makes both even. But current 5+9c and predecessor 2+10a+5c have opposite parity. Hence W>=6. At L=6 the reflected index L-3 is the same index3 as the low cut, giving a=1-c; binary c yields a+c=1.

In the growing case L+1=W. If L=4, predecessor symmetry equates second14 with one of 0,9,18. Thus L>=5 and W>=6. In the nine-third branch L=5 would put odd9 at the center, so that branch has L>=6.

At L=5 the reflected index L-3 is index2, whose low carry is one. At L=6 it is index3, whose low carry is already known in each branch. The code transports these equalities with typed same-index facts. It does not equate different canonical rows, substitute away an unrelated current width, or introduce an extra small-width caller.

## Verification boundary

AUTHOR_CHECKS records 101 reproducible text/API/reuse/history-contract checks with zero failures. SOURCE_ASSEMBLY reconstructs every source byte from the exact preamble, twelve donor blocks, two new scalar proofs, two row wrappers, the public theorem and footer. API_BINDINGS carries complete raw2367-byte public/audit maps, trimmed2361-byte maps and the exact thirteen-call order.

The unpublished source assembler initially inserted twelve extra separator newlines after the donor blocks. Pre-pair exact-block checking identified those layout differences. Removing those separators and a redundant #check line restored all twelve exact blocks without changing any theorem type or proof. The complete forward/inverse correction is preserved separately. No published source revision was required.

Independent review and native compilation remain pending. Root owns future native selection, strict compilation, official same-object replay, imported type audit and object custody. The current fixed FIVE selection, archives/intakes and refs are unchanged.
