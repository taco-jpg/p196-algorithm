# SAME nine-three-two even-fourth return frontier

Status: SOURCE_ONLY_UNCOMPILED. All statements below are necessary incoming conditions on the supplied actual canonical row; no occurrence, global obstruction, or closed finite-family return is claimed.

## Public scope

Both endpoints take k, W, d, b, the actual canonical proof, W >= 5, b <= 1 and four exact columns. The intermediate endpoint starts at [4,11,10,10+2*b]. The full endpoint starts at [9,3,2,2+4*b] and retains both earlier actual rows, their exact clocks, complete column joins, widths, growth flags and all carry ports.

## First SAME predecessor

The literal nine_three_forces_nongrowing helper excludes growing input of [9,3]: a growing head9 has predecessor outer18, whose reflected second remainder is at least8, contradicting output3.

With no growth, the four scalar cells give predecessor [4,11,10,10+2*b]. Its low carries are [0,0,1,1,1] and its reflected carries are [0,1,1,1,1]. The third and fourth cells both use the new parametrized NgCell result for lo=hi=1, output2+4*b: the predecessor coefficient is10+2*b and both outgoing ports are1. Third-column specialization is b=0.

The canonical predecessor has exactly widthW and clockk-1. No fresh row with only the same prefix is substituted for it.

## Why the second incoming mode is growing

For a nongrowing input of [4,11,10,10+2*b], the exact cells give [2,5,15,4+b], low[0,0,0,1,0], reflected[0,0,1,0,1]. No growth makes its width equal to the supplied actual row's width, hence at least5.

The current source-reviewed TwoFiveThirdUpperBound is applied directly to this SAME canonical row at clockk-1. Its first two columns2,5 imply third<=13, whereas the stored third is15. No fourth premise is needed by that supplier. This excludes only the nongrowing alternative of the actual intermediate row. It does not assert a physical growing exclusion for every folded word.

## Surviving growing predecessor

The head and second cells give [13,7+9*u,...], low carry1=1 and low carry2=u. The third output10 gives predecessor third3+9*v and low carry3=v. The fourth output10+2*b gives
  x = 7+2*b+9*t,
  (x+v)/10 = t,
  b+v <= 1+t,
  b+s <= 1+t.
All u,v,t,s are binary and are bound to the exact reflected carries.

Thus the oldest row has prefix [13,7+9*u,3+9*v,7+2*b+9*t],
low[0,1,u,v,t], reflected[1,u,v,t,s]. Its widthM satisfies M+1=W and M<W. If b=1, then v<=t and s<=t. In particular b=1,t=0 retains x=9 with v=s=0; that wrap is not discarded. No further interior-bit restriction is claimed.

## Physical reflection ports

Width4 is incompatible with outer13 versus fourth7+2*b+9*t. Width6 would equate third3+9*v to fourth7+2*b+9*t, which is impossible for the bounded bits. Therefore M>=5 and M!=6.

At M=5, reflected second/fourth equality, central parity and the overlapping carry1 give b=0, v=1, t=u and s=1.
At M=7, central fourth parity and carry3 overlap give t=1 and s=v.
At M=8, the two fourth carry positions coincide, giving s=t.
These clauses retain the surviving boundary cases; they are not standalone finite-width or numerical-orbit corollaries.

## Complete actual-history attachment

The full endpoint returns p at orbit196(k-1), widthW, and q at orbit196((k-1)-1), widthM. Both canonical proofs, admissibility proofs, exact nextWidth equalities and all-index column joins are returned. It also records k-1<k and (k-1)-1<k-1.

The existing NineFifteenOneTenGrowingRestriction u=0,v=0 alternative supplies an actual q of prefix[9,3,2,2+4*w], widthL>=7, at the already retained clock((k-1)-1). Applying this standalone theorem at that exact row with b=w preserves the earlier parent history. A full outer-parent consumer has not been written in this packet.

## Reuse and limits

Fifteen helper bodies are literal: twelve from the accepted TenFourSixteenNineReturnFrontier source and three from the separately reviewed NineThreeSixSixteenObstruction. No donor public theorem is imported. Five new scalar proofs, three physical profiles and two public actual-history proofs are written in Lean. No scalar enumeration, prior proof suite, Lean process, original transcript, parser or archive was executed.

Root supplied the preliminary route. V1 authored this derivative after rederiving its cells and boundary ports. Current independent review and native compilation remain pending. The only unaccepted direct module import is the exact current TwoFiveThirdUpperBound. The surviving head13 family still needs an actual-history obstruction or a closed strict return; the new local width drop alone does not establish global termination.
