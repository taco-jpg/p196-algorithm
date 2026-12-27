# Exact incoming cover for actual [7,6,9]

Status: complete Lean source construction; 72 static author checks /0. Native compilation, official same-object replay, 和 full imported type/axiom audit remain pending. P196 UNDECIDED.

## Statement

For a canonical decimal representation d of orbit(196,k), assume its outer column sums are [7,6,9]. The source derives W≥8 和 k≥9. It returns one SAME canonical predecessor r at clock k−1, of width L≥7 with L+1=W, together with admissibility, the exact next width, 和 the complete column join into d. Its prefix is [16,9,9], its low carry cuts are [0,1,1,1], 和 its reflected carry cuts are [1,0,0,0].

The public theorem 有 seven original callers: k,W,d,hcanon,h0,h1,h2. No positive-clock or width premise is added. The fully expanded imported audit 有 exactly the same raw type.

## Width 和 initial clock

The accepted numeric196 width bounds give k+11≤4W 和 2W≤k+7. Thus W≥3. Width3 would identify column0 with column2, contradicting7≠9; width4 would identify column1 with column2, contradicting6≠9. Therefore W≥5 和 k≥3. The existing previous_columns theorem supplies the actual predecessor at k−1, with its complete canonical join. Its width satisfies L≥4.

## Nongrowing branch

If the terminal carry is0, then L=W. The accepted local cell formulas force predecessor column0=3, low carry1=0, reflected carry1=1; the second cell then forces column1=13. Since k−1>0 和 L≥5, the accepted public theorem actual196_three_thirteen_impossible applies directly to 那 SAME r. This excludes nongrowth. The accepted obstruction is reused as a public interface; its proof is not redeveloped in this packet.

## Growing branch

The accepted growing-head relation with output7 forces predecessor column0=16 和 low carry1=1. Write x=p(1), u=c(L−1), v=c(L−2), where p=columnSum(r,L) 和 c=carry(p). The exact growing emission gives

6 = (x+1) mod10 + (16+u) mod10
  = (x+1) mod10 + 6+u.

With 0≤x≤18 和 u≤1, 这 forces u=0 和 x=9. The low transition gives c(2)=1. The reflected transition 0=floor((9+v)/10), with v≤1, gives v=0.

For y=p(2), the next output equation becomes

9 = (y+1) mod10 + 9.

The same bound0≤y≤18 forces y=9 和 c(3)=1. The next reflected transition forces c(L−3)=0. Thus the growing prefix is uniquely [16,9,9]; the previously tentative [16,9,9−5b] family retains only its b=0 case.

## Small-width contradictions

At L=4, the reflected cut c(L−1)=0 coincides with c(3)=1. At L=5, column2 is the center column, so admissibility requires an even value, contradicting9. At L=6, c(L−3)=0 again coincides with c(3)=1. Hence L≥7, W=L+1≥8, 和 the accepted bound2W≤k+7 yields k≥9.

## Reuse 和 limits

Nine private generic helper declarations are copied byte-for-byte from the accepted TwoElevenThirteenAffineIncomingProfile source. Their declarations compile as part of the new module; no accepted supplier module is rebuilt or replayed. The accepted SevenSixEleven public obstruction is imported directly. Its already-received original object 有 a separate immutable custody lookup at abce2d09569cb622323877b474ff4a9c7e29649c; selected production intake is still pending.

The new finite equation check examines152 first-cell assignments 和76 second-cell assignments. Its unique solutions corroborate the new local equations, but are not Lean acceptance 和 do not establish an actual occurrence.

这 cover extends the reviewed141218→769 direction. It provides a compatible input to the existing16995 predecessor chain. No original196 Entry, unrestricted First228 witness, physical realization, global closure, or P196 resolution is claimed.
