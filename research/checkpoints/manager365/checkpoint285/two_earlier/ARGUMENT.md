# Further actual ancestry of the surviving 12/1/17 row

Status: SOURCE_ONLY_UNCOMPILED. Neither this source nor its imported audits has been run through Lean. The original two head13 modes 和 global k2 alternatives remain.

## Exact result

For a canonical actual row at time tau>=105 with paired prefix[12,1,17], its SAME predecessor is nongrowing, has paired prefix[6,0,18], low carries[0,0,0,1] 和 reflected carries[0,0,1,1]. Its SAME predecessor, one time earlier, is also nongrowing with paired prefix[3,0,9], low/reflected carries all zero through cut3.

The original FwdW3 tree contains both words. The two exact reads returned Some0 at codes9043 和7951. The full original paths, reader bytes, source identities 和 prior symbolic derivations are preserved. This is a complete singleton case set for each of these two specific incoming maps. It is not a proof that the pair of words is a closed predecessor family, not a proven cycle, 和 not actual occurrence.

## First incoming map

Write q_i for the paired coefficients of the predecessor, c_i=carry q i, 和 b_i=carry q(K-i). Canonicality gives q_i<=18; the SAME physical map bounds all carries by1.

In the nongrowing mode, c0=b0=0. The actual equations are:
- 12+10*c1=2*q0+b1;
- 1+10*(c2+b1)=2*q1+c1+b2;
- 17+10*(c3+b2)=2*q2+c2+b3.

The actual low/reflected divisions are retained at each cell. The first equation together with b0=(q0+b1)/10 yields q0=6,c1=b1=0. The second yields q1=c2=0,b2=1. The third becomes27+10*c3=2*q2+b3. Since c3=q2/10, q2<=18 和 b3<=1, it yields q2=18,c3=b3=1.

The growing mode has outer equation12+10*c1=q0+1. If c1=0, q0=11 contradicts c1=q0/10. If c1=1, q0=21 contradicts q0<=18. No lookup is used to eliminate that mode.

## Second bounded map

For output[6,0,18], the nongrowing equations force input[3,0,9] with all six low/reflected cuts zero. In a growing map the outer equation forces q0=15,c1=1. Its next output column0 requires10*(c2+1)=q1+16+b1. This forces c2=1 and q1+b1=4, contradicting c2=(q1+1)/10. The formal source treats this as a separate small arithmetic obligation.

No third preimage classifier or lookup was added. Root's possible further309/1109 observations remain unverified and outside this packet.

## Useful allocation restriction

The retained digits are stronger than an uncorrelated list of paired prefixes. The original12/1/17 canonical row must have low digits6,0,8 和 reflected outer digits6,1,9. Its6/0/18 predecessor must have low digits3,0,9 和 reflected outer digits3,0,9. These statements follow from output_i=(q_i+c_i)%10 using the exact current carry bits and pair symmetry.

All previously fixed12/1/17 carry ports are retained through Surviving349, including its unresolved actual inner reflected bit. No new free bit or independent word is introduced.

## Original seven-input attachment

The complete previous first_hit_two_source_349 result is returned first. Inside its existing k=2/head13/SAME-oldest conditional, Actual349FurtherAncestry extends the complete old Actual349Ancestry record. The old actual12/1/17 witness is destructured once and returned unchanged with its new ancestors.

At original time t>=110, the successive clocks are t-4, t-5, t-6, t-7. Their lower bounds are106,105,104,103. Thus the original FwdW3 time100 requirement holds at both new earlier rows. Room is derived from accepted actual width bounds and SAME canonical length uniqueness. No additional caller prefix, membership, age or first-hit assumption is added.

## Scope and next obligation

The added ancestry does not eliminate12/1/17: both forced predecessor words survive the stored table. It therefore does not eliminate original head13, either of its two original modes, or global k2. The bounded source work stops here. A discriminating condition must now use the complete existing SourceGuard at the next unused physical column, preserving these exact allocation/carry constraints; this packet contains no such next-column result.

The new full audits bind all eight predicate bodies by Iff.rfl, all eighteen complete public types and all eighteen axiom queries. Their total is18 examples/91 explicit arguments. The35 executed checks are text/identity checks. No parser, Lean, checker, host, native or accepted-provider replay was run.
