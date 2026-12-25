# Original43 ten-five-six-one exclusion

Status: SOURCE_REVIEWED_UNCOMPILED_UNREPLAYED

Source: [Terminal43SixCut.lean.txt](Terminal43SixCut.lean.txt).
Endpoints: [REGISTRY.preview.json](REGISTRY.preview.json).
Independent root review: [REVIEW.json](REVIEW.json).

## Exact original-cap contract

For b=0,80,160 independently, write Qj=rows[b+j], Hj(k)=highCarry(b+j,Qj,k), and Lj(k)=lowCarry(b+j,Qj,k). Every row and carry below is actual.

The primary endpoint assumes original capsB, width>=6, Q43.take5=[11,12,10,5,6], H43(5)=1, Q46[3] in {4,13}, and Q46[4] in {2,11}, and derives False. The B14 endpoint obtains the width and46 restrictions from the same existing Q48.take5=[7,12,5,1,14] history. No additional45-fourth or HeadProfile premise is needed.

## Complete symbolic argument

1. Project the genuine42 edge at five cells with its actual H42(5). The accepted head4 and target [11,12,10,5,6] force source42 fifth3 or12.

2. Project that SAME42 edge at six cells. Target sixth is a low decimal digit plus the high contribution of source fifth3/12. The latter is at most4, so s=Q43[5]<=13. Put q=H43(6). The same43 carry recurrence gives (s+q)/10=1.

3. Actual43 five-prefix/inlet1 gives Q44.take5=[3,6,1,11,13]. Its six-cell projection gives u=s%10+(s+q)%10, where u=Q44[5]. Put d=H44(6), k=H44(5). The same44 recurrence is k=(u+d)/10.

4. Moving44 gives Q45.take4=[9,7,3,6]. Its six-cell projection crops to the actual target five-prefix and gives v=(u+1)%10+(13+k)%10, where v=Q45[4]. Put r=H45(5). The SAME45 edge has46 fourth 6+(6+(v+r)/10)%10. Its membership in {4,13} forces (v+r)/10=1. Its46 fifth is v%10+(v+r)%10 in {2,11}.

5. Those equations force s=13,q=1,u=7,k=0,v=11,r=0. The proof first separates u=9 from u<=7; the former conflicts with the actual45 inlet, while the latter leaves v9/10/11 and then only v11,r0.

6. Return to the SAME42 six-cell edge. Target sixth13 forces source42 fifth3, sixth9 and actual H42(6)=1. Its source prefix with the actual left inlet0 gives L42(6)=0. The existing stationary dual nine-tail theorem on the complete42 edge at depth6 now contradicts actual target H43(6)=1.

No deeper suffix is discarded. Width6 uses the genuine shared scalar endpoint through the stationary theorem. There is no common-scalar assumption across offsets and no freely selected depth5/depth6 bit.

## Dependencies and limits

The exact B14 history source is05201e2963fe6dd8a29ea6ee716d601f6783a7ac. The stationary theorem source is0364ed03dc367c9e412d96e45dea5b706295d650; its official replay status remains separate from this source review. PrefixWindowCaps supplies actual-prefix necessity, and JointPhysical supplies actual normalization carry definitions. Short structural helpers are credited copies from Terminal43FourCut, Terminal42FifthBounds, Terminal43NineCut and JointPhysical.

Root review b89b05ecf7966845ca0f12a596cb6592a19ce646 checks the symbolic arithmetic, original moving crop, same-row carry bindings and exact stationary depth6 API. No new generic nine-tail induction, census, compiler or official replay is performed. This excludes the stated A3 alternative, not the complete B14 family or P196. Frozen23 and later31 remain unchanged.
