# Fourth-five incoming arithmetic profiles

Status: complete Lean source; independent review and native compilation pending. P196 remains unresolved.

## Scope

The two public types are exactly the two pending incoming specifications saved at 4f94429712ba7b515d68425668f1192da5dd9a31. The first retains a single initial fourth carry a, the same seven fifth coordinates y0 through y6, and the same six cuts c0 through c5. The second retains the initial-nine branch of those same rows. Neither assumes saved-table membership or the separate future-support theorem.

## Shared terminal part of the incoming history

The actual cuts at rows4 and5 both equal1. The row4 nongrowth equation and row5 cut force y4>=14: y4=9 would emit0, while y4>=10 gives y5+19=2*y4+c4. For15<=y4<=18, the two nongrowth equations give
y6+57=4*y4+2*c4+c5.
For y4=14, the additional actual row5 cut instead implies y6<=2.

## Initial fourth2 or6

The row3 growth equation is y4=y3%10+8+(y3+c3)/10. Together with y4>=14 it allows y3 in[6,9] or y3>=15. The preceding row2 nongrowth equation, its actual cut1, and the first-growth upper bound y2<=14 eliminate the latter interval and force12<=y2<=14,6<=y3<=9.

The shifted first growth y2=(y1+a)%10+(4-a)+(y1+c1)/10 now forces y1=8, or a=0 and y1=9, or y1=17, or y1=18. The SAME initial cut (y0+c0)/10=a and initial nongrowth equation force exactly five correlated possibilities:
(a,y0,y1)=(0,4,8 or9),(0,8,17),(0,9,18),(1,14,8),(1,18,17).

For y1 in{8,17}, the equations give y2=12,y3=6,y4=14 and hence y6<=2. For y1=18 they give y2=13,y3 in[7,8],y4 in[15,16] and hence3<=y6<=10. The a=0,y0=4 branch retains its future support as a separate obligation.

## Initial fourth9

The first growth gives y2>=8. Its actual next cut is0, so y2<=9. If y2=9, the next nongrowth output is9 and the next growth is at most8, contradicting y4>=14. Thus y2=8. The first-growth equation then forces y1=9,c1=0; the SAME initial cut0 gives y0=4.

The row2 cut now bounds c2<=1 without a separate hypothesis. The next equations give y3=17+c2 and16<=y4<=17. The shared two-nongrowth identity yields7<=y6<=14.

## Proof organization and reuse

Twenty-two private helpers have at most five Nat parameters. Both public compositions contain zero omega calls. Quotient cases use explicit zero/one windows and Nat.mod_add_div. Three unchanged small helper bodies are reused with provenance in HELPER_REUSE.json; no new mathematical credit is claimed for those copies.

## Remaining physical obligations

Under exactly the original eight physical premises plus SAME row6 fourth5, derive the actual fourth traces and low-fourth inlets, then instantiate all35 or28 arguments with the same iterPairs rows and cuts. Combine with the separately saved future eleven-value support to obtain the26 necessary joint tuples. Initial2/6 uses row2..5 fourth13,8,15,12 and cut pattern B2=B4=B5=1; initial9 uses18,17,15,12 and B2=0,B4=B5=1. No new initial-fifth, width, terminal or independent-cut assumption is permitted. Full154 completeness is not yet established.
