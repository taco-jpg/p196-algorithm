# Initial fourth9 / initial fifth4 / row6 fourth6 obstruction

Status: complete Lean source; independent review and native acceptance pending.

The raw theorem retains all shared fifth/sixth values and cuts. The actual fourth trace for this branch has B2=1, B4=B5=0 and low-four carries1 at rows1..4. Here b3 is the actual fourth-column incoming carry, not the sixth-column cut c3; the latter is not needed. The physical adapter remains pending.

1. Row4 fifth is at least8. Its zero outgoing cut and row5's zero outgoing cut force row4 fifth9. Consequently row3 fifth belongs to {0,9,10}.
2. Initial fifth4 gives row1 fifth8+C0. If C0=0 then row1 fifth8 forces B1=0,row2 fifth17,row3 fifth15+C2, contradicting that support.
3. Therefore C0=1,row1 fifth9. The actual row2 carry cut forces B1=C1=C2=1 and row2 fifth9.
4. Initial sixth z0≤18 with (z0+E0)/10=C0=1 and actual nongrowing z1=z0%10+(z0+E0)%10 yields z1≤17.
5. The next actual growing equation reduces to z2=(z1+1)%10. C1=C2=1 forces z1≥9 and z2=9. For9≤z1≤17 this is impossible: the z1=9 boundary gives z2=0, and10≤z1≤17 gives z2≤8.

No row6 fifth hypothesis, terminal sixth bound, independent boundary selection, or new finite-search table is assumed. The old af24 result contains exactly tuple(9,4,6,9) for this initial branch, with14 old fifth records and0 sixth survivors; this was read from the existing result, not recomputed. The intended physical conclusion excludes the whole initial-fifth4/row6-fourth6 branch, and is stronger than a conditional row6-fifth exclusion. It does not decide original196 or assert orbit entry.
