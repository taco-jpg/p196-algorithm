# Three deeper000 ordinary controls

Status: complete Lean source and fully expanded imported audit; author source/API and static arithmetic checks passed. Not compiled. No new native result or P196 resolution is asserted.

## Exact statement

For each w : Fin 3, select the literal seed43970201,9936080,53598050 in that order. The first public endpoint gives one pair of functions d,W for the SAME thirteen ordinary states at times0 through12. It retains all thirteen literal integers and widths, canonical representations, all twelve actual recursive terminal carries, all nine head pairs at times0 through8, divisibility by11 and nonzero residue modulo3 through12, the unbounded shared-tail identity, final integer87508680578, its palindrome property and exclusion of every earlier time. The second endpoint gives the all-time residue equality orbit(seed w,t)%99=orbit(196,t+5)%99. Neither endpoint asserts integer membership in the196 orbit.

The three new arms are:
- 43970201: head(5,3), then(10,7), then(1,8); clocks010001001000.
- 9936080: head(9,17), then(10,7), then(1,8); clocks110001001000.
- 53598050: head(5,8), then(10,16), then(1,8); clocks010001001000.

## Boundary proof and exact shared tail

Only times0,1,2 are new literal orbit evaluations. Their little-endian digit rows, bounded digits, leading digits, represented values, widths, actual carries, heads, residues and nonpalindrome status are checked over finite domains. The largest new row has nine digits. Each time2 state has one additional directly checked reverse-add step to189928981.

The existing public prior000_then100_control supplies orbit(189860000,1)=189928981 by its Fin11 value table. This equality is projected from that theorem, never recomputed here. The general orbit_add identity yields, for every t>=3:

orbit(seed w,t)
=orbit(orbit(seed w,3),t-3)
=orbit(orbit(189860000,1),t-3)
=orbit(189860000,t-2).

The only index equations are3+(t-3)=t and1+(t-3)=t-2, both under t>=3. The time2 row is deliberately NOT identified with the old time0 row. The stronger public tail clause is orbit(seed w,k+3)=orbit(189860000,k+1) for every k.

## SAME canonical rows and carry reuse

Obtain the existential old D,K once from prior000_then100_control. Define d(t) to be the new initial digits if t<3 and D(t-2) otherwise; define W analogously. These exact functions occur in every canonical, carry and head assertion.

For t<13 in the tail, the old index t-2 is below11; for the twelve carries it is below10; for the nine head pairs it is below7. The old canonical, carry, head and arithmetic fields apply directly. Four finite table lemmas only compare copied literal table entries under this index shift. They do not evaluate any old orbit, carry or palindrome.

At time12 the tail index is10. Both the literal final integer and palindrome proof are consumed from the existing old result. For every t<12, the three initial cases use new finite nonpalindrome checks; the tail uses the old exclusion at t-2<10. This retains first-hit timing exactly.

## All-time residue phase

For t>=3, use the identical shared tail and prior000_all_time_mod99_shadow(t-2). The arithmetic identity(t-2)+7=t+5 transports the old phase7 to phase5. For t<3, only the three boundary values and196 times5,6,7 are evaluated. There is no new induction, CRT argument, TemporalResidues reproof or extra import.

## Remaining verification obligations

Both complete public types must be checked by the imported audit; exact fully qualified axiom queries are present in the source and audit. Native compilation, official same-object replay and axiom audit have not run. Original8038 control4 has a successful original CI run but its authentic receipt intake remains pending. This consumer stays excluded until that original dependency is accepted and the separate new verification gates pass. No current native cohort or active source is changed.

The original arithmetic producer/data are4bd9ca7bb27c11f49dd93f7465247474b14909f9, research/checkpoints/serotine95-deeper000-two-incoming-controls. No seed search or old-tail proof has been repeated.
