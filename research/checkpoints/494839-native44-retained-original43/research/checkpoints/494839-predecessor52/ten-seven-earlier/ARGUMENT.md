# Original43 ten-seven: exact same-row earlier history

Status: SOURCE COMPLETE; independent review and canonical verification pending.

## Statement and physical observations

The public endpoint is `W20ScalarT240.Terminal43TenSevenEarlier.caps_phase43_ten_seven_earlier_history`. Its only substantive premises are the original `capsB width rows=true`, an independent offset `b∈{0,80,160}`, and the actual five-prefix `Q43.take5=[11,10,7,3,10]`, where `Qj=rows[b+j]`.

The conclusion is `Q41.take5=[2,7,10,10,13]`, actual `H41(5)=1`, `Q42.take5=[4,15,1,2,8]`, and `Q40.take6=[2,0,7,p,q,f]` for `p∈{3,12}`, `q∈{7,16}`, `f∈{6,15}`.

The accepted width-six consumer supplies the width needed for every coefficient. Original head APIs identify the three heads40/41/42 as2/2/4. The original moving40 edge is projected at depths3,4,5,6; its target loses exactly one cell. The original stationary41 and42 edges are projected at depths2 through5 as needed. Every `Hj(k)` denotes `highCarry(b+j,Qj,k)` of that actual complete row. No carry is chosen independently and no period of the scalar carry is assumed.

## Initial classification

The42 prefix equations toward actual43 first three cells give source second42=6 or15 and third42=1 or10. The41 second equation gives second41=3 or7. The moving40 first equations force second40=0; `Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven` then bounds third40 by7, leaving third40 equal to the same second41.

The source keeps all alternatives until a contradiction follows from another coordinate of these same edges. No finite-table constructor or prefix census is used.

## The second42=6 alternatives

Here second41=3 and third40=3. The41 third is0 or5. Third0 is impossible because the moving40 edge gives target third at least3.

For third41=5, the preceding40 fourth is2 or11. The42 fourth is2 or11. The consistent fourth configurations are fourth41=1 with its actual depth-four inlet0 and fourth42=2, or fourth41=5 with inlet1 and fourth42=11.

In the fourth41=1 case, the original five-cell40 inverse fixes fourth40=11, fifth40=9, and `H40(5)=0`. The42 fifth equation forces fifth42 to8 or17. The41 fifth equation from prefix `[2,3,5,1,w]` toward that actual42 prefix gives `w≤8`. The same six-cell40 edge has source `[2,0,3,11,9,f]`; target fourth1 forces `(f+H40(6))/10=0`. Its fifth equation is then `w=(f+1)%10+9`, so `w≥9`. This is the contradiction; no new tail induction is needed.

In the fourth41=5 case, the moving40 inverse restricts fifth40 to3 or12. Its actual six-cell observation gives fifth41 at most13. The shared stationary41/42 fifth relation toward actual43 fifth10 instead requires fifth41 at least14. This discards the alternative.

## The second42=15 alternatives

Here second41=7 and third40=7. Third41 is10 or15.

If third41=15, the source40 fourth is8 or17 and the42 fourth is2 or11. The stationary41 fourth alternatives give fourth41=0 or5. The moving40 fourth lower bound is7, contradicting both possibilities.

For third41=10, the source40 fourth is3 or12. The stationary41 fourth gives fourth41=10 or15; the moving40 fourth upper bound13 removes15. Therefore fourth41=10 and fourth42=2.

The same moving40 fifth inverse gives fifth40=7 or16. The42 fifth lies in8 or17. The remaining41 fifth relation has exactly the alternatives
`(fifth41,H41(5),fifth42)=(13,1,8)` or `(18,0,17)`.
The moving40 fifth is at most17, so the latter is impossible. Thus the actual41 and42 five-prefixes and actual `H41(5)=1` are fixed. The actual40 six-cell equation now restricts sixth40 to6 or15. Structural take/getD reconstruction produces the public prefixes without replacing actual rows.

## Preservation and dependency status

Root's complete original private inverse block from partial v3 `22d77e13068d712535b583a523f920d8eb817729` is retained byte-for-byte. Partial v2 `5250bc49fe1ba5ce59fc7aa63a59229610509b23` and v3 are preserved as sibling source files. Eight private list, physical-bound and initial-second helpers are copied verbatim with attribution from `Terminal43TenSixHistory`, blob `04e5a29192ce43fa3f160a1ec39bb6e4cb4ef3c0`; no acceptance is inherited from that source.

The only new symbolic arithmetic helpers close the fourth41=1 branch through the actual fifth upper/lower contradiction. Two new list-reconstruction helpers and the public adapter compose the original observations. Static checks report39 declarations, one public endpoint, unchanged original inverse body, and unchanged eight credited helper bodies. They are not compiler or kernel evidence.

The direct `Terminal40ZeroThird` dependency is independently source reviewed and remains canonical-pending. The remaining original projection/head/physical dependencies and WidthSix are established foundations. Exact identities and the accepted WidthSix receipt are in the manifest. This package changes no fixed cohort, branch, ledger or compiler artifact, and makes no whole-D or global P196 claim.
