# Original A1 paired eighth histories

Status: complete Lean source; independent review pending; uncompiled 和 unreplayed.

## Exact public premises

Both endpoints use only the original caps, an independent offset b in {0,80,160}, original31.take5=[8,10,10,9,13], original27.take5=[14,13,6,4,6] 和 original25.take5=[8,12,10,1,1]. All Qs below are those same original rows. Hs(k) denotes their actual highCarry at depth k. No inlet is supplied as a new premise.

The first endpoint derives width>=9 和 seven correlated tuples (Q23[7],H23(8),Q24[7],Q25[6]):

| Q23[7] | H23(8) | Q24[7] | Q25[6] | Additional actual carry |
|---|---|---|---|---|
| 4 | 1 | 10 | 0 | unspecified |
| 5 | 0 | 11 | 1 | unspecified |
| 5 | 1 | 12 | 2 | unspecified |
| 6 | 1 | 14 | 4 | H25(7)=1 |
| 7 | 0 | 15 | 5 | unspecified |
| 7 | 1 | 16 | 6 | unspecified |
| 8 | 0 | 17 | 7 | H25(7)=0 |

The second endpoint returns the same seven tuples together with six correlated tuples (Q21[7],H21(8),Q22[7],Q23[7]):

| Q21[7] | H21(8) | Q22[7] | Q23[7] | Additional actual carry |
|---|---|---|---|---|
| 9 | 1 | 9 | 4 | H22(8)=1 |
| 10 | 0 | 0 | 4 | unspecified |
| 10 | 1 | 1 | 5 | unspecified |
| 11 | 0 | 2 | 6 | unspecified |
| 11 | 1 | 3 | 7 | unspecified |
| 12 | 0 | 4 | 8 | unspecified |

The two groups share the same Q23[7]; they are not independent row choices.

## Original23 through29 forward restriction

The reviewed d8b345 unique-history API fixes original23.take7=[16,11,8,10,9,10,9], H23(7)=0, original24.take7=[14,3,18,1,0,1,9], H24(7)=1, original25 sixth11/H25(6)=0 和 original27 sixth5/H27(6)=0. Original25 depth6 gives original26.take6=[17,5,1,3,3,2]. Original27 depth6 gives original28.take6=[9,7,13,8,12,10]. These prefixes are computed from their actual partial edges.

Write W=Q27[6], Z=Q28[6], F=Q29[5], R=Q26[6], G=Q25[6], U=Q24[7], X=Q23[7]. The same-row depth7 equations are

- Z=W%10+(W+H27(7))%10;
- F=(Z+1)%10+(10+(Z+H28(7))/10)%10;
- W=R%10+(2+(R+H26(7))/10)%10;
- R=(G+1)%10+(G+H25(7))%10.

The exact current b711 earlier-history API gives H29(5)=0 by projection result.2.2.2.2; therefore F<=9. H27(6)=0 gives W<=9. Its valid crossing W=9/H27(7)=0 would give Z=18 和 F=10, so W<=8. The next original26 equation gives R<=6 or 10<=R<=15. Together with H25(6)=0, the original25 equation gives G<=7, G!=3, G=4 implies H25(7)=1 和 G=7 implies H25(7)=0. The G=9/H25(7)=0 crossing is retained until its output R=9 is excluded.

At original24 depth8, the moving last-coordinate equation is U%10+(9+(U+H24(8))/10)%10=G. Actual H24(7)=1 gives U=G+10. At original23 depth8, the stationary equation is (X+1)%10+(X+H23(8))%10=U. Actual H23(7)=0 then yields the seven listed profiles. Source23 coefficient9 is treated explicitly before the bound X<=8 is obtained.

The same argument already supplies width>=8. At width8 the original23/24 scalar-tail pairs at the three independent offsets are (4,8),(16,14),(10,2). None satisfies 4<=X<=8 和 U>=10. Hence width>=9 is derived internally. No ninth-coordinate width premise is added.

## Original20 through23 earlier restriction

The reviewed 85c545 unique-prior API gives original21.take7=[9,5,13,6,7,7,6], H21(7)=1 和 original22.take7=[18,11,6,13,14,14,13]. The accepted original20 profile gives head12, second15, third9 和 H20(3)=0. Actual moving20 crops at depths4 through8 force

original20.take8=[12,15,9,3,q,r,z,u],

with q in {3,12}, r in {4,13}, z in {3,12}, u in {3,12}. The actual depth9 last output to original21 is

(v+u/10)%10+(u+(v+H20(9))/10)%10=Q21[7].

Its first summand is at most9; the second is at most4. Thus Q21[7]<=13. The normalized low-carry quotients are proved separately for each retained domain; no correlation between q/r/z/u is guessed.

Put T=Q21[7], Y=Q22[7]. The actual original21 and22 depth8 equations are

- Y=T%10+(T+H21(8))%10;
- X=(Y+1)%10+(13+(Y+H22(8))/10)%10.

The actual recurrence H21(7)=1, the bound T<=13 和 4<=X<=8 give the six earlier profiles. The valid T=9/H21(8)=1 crossing is retained: Y=9 then requires H22(8)=1 和 X=4. The other five profiles leave H22(8) unspecified.

## Source identity 和 verification limits

The source contains twelve complete copied declarations, eight new scalar lemmas, one new private actual-row adapter 和 two public actual-row adapters. Eleven copies come from 85c545; stationary_output comes from d8b345. The helper identity file binds every complete body 和 all eight direct imports.

Four base foundations 和 the accepted Light6 Terminal20To22Profile are direct accepted imports. The two A1 research APIs remain source-reviewed, uncompiled 和 unreplayed. The current repaired b711 source has an authenticated actual compiled object from run51777016586, but remains unreplayed 和 canonically unaccepted. This packet does not change those statuses.

No compiler, replay, axiom audit, solver, census, archive operation, cache or ledger write, or ref mutation was performed. The result is a necessary correlated history, not a full A1 exclusion.
