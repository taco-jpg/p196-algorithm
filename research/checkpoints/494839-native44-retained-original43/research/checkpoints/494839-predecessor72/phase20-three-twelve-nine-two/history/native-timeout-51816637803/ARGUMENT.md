# Original20 [12,15,9,3,12,9,2] obstruction

Status: complete Lean source; independent full source review pending; uncompiled 和 unreplayed.

## Exact public scope

The endpoint takes only width, the original rows, capsB width rows=true, an independent b=0/80/160, 和 excludes (rows.getD (b+20) []).take7=[12,15,9,3,12,9,2]. Every Q_s below means that same original row at b+s. H_s(k) is its actual highCarry at k. No auxiliary predecessor can replace an original row.

The asserted seven-prefix itself implies width>=7 using the accepted original row length. Accepted WidthSix is used by the reused shallower core. Width8 is derived later from the surviving actual19 tail. Six direct imports are accepted foundations; copied proofs from research sources are included in full, with exact declaration credits.

## Original16–19 core

The complete core is adapted from source13994b402cd99f10d882cba43251ee1dea61cfe5 through its thirdhistories result. It consumes only Q20.take3=[12,15,9]. The old fourth13/fifth4 continuation is not used.

Original19 inversion fixes second19=7, H19(2)=1, third19=9/14 和 H19(3)=1. Original18/17/16 inversions retain actual16 second2/11 和 third5/14. The old original16 regular-nine witness excludes only original17third4: source16 depth4 has ninth coefficient, L16(4)=1, H16(4)=0, 和 actual target H17(3)=0. This is the accepted moving-tail theorem at even moving16; no odd stationary-tail theorem is invoked.

The surviving paired prefixes are:

| Q19.take3 | Q18.take3 | Q17.take3 | H17(3) |
|---|---|---|---|
| [6,7,9] | [1,15,12] | [10,7,6] | 0 |
| [6,7,14] | [1,15,17] | [10,7,8] | 1 |

In the second case the same original16 depth4 equation also forces fourth16=3/12.

## The target20 seven-prefix gives three original19 histories

At successive depths4,5,6,7 the stationary original19 equations retain their actual inlets independently. H19(3)=1 forces fourth19=11. Its actual H19(4) is1 for third19=9 和0 for third19=14. The target20 fifth12 then forces fifth19=15 or5 respectively, with H19(5)=1.

The target20 sixth9 和 seventh2 leave exactly:

| Q19.take7 | H19(6) | H19(7) |
|---|---|---|
| [6,7,9,11,15,14,0] | 0 | 1 |
| [6,7,14,11,5,9,11] | 1 | 0 |
| [6,7,14,11,5,14,10] | 1 | 1 |

In particular the valid ninth crossing at original19 sixth9/H19(6)=1 is retained.

## Original18 eliminates two histories

For the first history, original18 starts [1,15,12]. The target19 fourth11, fifth15, sixth14 force fourth18=8/17, fifth18=7/16 和 sixth18=7/16. The next high summand is at least6, contradicting actual19 seventh0.

For either high-third history, original18 starts [1,15,17]. Target19 fourth11 和 fifth5 force fourth18=3/12 和 fifth18=2/11. Its next output is at most12, excluding actual19 sixth14. The remaining target19 sixth9 和 seventh11 force sixth18=7/16 和 seventh18=4/13.

Thus Q19.take7=[6,7,14,11,5,9,11] 和 Q18.take7=[1,15,17,R,S,F,Z], where R=3/12, S=2/11, F=7/16, Z=4/13. These are domains on the same original18 row; no independent choices replace its coordinates.

## Internal width8

If width=7, the actual19 seventh11 would be its accepted scalar tail. At the independent offsets b=0/80/160, scalar(b+19) is16/10/4, each different from11. Together with width>=7 this gives width>=8. No scalar inward carry is selected.

## Original17 和 original16 contradict the survivor

The high core gives Q17.take3=[10,7,8], H17(3)=1. Actual17 inversion at depth4 first permits fourth17=11/H17(4)=1 or16/H17(4)=0. The same original16 fourth3/12 bounds the next output by13, so fourth17=11, H17(4)=1 和 fourth18=3.

The original16 depth5 equation now forces fifth16=8/17. Actual17 depth5 permits fifth17=10/H17(5)=1 or15/H17(5)=0.

If fifth17=10, the same original16 sixth is2/11, bounding its next output by12. But actual17 depth6 forces sixth17=13/17. This arm is impossible.

Therefore fifth17=15 和 H17(5)=0. The same original16 sixth is7/16, so its next output is at least6. Actual17 depth6 permits sixth17=3/H17(6)=0 or7/H17(6)=1; hence sixth17=7 和 H17(6)=1. Original17 depth7 then forces seventh17=12/16.

Meanwhile the original16 depth7 equation with source sixth7/16 和 target sixth17=7 permits:
- source16 seventh0; or
- source16 sixth16, seventh9, H16(7)=1.

The source16 seventh0 arm leaves H16(7) unspecified. At depth8 its high summand is H16(7)<=1, so the next output is at most10. In the seventh9 arm H16(7)=1 gives (9+1)%10=0, so the output is at most9. Both contradict the same actual17 seventh12/16.

The source16 depth8 recurrence H16(7)=(eighth16+H16(8))/10 is used explicitly. It does not identify H16(6), H16(7) 和 H16(8).

## Low-carry normalization

Each long raw expression is first obtained from an exact original partialEdgeB crop. Only then is (d+L)/10=d/10 applied for d%10<=8 和 L<=1. The ninth coefficient is excluded from this normalization: its actual crossing is retained in the final source16 alternative. The exact prefix equations preserve the source16 depth8→target17 depth7 offset.

## Provenance 和 verification

Source 914e7feb1dfbd8fccd96cd7f9fb43a2d5b275f95, 64136 bytes, SHA256 3ef27aa0508ee06ef564a8c8d6fd5ce7e774a58a043b3c0798363f24a78e236f.
There are56 complete declarations:22 exact helper copies,28 scalar lemmas,5 private original-row adapters 和1 public endpoint. The core is explicitly an adapted proof, not recorded as an exact whole-declaration copy.

Corrected working argument b5dbf0d21349d2dfecd1dc71a22b514acf7042a9 is preserved. Historical86c76dd9eef30d67544c082745bda171e9960bf1 is retained only as history; its erroneous fixed H16(7)=0 wording in the seventh0 arm is not used.

No Lean/compiler/checker/replay/census/solver was executed. No archive, installed cache, live ledger, ref, active native cohort or gate configuration was changed. This generic cut does not by itself assert a whole-A1 or whole-construction exclusion.
