# SAME G10: four bad fifth-column values

Status: SOURCE_ONLY_UNCOMPILED. No Lean parser, compiler, official replay, or native audit was invoked by this author.

## Exact scope

The raw theorem uses one original admissible folded row G of width N≥5, G2=9 and G3=10, its genuine growing next row E of width N+1, then two genuine flat rows B and D of width N+1. The existing final-column hypothesis is D4≤9. It excludes G4∈{2,7,11,16}.

The actual theorem has exactly the preceding original23 hypotheses. It retains the entire result of actual196000_terminal100_ten_three_excluded as its first conjunct. Its new conditional conclusion preserves the SAME ordinary/reflected prefix ports and the four exclusions. D4≤9 is taken from the existing genuine-global result; it is not a new input.

## Prefix ports

Every carry used below is the actual carry of its stated row. From G3=10 and binary carries, ordinaryG4=1 and reflectedG3=1. G2=9 with reflectedG3=1 makes the growing delay at index3 zero. Thus E3=ordinaryG3≤1.

The next ordinary E carry is zero because E3≤1 and ordinaryE3≤1. Flat E→B gives
B3=(E3+ordinaryE3)%10+(E3+reflectedE4)%10≤4.
Together with ordinaryB3≤1, this gives ordinaryB4=0. These five facts are retained together in TenOrdinaryFourth.

## Original index4 balance

Put x=G4, a=carryG(N−4), and b=carryG(N−5). The actual reverse equation is
a=(x+b)/10,
and the original growing balance is
E4+10*((x+1)/10+1)=x+11+a.

For x=2 or7, the reverse equation gives a=0. For x=11 or16, it gives a=1. The same balance therefore gives E4=3 or8 respectively.

OrdinaryE4=ordinaryB4=0 makes the two following flat equations exactly
B4+10*(E4/10+(E4+carryE(N−4))/10)=2*E4+carryE(N−4),
D4+10*(B4/10+(B4+carryB(N−4))/10)=2*B4+carryB(N−4).

The existing public TerminalElevenNineThirdScalar.two_flat_bad_values applies directly to E4∈{3,8}, with the SAME inner carries. It gives D4≥12, contradicting the original low bound.

## Actual transport

The retained parent supplies W=L,5≤L,Z=W+1, and the complete original iterPairs3 map from canonical G to canonical D. The existing later-nongrowth flags supply the two flat modes. The proof normalizes this exact iterPairs3 to the same raw D and transports only coordinate4. No earlier witness is replaced, no head or clock is shifted, and no D5 or later low-coordinate premise is introduced.

## Verification boundaries

Author First c8df6bbb87739d44dc68693deaa642d86f9dd5f6 passes 28/28 exact source/API and full-contract comparisons. Those checks are not Lean acceptance. All four complete imported audit types are expanded, including the entire inherited actual contract. The source uses the existing generic bad-value theorem rather than duplicating its proof.

All new sources and their pending parent dependencies still require Root-owned native admission. No source timeout or performance cause is inferred. P196 remains open.
