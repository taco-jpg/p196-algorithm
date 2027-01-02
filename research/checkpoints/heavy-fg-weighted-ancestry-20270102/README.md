# Heavy FG source fibers: exact weighted transport across a prior width boundary

2027-01-02. Original decimal reverse-and-add; no infinite-orbit claim. This extends the exact FG target decoder at a53515c37639f57081e313bc89abeb10b6318568 by weighting actual source splits and constructing an entire prior-width family. It is distinct from uniform target-density or fixed-horizon counts. The local port equations and weighted recursion are separately Lean-checked; numeric realization and first hit are the paper argument below, not an imported original-semantics Lean endpoint.

## 1. Heavy target and one-predecessor transport

For k>=0 let Q_k be the folded ordinary profile [5,15,9^k], with no center (true even width L=2k+4). Every positive literal realization is nonpalindromic and has exactly the same numeric next. F emits profile [11,11,0^k], by flat ports 00 -> 01 -> 11 then matched11 through all 9s. These two rows are nonpalindromic (odd pair sum). The next literal step is
    121*(10^(L-2)+1),
a palindrome of width L+1, because its two three-digit 121 strings are disjoint (for L=4 they overlap: avoid k=0 in this formula's palindrome assertion unless checked separately; the remainder uses k>=1). For L>=6 the disjoint expression is exact. For L=4 the same polynomial gives 12221, also palindromic. Thus all Q_k first hit after FG. There are exactly 5*4*10^k=20*10^k realizations: each interior pair q has 10-|q-9| splits; the outer q=5 excludes high digit zero.

A Q_k realization cannot be a genuine G image. Its head5 forces the shorter source's outer raw sum14 (sum4 cannot grow), so its second folded coefficient is at most 9+5=14, not15. For an F image the inverse decoder forces source prefix [2,17], ports 00->01->11. The exact inverse nine-column table is
    00 -> 01, p4
    01 -> 01, p9   or 11, p14
    11 -> 10, p14
    10 -> 10, p9   or 00, p4.
The end must be diagonal. All accepted source words are realizable, and different paths give different literal F images (fixed-width numeric inverse uniquely recovers the source coefficient word). Hence, starting at diagonal state11, aggregate counts D,O of diagonal/opposite ports update (D,O)->(O,D+O), from (1,0). For k>=1 the number of literal Q_k realizations having ANY positive predecessor is F_{k-1}, with Fibonacci F0=0,F1=1. For k=0 it is 1. The fraction F_{k-1}/(20*10^k) is exponentially small.

That is not a contraction of ancestral literal mass. For a fixed prior profile, outer p2 gives 2 splits; p17 gives 2; p4 and p14 give 5 each; p9 gives 10. Therefore the weighted nine-column transfer, after factoring 5 at each column, is (D,O)->(O,D+2O). For k>=1 the exact number of ordinary same-width immediate predecessors of the whole heavy family is
    4*5^k*P_{k-1},
where Pell P0=0,P1=1,P_{j+2}=2P_{j+1}+P_j. All these roots are nonpalindromic (p17 odd), and genuinely first hit at age3, FFG. The number has exponential base 5(1+sqrt2)>10, eventually exceeding the number of all Q_k roots even though almost every Q_k literal is rootless. This count includes unrestricted even-width splits; no assertion that all these even-width predecessors are divisible11.

## 2. Explicit prior-width all-divisible11 family

The chronology before a Q_k row, if it exists, is forced F,F,G: the F predecessor has head2 and second17, impossible as a G image because its prior outer11 would give second<=11. The next F predecessor has head1 (cannot itself be a flat image); its source, if any, must be one digit shorter. We construct a weighted family through that actual boundary instead of inferring survival from the sparse image fraction.

For r>=0, set k=4r+5. Let T_j independently be A=[9,9,9,9] or B=[14,9,4,9]. Write U as the concatenation of these tiles. The source has ordinary pairs
    [10,7,9] ++ U ++ [14,9,4], center raw16 (digit8).
Its true odd width is 8r+13. Every literal split is positive and canonical: the outer sum10 has 9 splits, and none has leading zero. The ordinary raw7 in the prefix proves source nonpalindromic.
Define V by replacing each A with [9,9,9,9] and each B with [4,4,14,14]. Then exact complete folded steps are:
    G: [1,8,17] ++ V ++ [4,4,14,11], no center.
    F: [2,17,14] ++ 9^(4r) ++ [9,9,9,4], no center.
    F: [5,15] ++ 9^(4r+5), no center (Q_k).
    F: [11,11] ++ 0^(4r+5), no center.
    G: literal palindrome 121*(10^(8r+12)+1).
All first four output rows have width8r+14, last width8r+15. Each of the five preterminal rows contains an odd ordinary raw coefficient (respectively7,1,17,5,11), so none is itself palindromic.

For G, explicit port/delay triples (low, reflected high, delayed digit) enter A=(0,1,0) via [10,7,9]. The plain tile repeats A four times. The turn tile uses (1,0,4),(1,0,9),(0,1,5),A. The suffix [14,9,4] ends at (0,1,5), and actual center16 gives final carry1 and extra ordinary output11. Flat steps have exact port rows in Core.lean, with diagonal terminal after every flat. At the local level both ends satisfy ordinary carry equations; because the center closes and the initial low carry is0, the assembled full carry string is the unique real decimal carry string. Initial high1 for G and0 for F give the claimed physical widths (canonical leading digit remains nonzero). Thus the above symbolic rows describe the original numeric operation on EVERY admitted split, not an independent recurrence or formal padded word. The last G value follows by positional evaluation of the symmetric raw word: 11*(10^(L-1)+10^(L-2)+10+1)=121*(10^(L-2)+1), with L=8r+14>=14.

All source splits are divisible11: for odd source width, reflected digits occupy equal parity positions, hence the alternating digit sum mod11 equals the alternating raw-pair sum plus the middle contribution. Prefix contributes 10-7+9=12, each length4 tile contributes 0, suffix has opposite sign and contributes -(14-9+4)=-9, center index6+4r is even and digit8 contributes +8. Total11. No quotient padding or assumption on split choices.

The source tiles have exact weights:
    A: 10^4=10000; B: 5*10*5*10=2500.
The prefix has 9*8*10=720 choices; suffix5*10*5=250; center fixed. Distinct tile sequences give distinct raw words (first tile entry distinguishes9 from14), and distinct digit splits give distinct canonical integers at that true width. Summing independent choices, exactly
    180000*12500^r
literal divisible11 roots in this selected family first hit at age5. (This is a subfamily of the complete prior-width inverse set, not the entire set.) Every such source reaches the same Q_k folded profile, hence the same actual age4 and age5 integers. By contrast ALL Q_k realizations, including unrestricted even-width residues, have count 20*10^k=2000000*10000^r. The ratio of our single prior-width ancestral subfamily to that entire heavy literal family is
    0.09*(5/4)^r,
strictly greater than 1 for all r>=11. This holds even though actual predecessor images in the heavy family itself form an exponentially tiny fraction.

## 3. Count implication and verification scope

The width-preserving and first-prior-width transports demonstrate why a small fraction of reachable heavy literals, even with exact carry geometry and a divisible11 condition, is not enough to bound first-hit basin mass of a fixed finite seed ensemble. The same selected target receives exponentially many distinct actual bad ancestors. These are varying-width families and do not by themselves disprove an ancestry-dependent weighting, nor do they establish an all-time bound or Lychrel seed. Any global counting proof still needs a weight on propagated fixed-root labels which is dominated through the actual entire width transfer and has summable absorbing mass, not simply a bound on image realizations.

Core.lean exact source blob 5010295ad56334a0147a2bf837adb23abb856d38 uses Std only. Independent strict Lean 4.19.0 warnings-as-errors compilation and official lean4checker replay on exact blob 5010295ad56334a0147a2bf837adb23abb856d38 both exited 0; all 16 endpoints use only standard axioms (or none). It proves the local port walks, odd-center closure, count recurrence/aggregate, exact selected total split weight and > comparison, widths, tile injection, and alternating charge. The original-numeric transfer and literal first-hit claim are the explicit paper assembly above; no Lean theorem about the full original orbit is asserted here. Literal checker passed 189 selected tile/split cases only, and is corroboration, not an all-time scan.