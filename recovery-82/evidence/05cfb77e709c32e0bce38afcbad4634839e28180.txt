# A 21-clock truncated double-birth with genuine center and an unequal-age common row

This is a new **finite earlier source**, not a decimal Lychrel witness or a recursive cover.

Use the original FoldedTransducer/CompleteStep definitions. Let \(A(u,v,w,z,k)\) denote the established P53InteriorContactAliasShape.shape target: its ordinary caps have lengths 52,52,109,52,52 and five intervening/terminal stocks have lengths \(28+u,\ 24+v,\ 25+w,\ 25+z,\ 27+k\), respectively raw \(9,18,0,9,18\), with actual odd doubled center 18.

## Construction

From the exact ThirteenClockEightStockBirth phase0 prefix through ordinary cut340, insert \(20+u\) columns at old cut53, \(19+v\) at cut110, delete one old column at cut170, insert \(20+w\) at cut225 and \(19+z\) at cut285. All are genuine pump loops of the old certificate; the deleted column is also a true raw9 full-port loop at every old phase. End the resulting source with raw \(9^{25+k}\,[14]\) and true doubled center2.

The important terminal patch is not arbitrary padding. At old cut340, the first four physical clocks GFFF have full ports (low, reflected high, pending G delay) \((0,1,0),(1,0),(0,1),(0,0)\). A 9 cell is a synchronized self-loop emitting \(9,9,9,18\). The final source ordinary14 and odd center2 produce the following literal terminal fragments:

| age | ordinary tail cap | true doubled center |
|---|---|---|
|0|14|2|
|1|4,7|even|
|2|9,14|even|
|3|9,9|even|
|4|18,18|even|

The G newborn pair is 7, followed by actual F emissions 14,9,18; all terminal equations are physical. From age4, the matched11 pure18 tail closes the true center for the remaining clocks. The complete calendar is '100010001000100010001' (1 means G). The two-module phase8 shape coincides with \(A(u,v,w,z,k)\). Removing the one old middle nine loop is essential: it leaves the internal middle-nine length 1 at age13 and 5 at age21, exactly the depleted-contact guard between the 52-column reflected caps inside its length109 cap.

The exact source base width is 887, target width893. For arbitrary extras the widths are increased by \(2(u+v+w+z+k)\). The five new pump cuts [63,140,274,352,430] have identical incoming and outgoing full physical states at all 21 actual clocks. Every fixed head prefix has an odd ordinary reflected sum, guaranteeing nonpalindromicity at every clock. Thus for every actual target realization \(m\), an actual positive source \(n\) realizes this earlier word, \(f^{22}(n)=f(m)\), and a finite FirstHit \(j\) of \(m\) transfers to exact FirstHit \(j+21\) of \(n\).

## Relation to the older interior-contact alias

The older P53InteriorContactAlias source has one digit larger width (base888), with 18 actual clocks to the same target. These are distinct paths: the new path's age3 differs from the old source at 205 raw positions in the base example (first mismatch ordinary index122). Their folded words first agree at new age13 / old age10 in the base replay. More strongly, this row equality extends to all five extras: both unpumped rows are literally equal, share odd center18, identical fixed caps of lengths53,53,107,53,53, and stocks \(9^{24+u},18^{26+v},0^{27+w},9^{21+z},18^{28+k}\). The two pump cut lists [63,140,274,352,430] and [63,141,275,352,429] select positions in the same homogeneous runs. Replicating a digit at either of these positions gives the identical word for every extra length.

This establishes a genuine second unequal-age earlier source, but **not** a recursive component spanning unbounded widths. In particular the earlier width difference cannot be repeatedly used without a new return/role regeneration.

## Reproducibility

The Lean file P53TruncatedDoubleBirth.lean (immutable source blob 657b0efb2a4381568a4b5dd437eead4af967925d) independently passed strict Lean 4.19.0 with warnings-as-errors and the official kernel checker (exit 0). All six printed theorem endpoints use only standard axioms; authentic_prefix is axiom-free. The early row identity above is additionally a direct finite word comparison plus homogeneous-run replication argument (not a separate Lean endpoint in this source). The standalone literal checker validates 105 full-port pump loops and 60 parameter cases, 1260 new source clocks, 1080 old source clocks, 1230462 new source carry columns, and all60 early row equalities. No finite simulation is used in place of the all-parameter physical Lean certificate.