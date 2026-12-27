# OneNineEleven incoming profile: independent source/API review

The source pair `6e377f4476cbc751bf32c2a07d5cf69e35690640` passes qualified source/API review, with native execution and Lean parsing still pending. The corrected author documents are `3e175851292cf8707b6496d76c6594ef655027a8` and the corrected final is `a0725dee624a0544d1142e2fa0b8414b37ed7ea0`.

For the supplied positive-time canonical actual row with prefix `[1,9,11]` and width at least four, the public theorem derives `W >= 6`. It returns one SAME growing predecessor at time `k-1`, with width `L >= 5` and `L+1=W`, prefix `[10,8+9u,3+9v]`, low cuts `[0,1,u,v]` and reflected cuts `[1,u,v,t]`. Its complete canonical, admissibility, width and all-column join fields remain explicit. At width five it retains `v=1` and `t=u`; at width six it retains `t=v`.

## Mathematical and interface findings

### M01 — Exact positive-time caller

The public theorem has nine explicit caller arguments k,W,d,hk,hcanon,hW,h0,h1,h2. It assumes only a supplied canonical actual row at positive time, width at least four and prefix [1,9,11]; it assumes no occurrence, fourth column, First228 or separate history.

### M02 — Current width-four case

At W=4, canonical column sums at positions one and two are reflected equal, contradicting the supplied values 9 and 11. The proof establishes W>=5 before using the accepted actual-predecessor helper whose width premise is five.

### M03 — One canonical predecessor and full join

The accepted actual-predecessor helper constructs one canonical r at orbit196(k-1), with its own width L, admissibility, L>=4, exact nextWidth=W and every output-column equality for i<W. Subsequent equations are obtained from this same witness.

### M04 — Nongrowth excluded from positive outer column

The nongrowing outer-one obstruction retains canonical admissibility's positive first column and the reflected carry quotient. These imply that a nongrowing emitted outer sum cannot be one. The proof exhausts carry L=0 or 1 through carry_bounded; no actual growth mode is omitted.

### M05 — Growing head and first low cut

The exact outer overflow equation gives p0=10 and low carry1=1. The three reflected cuts u,v,t remain bounded bits of the same predecessor; none is silently set to zero.

### M06 — Accepted second-column cases applied directly

The second growing emission simplifies to (p1+1)%10+u=9 while the reflected quotient retains v. The literal accepted nine_second_cases supplies p1=8 or17 and the correlated u=0 or1. This is rewritten as p1=8+9u and low carry2=u without a fresh scalar census.

### M07 — New third scalar retains quotient correlation

The new scalar receives y<=18, u/v/t bit bounds, v=(y+t)/10 and (y+u)%10+(8+9u+v)%10=11. Splitting only the two bits u and v gives y=3+9v. In the v=1 cases the quotient excludes the small remainder representative, retaining the decimal wrap. This is source reasoning; the saved author diagnostic is not rerun.

### M08 — Low and reflected third cuts

The same y=3+9v and low carry2=u give low carry3=v. The reflected arrays remain [1,u,v,t], with both reflected quotient equations preserved in the proof. The conclusion does not invent a universal constraint on t.

### M09 — Predecessor width-four case

For L=4 the predecessor reflection would require 8+9u=3+9v, impossible for the retained bits. Thus L>=5, and actual growth L+1=W gives W>=6. The public theorem retains L and the exact width equation.

### M10 — Width-five and width-six overlaps

At L=5, the central third sum 3+9v must be even, forcing v=1. The SAME carry index L-3=2 gives t=u. At L=6 the SAME index L-3=3 gives t=v. Both implications are retained and L=5 remains available.

### M11 — Complete existential conclusion

The final conjunction returns bounded u,v,t, the same canonical predecessor, admissibility, width bounds and equations, growing carry, all-column join, full three-column prefix and both four-cut arrays, followed by the two exact overlap implications.

### M12 — Literal imported audit scope

The current audit explicitly opens DecimalDigits, FoldedDecimal and Lychrel196 before the complete imported example and axiom request. Its raw public type and all nine callers match the source; strict autoImplicit=false and Elab.async=false are explicit. This remains static source/API inspection, not Lean parsing.

### M13 — Native and provenance boundary

Root authors the new profile and new third scalar. The review independently inspects the actual proof and full API while reusing seven exact accepted private helpers and saved acceptance evidence. Current candidate native acceptance, portable object custody and any global P196 conclusion remain unclaimed.

### M14 — Actual saved receipt origin corrected

The initial author packet mislabeled the saved native receipt origin as aa4818, which is the accepted source/run head. Independent complete Git-tree inspection showed that head lacks run-51973942418-1; the same complete receipt is actually stored at4078 with an identical hash. Root corrected only metadata, full author inputs and the author checker/report/receipt. The source, audit, accepted record and closed diagnostic are unchanged. Historical91 checks remain explicit; current95 author checks are attributed, not rerun.

## Independent evidence

The complete source is 9,730 bytes and the literal audit is 1,436 bytes. The sole public endpoint has nine caller arguments and a raw 989-byte type, trimmed to 983 bytes. The audit opens all three required namespaces explicitly. The declaration delimiters, full literal type equality, qualified application and axiom request are checked independently.

Seven private helper blocks are authenticated against the whole accepted OneNineSeven source. Their proof bodies and types are unchanged; only the explicitly documented external LF separators differ between declaration intervals. The accepted public endpoint requires third column seven and is not falsely applied to this third-eleven target.

The new third scalar retains both quotient and remainder equations. Its saved author diagnostic ran once over 152 assignments, with eight antecedents and zero failures. This reviewer neither reruns that diagnostic nor executes an accepted proof. The source mathematics and actual history are reviewed from the complete proof text.

## Resolved documentary finding

The initial author packet used the accepted source/run head `aa4818...` as the saved receipt origin. Independent complete Git-tree inspection found that the head lacked the later receipt directory. The same 58,708-byte saved receipt is actually at `4078b4...`; the returned text and hash exactly match the embedded receipt. Root corrected the documentary origin, full inputs, author checker and receipt without changing either candidate source or audit. Historical 91 author checks remain explicit; the corrected 95 checks are attributed.

The current independent result is 187 source checks and 50 report-contract checks with no blocker. An initial reviewer-only extractor comparison included the final separator LF on one side. Its exact failed check and explicit one-LF correction are preserved; global source assembly already matched and the candidate did not change.

All 23 current source/document/receipt files and 34 source/document versions were read completely. The reproducible input includes the whole source, audit, Foundation, donor source, saved receipt, corrected author inputs, documentary correction and actual publication metadata. No original endpoint, binary, intake, native, scalar-census, accepted-proof or ref operation was performed. P196 remains UNDECIDED.
