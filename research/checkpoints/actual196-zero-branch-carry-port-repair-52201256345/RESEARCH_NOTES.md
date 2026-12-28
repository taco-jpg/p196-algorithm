# Measured zero-branch carry-port repair

## Subject and measured boundary

This source-only repair addresses Target 2, `P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection`, in run 52201256345, job 161423333465, attempt 1. The authoritative diagnostic is the complete saved `ORIGINAL_JOB_LOG.txt` at retired commit `f8d946b2f4c283aae872d963b1d5230b37ab8495`, lines 244–309. No original endpoint, parser, artifact, native process, accepted proof or ref was accessed by this repair.

The exact baseline source is 22,457 bytes, Git blob `ae25cb3f7be7593130233fab9269af297f4a5ec5`. Its immutable origin is `81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b`; the current compiled packet at `62b716de0cb2a34fd2953bf919f39865e78bc366` contains identical bytes. The unchanged 3,754-byte imported audit retains original authority `eddb3b8dfcc7004a0b9c8c253ab1491905cf2479`.

## Exact repair

Seven reversible text frames introduce three private scalar lemmas, replace three failed in-situ carry-triple proofs by direct applications, and prefix the six measured unused private binder names with underscores. The resulting source is 22864 bytes. The complete inverse recovers every baseline source byte.

All 26 old declarations remain: 21 are literally unchanged, including both complete public declarations and proof bodies. Five private declarations contain the measured edits. The three new private lemmas use the existing `NgCell` definition without modification. No import, option, public assumption, clock, width, all-column join, carry port, result type or imported audit is changed.

## Scalar justification

For `NgCell x lo hi y a b`, the exact equations are `a=(x+lo)/10`, `hi=(x+b)/10`, and `y+10*(a+hi)=2*x+lo+b`, with `x<=18` and both ports at most 1.

- With `(lo,hi,y)=(0,1,16)`, the high quotient gives `x>=9`. At `x=9`, the high port is 1, the low port is 0, and the output is 9, contradicting 16. Thus `x>=10` and `a=1`; emission becomes `36=2*x+b`, forcing `x=18,b=0`.
- With `(lo,hi,y)=(1,0,3)`, the high quotient gives `x+b<=9`. The exceptional `x=9` branch has low port 1 and output 9, contradicting 3. Hence `a=0`, and `3=2*x+1+b` forces `x=1,b=0`.
- With `(lo,hi,y)=(0,1,0)`, the same high-quotient split excludes `x=9`, whose output is 9. Then `a=1` and `20=2*x+b`, forcing `x=10,b=0`.

The new lemmas prove these existing obligations using `omega` over abstract scalar variables. Their call sites preserve the exact `ng_cell` witnesses. The `i+1` indices for `i=1,2` are definitionally the original carry indices 2 and 3. A separate peer checked these three implications symbolically without enumeration, network, native execution or publication; that bounded consultation is not an independent review of this source.

## API and evidence status

The two raw source types remain 222 and 2,686 UTF-8 bytes; their trimmed full types remain 216 and 2,680 bytes. Both explicit audit callers retain all 9 arguments in their original order. All four complete source/audit type maps will be bound to the actual source core in the author packet.

This is source-only work. It makes no new orbit occurrence, complete-family, global return or original-196 resolution claim. The accepted SmallFourth provider remains outside this repair; its accepted proof is not rerun. Future native preparation must reuse that provider from Root's actual receiving carrier.

The historical Target 2 review used `standard-ordered-arrays-raw`, whose runtime special case was pinned to source `81fc0ce4...`. The new genuine report should use `standard-endpoint-maps-trimmed`, preserving both raw maps as well as both full maps, with exact `explicit_imported_types=2`. This is a future metadata binding requirement, not an executable runtime change here.
