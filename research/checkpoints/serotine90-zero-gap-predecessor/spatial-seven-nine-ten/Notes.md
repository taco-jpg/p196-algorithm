# Six spatial predecessors for nongrowing output 7,9,10

Status: SOURCE_ONLY_UNCOMPILED. This package changes no native scope, runtime, ref, provider state, or accepted source.

## Exact scope

The portable main theorem has nine explicit arguments: q, L, i, Admissible L q, i+2<L, carry q L=0, and the three SAME-SPATIAL output equalities 7,9,10. It retains the original caller without adding initial-cut, age, center, occurrence, or forward-edge assumptions.

The result is a six-way disjunction. Every arm includes all three input coefficients, all four low carries, and all four reflected carries.

| Initial low,reflected | Input coefficients | Low carries | Reflected carries |
| --- | --- | --- | --- |
| 0,0 | 3,9,15 | 0,0,0,1 | 0,1,1,0 |
| 0,0 | 3,14,14 | 0,0,1,1 | 0,1,1,1 |
| 0,1 | 13,14,4 | 0,1,1,0 | 1,1,0,1 |
| 1,0 | 3,4,15 | 1,0,0,1 | 0,0,1,0 |
| 1,1 | 13,4,5 | 1,1,0,0 | 1,0,0,0 |
| 1,1 | 13,9,4 | 1,1,1,0 | 1,0,0,1 |

The earlier four-case proposal omitted the two middle-coefficient9 branches. Root corrected the scope in Serotine10072 after its preliminary10069 response to request10063. Root334's separate growing-step admission is neither replayed nor used as an import here. Its actual initial cuts are not assumed.

## Explicit finite counterexample

The second module defines q=[3,9,15,0,15,9,3], width7, index0. The row is positive at its outer pair, symmetric, bounded by18, and has even center0. Its actual carry vector is [0,0,0,1,0,1,1,0], and its nongrowing emitted coefficients are [7,9,10,2,10,9,7]. Its first input triple [3,9,15] belongs to none of the four originally proposed cases.

The complete full0 Lean theorem proves the finite admissibility conditions, room, nongrowth, output triple, input triple, carry vector, and failure of the four-case formula. It uses a finite seven-index case split and ordinary kernel decide; it adds no axiom and uses no native_decide. It has not been compiled.

As an independent arithmetic realization, the low-first decimal digits [0,0,6,0,9,9,3] give exactly these paired coefficients. The equality is 3990600 + 60993 = 4051593. This is an arbitrary finite seed, not an actual196 orbit assertion.

## Proof and provenance

Both modules import only exact Foundation8a865176625283648a8a20dd2411ed77670eb0a2. The main proof specializes the Foundation folded carry recurrence and nongrowing emission law at i,i+1,i+2. All nine specialized equations explicitly normalize their successor/reflected indices before omega. The initial two carry bits give four cases; the equal initial states split once more on the middle input9.

The private same_nongrowing_cell_balance helper is copied literally from source6a15c7442fd763eda6f36d9e4be8391eb83ba2dc. That donor is provenance only, not an imported or additional compiled dependency. The complete inverse retains its whole body and exact source/target spans.

The three-node project closure has two edges, both to Foundation. It contains two new proof modules, two full endpoints, and nine total explicit arguments. The example's finite data definition is recorded separately from proof endpoints.

## Validation and limits

The complete368553-byte input embeds all selected source, audit, API, type, closure, inverse, diagnostic, Foundation, donor, and byte-utility bodies. verifySpatial7910 returns197 PASS source/data/assembly checks. One draft checker expected a single-line direct audit application; the selected checker normalizes whitespace. No Lean or audit source was changed for that checker correction.

The inverse contains nine whole-file creations, two full-header-to-example transforms, and one exact helper copy. Both full imported audits preserve every public assumption and result and print the corresponding axioms.

The local diagnostic exhausts only the three physical cell equations under actual coefficient/carry bounds. It is not a large census or a realizability proof for all six arms. The one finite counterexample is explicit. There is no Lean elaboration, kernel replay, native audit, actual196 occurrence, or global exclusion claim in this package.

## Runtime boundary

Native, runtime, base, object, and activation authorities are NULL. A recipient must use a genuinely compatible admitted Foundation object before compiling these pending sources. No historical accepted module is rebuilt or recredited by this packet.
