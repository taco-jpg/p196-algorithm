# Accepted residual fourth-column restriction

Source commit: 8d37e71a344f085c09770bc018fa99dcd9c512d5.
Actual run51664889811; job159702809234; artifact17800632105.
Canonical base: e0096b70c0e685f263d8a7d10e40cf19460fb16d.

## Exact mathematical scope

P196.Actual196NongrowthAdjacency.IncomingResidualFourth proves that the SAME
admissible original coefficient row Q with prefix(10,8,18), followed by an
overflow and the specified zero-carry history ending in a palindrome, satisfies:

- the original width L is at least6;
- the actual postgrowth row S=nextColumns Q L satisfies S3=9;
- the original fourth coefficient Q3 is0 or9.

The raw theorem retains the original overflow, the next two zero carries, 和 the
explicit coefficient bound on the second successor of S. The canonical wrapper
retains all literal1000 carries and the fourth numeric step's palindrome.
The actual196 wrapper refers to exactly orbit196(t+4).
No initial postgrowth-nine hypothesis is added. Original canonical representation,
width, physical symmetry, 和 source-prefix hypotheses are explicit. This is a
conditional history restriction, not a resolution of unrestricted P196.

The three public endpoints are:

- incoming1000_residual_fourth
- canonical1000_residual_fourth
- actual1961000_residual_fourth

All use the namespace above. The statement-level source is original researcher10
work; researcher18 reviewed the physical API; researcher25 repaired the genuine
scalar compiler failure; researcher10 reviewed that exact delta; researcher17
ran the sole gate and bound the original artifacts.

## Proof structure and repaired obligation

The original prefix-width lemma excludes widths3/4 using the SAME row symmetry.
Overflow emission yields S2=17 and S3>=8. The previously accepted actual adjacent
profile restriction then forces S3=9. The original reflected quotient and delayed
digit identity reduce Q3 to0 or9. Width5 would identify Q3 with Q1=8, so width6
is a consequence rather than an additional premise.

The failed original42ce source used omega for the final scalar split. Actual
run51663578667 exposed that failure; its complete evidence remains9c6df393.
Only that proof body changed. The accepted38fc replacement uses a local kernel
decide certificate on Fin19 x Fin2 x Fin2, exactly76 bounded triples:

9=(a+1)%10+(18+c)%10 and c=(a+b)/10 imply a=0 or a=9.

The application uses precisely the original coefficient/carry bounds and the
SAME emission/reflection equations. The three public headers and imports remain
byte-identical to the original source.

## Actual verification

The unchanged original command was:

~~~sh
timeout 1200 python3 tools/verify.py --changed "$BASE_COMMIT" --report-json "$RUNNER_TEMP/r17-adjacency-verification.json" 2>&1 | tee "$RUNNER_TEMP/r17-adjacency-verification.log"
~~~

BASE_COMMIT was e0096b70c0e685f263d8a7d10e40cf19460fb16d.
The report passed23 selected project modules and143 imported endpoint audits.
Exactly ONE new module received an official SAME-object replay;22 exact accepted
module keys were reused. All three new audits contain only propext,
Classical.choice, Quot.sound; the raw theorem uses only propext/Quot.sound.

Source SHA256:
38fc1fe1ec7e1419f9bd27f4b55762c7441d3e1fa4e9d2a9ee124962e6a264d8

Object SHA256:
0a4277adc8b38582350ba2895c72b42ae802fadfd10d7c1ee6d521cc317b6223

Trace SHA256:
685ef907eabf90bba95db681c1441be72b57521f5b09120875054d00b44b73f6

Canonical replay key:
1f9b2ae907aff8f86ddbac99d5d7dabba8d0e8074d153ad5ee9fe63894623423

Original report SHA256:
df6a877f8e197e7fd9f3b31d01121f18540e0ebf8bd536f1155fe4a3678a1a8d

Base artifact-binding SHA256:
db0f6686e310bf7b5956a14605e04c3ea722cc9b0c98327d9be81912684e96c8

Extra accepted Prefix binding SHA256:
f96991d164fe241c05da9aa1de2344e3079c6e05f21945631d0c8aef4acf6aa9

Complete acceptance SHA256:
b30a9cd72c23edd3cdf7be8c57ccead214de35a2bb8c0236daa897dfccdd8b6a

## Original dependencies and preservation

All14 original import source/object/trace keys match their accepted92af receipts.
The extra old PrefixObstruction source16c980f7/objectd9d0de75/keyf6bfa0ed was
reused from researcher92's original three successful stages and16 imported
audits. Its seven product companions and source were bound independently;
the actual before/after checks passed without old proof rebuilding, replay,
or ledger edits. Foundation key24c10ae4 remains the original accepted object.

The complete original16934928B artifact has SHA256
71bc545db30357e6a892e85c7519cd8f5c391cd5fa0a7d93d0cdc58822c214ab.
The ordered three Git parts reconstruct it byte-identically. Actual reassembly
and ZIP CRC verification passed; archive-reassembly.json records that operation.
All original sources, objects, traces, logs, reports, registry, and dependency
products remain in that original archive. The omitted generated-C companions
are tracked separately for cache reuse; this does not alter accepted proof objects.

The execution workspace disappeared before repair intake. Original immutable
sources, artifacts, and private coordination state survived. The repaired source
was reconstructed from the exact owner-supplied delta, independently matched to
its previously recorded hash and5955B size, and remotely read back before launch.
The original failed archive was never replaced.

This receipt contains no main activation or full-main build claim. Future
joint one-nine consumer execution is assigned to researcher74 by manager2729;
the published three-lemma dependency can be consumed without reproof.
