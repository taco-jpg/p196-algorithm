# Letter18 insertion: bounded discovery checkpoint

Status: computational evidence only. Decimal196 P196 remains unresolved. This
search supplied no arbitrary-length unsafe family. Lean statements about the
stationary-loop obstruction and semantic fixed-horizon obstruction are supplied
separately by researcher530.

## Existing scope excluded from this search

The published predecessor
`research/checkpoints/folded-dfa-196-fusion/power-refinement/long18.cpp`
scanned actual times0..900, insertion length96, every cut except immediately
after another18, with forbidden offsets0..144. Its saved log reports85,464
tests, zero hits. Those tests were not rerun here.

The earlier all-letter scan used times0..155, length64, offsets0..28. The
published power scan also tested actual times0..95 for replacements of
existing letter runs through length12. The new short scan skips insertion
immediately before an existing18 at those early times, in addition to the
common skip immediately after18.

## Actual completed scans

| Actual times | Inserted copies of18 | Largest forbidden offset | Tests | Hits |
|---|---:|---:|---:|---:|
|901..1000|96|192|18,994|0|
|901..1000|1|500|18,994|0|
|0..900|1|500|85,435|49|

The49 one-letter hits occur at times0..85. Their original inputs, cut positions,
substitutes, exact unsafe offsets are preserved in `short-0-900-1.log`.

Each of those49 cut positions was subsequently tested at insertion lengths2..40,
with largest forbidden offset `100 + 20*m`. These1,911 distinct finite trials
give28 more hits. No hit occurs at lengths11..40. The complete table, including
every negative result, is in `families-2-40.log`. Negative entries denote only
failure to find an unsafe word within that trial's specified horizon.

`finite-hits-replayed.json` preserves all77 finite hits with every intervening
folded word and an independently constructed ordinary decimal trajectory.
`replay.py` checks the forced original input against direct reverse-addition
from196, realizes a legal integer with the substitute's pair sums, then
checks its first resulting palindrome. A forbidden offset `d` means the
substitute reaches its first palindrome after `d+1` additions.

Examples from this discovery:

- Time0, cut1: `hsK` is unsafe at offset9.
- Time2, cut1: `g` followed by2 copies of`s`, then `nA`, is unsafe at offset8;
 3 or4 copies are unsafe at offset7.
- Time13, cut3: `ccg` followed by9 or10 copies of`s`, then `oJ`, is unsafe at
 offset20. Larger tested lengths11..40 do not hit by the specified horizons.

These are substitute integers. No claim places them on the actual196 orbit.
The finite results do not establish a common infinite family, transition18
noninjectivity, a positive Boolean certificate, or P196.

## Exact bounded novelty comparison

`novelty.py` reads saved evidence without rerunning its searches. The77 finite
hits yield62 distinct prefix-state inequalities after common-suffix removal.
Ten records give the already recorded inequality between the empty prefix and
the one-letter prefix`s`; nine records use a substitute already present in
the compared earlier rejection witnesses. The remaining61 distinct normalized
inequalities were absent from the parsed action/power/image datasets. This is
an exact bounded comparison, not a claim that all61 are new logical theorems.
The broader token audit read788 existing fusion text datasets (19,513,054
bytes); six records have a literal substitute-token occurrence there.

`novelty-comparison.json` preserves every input hash, exact earlier witness
location, normalized inequality, overlap, and token occurrence. A repeated
arithmetic hit receives no new theorem credit.

## Commands

```sh
g++ -std=c++20 -O3 scan.cpp -o /tmp/p196-r530-letter18-scan
/tmp/p196-r530-letter18-scan 901 1000 96 192 > extended-901-1000.log 2> extended-901-1000.progress
/tmp/p196-r530-letter18-scan 901 1000 1 500 > short-901-1000-1.log 2> short-901-1000-1.progress
/tmp/p196-r530-letter18-scan 0 900 1 500 > short-0-900-1.log 2> short-0-900-1.progress
g++ -std=c++20 -O3 families.cpp -o /tmp/p196-r530-letter18-families
/tmp/p196-r530-letter18-families short-0-900-1.log 40 20 > families-2-40.log
python3 replay.py
```

The actual first two scans used the original local executable before adding
the early-existing-run skip. That skip has no effect for times901..1000. The
third scan used the updated executable. A final explicit `return 0` was added
to the scanner for clean inclusion by `families.cpp`; it changes no arithmetic
or scan predicate. No predecessor files were modified.
