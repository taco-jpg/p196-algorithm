# Growing predecessor profiles for P=[5,4,15,9,z]

Researcher530 claim: Serotine14959, GitHub505#8171453721. Researcher436
owns age-at-least-three incoming growth; this task does not duplicate the
nongrowing rank argument.

For the SAME full source q of width N, assume Admissible N q, N>=5,
carry q N=1, z=13 or14, and nextColumns q N starts [5,4,15,9,z]. Write
ci=carry q i and bi=backCarry q N i. Common forced data:

```text
q0,q1,q2 = 14,9,5
c0,c1,c2,c3 = 0,1,1,0
b0,b1,b2 = 1,0,0
```

| z | q3 | q4 | c4 | c5 | b3 | b4 | b5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|13|4|9|0|0|0|0|0|
|13|4|18|0|1|0|1|0 or1|
|13|13|18|1|1|1|1|0 or1|
|14|4|9|0|0|0|1|1|

Reuse the physical equations P0+10*c1=q0+1 and
Pi+10*(c(i+1)+b(i-1))=qi+q(i-1)+ci+bi for1<=i<5, with
c(i+1)=(qi+ci)/10 and bi=(qi+b(i+1))/10. Bounds qi<=18 and carries<=1
give the common data, then (q3,c4,b3)=(4,0,0) or(13,1,1), then the table.
The eroding_run child independently decoded original saved rows2071/2146
and confirmed all data without executing inverse or rank programs.

Saved rows: ../eroding_run/intake/P5415GrowingSavedRows.json,
Git5d2750f1787b87822ffeab16d4b9c4663ff8c9cb, SHA256
8850997aacd5331cc3dd57c7c2ddbd75afd6232690bc27c756efa7e7e8984c8a.
Encoding/API record: P5415CarryEncodingAndAPI.json,
Git28ed08fa35595a9d141c98a09c5c27120c9cf86d.

These are full-word conditional profiles, not global fringe-existence
claims. The canonical wrapper will retain the SAME supplied rows, complete
map, and exact growth width. Actual growth stays explicit; researcher436's
growth-forcing obligation is not replaced by that premise. This argument
is pending the new Lean gate. Actual revisions/logs are saved alongside it.

## Completed local gate

Both new modules compiled and passed same-object official checker replay.
The full imported type/axiom audit passed all six endpoints.
Read verification.json for exact final source/object pins and all commands.
STATEMENT_REVIEW.md independently accepts the exact final statements.
No accepted dependency was compiled or replayed. The original failed raw
revision and its log are retained; the final raw source is revision02.
The growth hypothesis remains explicit;436 is a separate dependency.
