# One complete Q word: three incoming nongrowth edges

Status: computational result saved; closed Lean witness is uncompiled.

The exact target is `[11,2,7,9,9,9,9,10,9,9,9,9,7,2,11]`. The bounded inverse producer visits only this word 和 its predecessors through three nongrowth edges. The successive layer sizes are 3, 4, 4. It forward-checks all 11 complete returned edges. Every one of the four depth-three words has a canonical digit realization with clock `0001000` 和 first palindrome at step 7.

## Focused witness

The selected source has paired word `[1,7,15,10,9,8,3,6,3,8,9,10,15,7,1]` 和 value `179998330001600`. Its exact orbit is:

```
0: 179998330001600
1: 186098363901571
2: 361207727792252
3: 613505455494415
4: 1128000009999731
5: 2507999010007942
6: 5004999120004994
7: 9998999339998999
```

The first four widths are 15; the last four are 16. The initial number is divisible by 11. The initial seven-column prefix `[1,7,15,10,9,8,3]` is the focused Ten8 case. This is an arbitrary-start realization; no occurrence on the orbit of 196 is claimed. A proof about actual196 can still use its prior history.

## Files 和 scope

- `producer.mjs`: complete deterministic producer. Run with `node producer.mjs` to reproduce the saved finite result. It has no network calls.
- `computation.json`: all layer words, all 11 edge carry records, all four complete depth-three paths 和 all four numeric validations.
- `sources/Q11279999Incoming000Completion.lean.txt`: one closed endpoint containing eight canonical rows, all four complete incoming paired words, the seven carries, every numeric orbit row, divisibility by 11 和 first-palindrome index 7.
- `audit/ImportedAudit.lean.txt`: the intended full type, with all eight digit functions expanded to literal lists.
- `endpoints.json`: exact audit regeneration metadata.
- `provenance.json`: source/data pins, reservation6727, bounded ownership check 和 original accepted import provenance.

The reverse recurrence carries a forward carry from the low end 和 a backward carry from the high end. Both start at zero. Each outer pair tests every coefficient in 0..18, with a positive outermost coefficient, 和 both inward carry bits. The odd centre uses an even paired coefficient. A final forward recurrence validates every returned word once. The depth is exactly three; there is no broader inverse census, 581 rerun or ordinary196 query.

The source reuses only the already accepted FutureSixLowSeventh import closure. Its planned native scope is one new module, one endpoint, three stages, six old copied modules 和 zero old native calls. No workflow or ref is created by this checkpoint.
