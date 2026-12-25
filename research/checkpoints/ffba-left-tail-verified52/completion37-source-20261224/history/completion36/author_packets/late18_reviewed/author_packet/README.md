# Same-word phase7 fourth-coefficient restriction

Status: complete Lean source; independent review 和 native compilation pending. Outside completion35. P196 remains unresolved.

Under the unchanged `ReturningLeftCap 0 Q`, B12 trace, `Q 10 = R ++ [z,14]`, `z = 5 ∨ z = 14`, 和 actual phase7 second13/third12 assumptions, write `Q 7 = 8 :: 13 :: 12 :: F`. The candidate retains the entire preceding B12 producer as a literal conclusion prefix 和 adds `F.headD 0 ∈ {11,12,13,14,16}`.

`SevenLinkedFronts f c e k d` further retains these seven necessary rows:

| f | c | e | d | Additional condition |
|---|---|---|---|---|
| 11 | 1 | 4 | 10 | none |
| 12 | 0 | 5 | 11 | none |
| 12 | 1 | 6 | 12 | none |
| 13 | 0 | 7 | 13 | none |
| 14 | 0 | 9 | 15 | k = 0 |
| 16 | 0 | 13 | 10 | none |
| 16 | 1 | 14 | 11 | none |

Here `f = F.headD 0`, `c = exitCarry F.tail.reverse 0`, `e = E.headD 0`, `k = exitCarry E.tail.reverse 0`, 和 `d = D.headD 0`. The carries belong to these actual words.

The opening source85f368 gives `F.headD 0 ≤ 16` after identification of the complete SAME Q7. Later source730da gives the five-value D-head set, actual F reverse outlet1, `E = aligned F 1 0 ++ [8]`, 和 `phase8Residual E 0 6 = D ++ [16]`. For nonempty F/E these yield `(f+c)/10=1`, `e=(f+1)%10+(f+c)%10`, 和 `d=e%10+(6+(e+k)/10)%10`. Bounded tails give c,k≤1; the displayed rows follow. Empty cases use the supplied nonemptiness hypotheses.

The wrapper extracts its opening bound from the complete123-field producer. It retains all prior B12 images, terminal collars, ports, 和 later third-cell obligation. It does not identify unrelated local witnesses.

The author report checks exact dependency hashes 和 literal prior-header retention. Full sources 和 private/public headers are included. No compiler, checker, accepted-proof rerun, finite search, returning-cap witness, original196 bridge, or P196 decision is recorded. Both public endpoints need native acceptance.
