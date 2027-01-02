# Equal-port scalar-bulk renewal (2027-01-01)

OPEN unless a witness is recorded and independently checked. This is an exact paper reduction and finite computation, not a Lean proof. Main README blob 883cd9f73b9cb847899faca442af6a76dc0c1275 and required free-calendar-periodic-quotient README blob 6a3479530600c012fd178632b52cd794058515f7 were read. Prior P53 opposite-port connector work was also read. Instead of forcing opposing stock ports and synthesizing a difficult true center, use an even scalar stock throughout the center, with equal physical carries. The head itself must supply every palindrome mismatch.

Let Q=H q^m rev(H) be the symmetric coefficient row in units-first order, with q even in [0,18], m>=1, H nonempty and first coefficient positive. Set p=floor(q/10), s=q+p-10p, q'=2s. Thus p is the unique forced carry of the even scalar and s its emitted digit. Normalize H with incoming 0 and require outgoing p; normalize rev(H) with incoming p and let outgoing g be the actual growth bit. Both sides of the scalar emit s. Let A be low emitted digits and B the reverse of the high emitted digits. On growth append s to A and prepend 1 to B. Hraw'=A+B pointwise; trim trailing copies of q' to H'. Then the exact next coefficient row is H' (q')^m' rev(H'), where m'=m+g+2(|H|-|H'|). This follows by mirror-aligning the emitted digits at actual normalized width, including the leading carry. The even scalar supplies the genuine center for either parity. The normalized integer is not palindromic iff A differs from B; the remaining middle digits are constant s. The algorithm rejects empty or zero-leading heads conservatively.

Consequently any deterministic cycle of (H,q) with all guards and mismatches supplies an ordinary decimal Lychrel seed: select m large enough for every phase, since m telescopes to m0+sum(g)+2(|H0|-|Ht|), and bounded head widths imply no depletion. In fact any infinite nonperiodic trajectory with 2(|Ht|-|H0|)-sum(g) bounded above is sufficient. Use the first normalized positive integer as seed and the exact row identity at every step. Zero total growth on a returning cycle is impossible by strict positive integer growth. Scalar dynamics is autonomous: fixed 0,18; cycle 2,4,8,16,14,10; cycle 6,12. This is not the prior P53 fixed-calendar opposite-port connector: growth calendar is determined by the actual exterior, and true center needs no free-port synthesis.

## Executed run

```json
{
  "exhaustive": 1234611,
  "sampled": 250000,
  "steps": 1344007,
  "fail": 1382091,
  "pal": 102520,
  "cut": 0,
  "cycles": 0,
  "controls": 20000,
  "max": 10,
  "best": {
    "start": [
      13,
      8,
      18,
      9
    ],
    "root": 10,
    "H": [
      17,
      17,
      4,
      2,
      14,
      5,
      3,
      0
    ],
    "q": 16
  },
  "witness": null
}
```

Run node scout.js. Exhaustive canonical heads of widths 1..4 and sampled larger heads (unless stopped by candidate). Finite horizons and width limits apply; a rejected or truncated run does not imply a global impossibility. BigInt arithmetic controls independently check complete ordinary reverse-and-add and actual palindrome status on expanded physical rows. No Lean binary available in this runtime. Serotine authenticated status did not disclose a free slot; no other agents stopped.