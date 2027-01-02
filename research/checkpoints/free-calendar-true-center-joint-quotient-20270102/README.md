# All-calendar joint true-center periodic tile quotient (2027-01-02)

OPEN: no decimal Lychrel existence witness. Paper argument and executed JavaScript graph exhaustion, not a Lean kernel proof. Current main README reports P196 unresolved; newest observed commit before this work d55cb34742edf01f9262c4beb5d91d61253444f0. Read the requested free-calendar-periodic-quotient-20261231 README and free-calendar-palindromic-tile-join-20270102 source.

## Constructive family and exact finite quotient

Take units-first symmetric coefficients Q=H | q[0..m-1] | reverse(H), where H has fixed width w, q is a nonconstant p-periodic coefficient tile (0..18), m>=2p. Retain r=m mod 2p, not merely mod p. Require q[j]=q[(r-1-j) mod p]. If r is odd, ONLY q[(r-1)/2] must be even: this is the genuine central coefficient for all lengths m in this residue class. If r is even, no central parity restriction is needed. This permits legitimate odd coefficients at the unused modular fixed point and even-length phases. Require first Q coefficient positive.

Since the tile is nonconstant, it contains a coefficient other than 9. Its outgoing carry is forced by that coefficient, and propagating around the tile gives the unique normalization carry loop c. Let d[j]=(q[j]+c[j]) mod 10. Each step considers g in {0,1} with terminal port (c[0],c[r mod p],-1) for flat or (c[0],c[r mod p],d[r mod p]) for growth. Normalize the finite H from carry zero and reverse(H) from the tile exit carry. Their actual carries and, in the growth case, the first high-exterior digit must match the port. For w=0 the actual extra digit is 1. This determines actual g uniquely.

The next exterior K is formed by summing actual low and reflected high digits, including the high carry digit 1 in growth. The next tile has
    r'=(r+g) mod 2p,
    q'[j]=d[j]+d[(r'-1-j) mod p].
This follows by normalizing all finite Q and reflecting at its true canonical width 2w+m+g. In the growth case the extra central digit is exactly d[r mod p] by the checked port. A palindrome mismatch can occur either in the exterior or the interior: the latter iff some j has d[j]!=d[(r'-1-j) mod p]. Since m>=2p, every tile residue is represented. Thus the safety test is exact, not an exterior-only sufficient mask. The next center is checked using its actual residue.

The state (H,r,q) is finite for each fixed p,w. Its admissible successor is deterministic, with no prescribed temporal calendar. A directed cycle would be an actual finite-seed construction: choose m=2p+r, normalize Q to positive n; every edge is exact reverse-add and safe for every m in its residue, and m is nondecreasing. The cycle has positive growth because zero growth would repeat the original positive integer despite strict numerical increase. Its total gain is a positive multiple of 2p. Induction over laps gives all-time palindrome avoidance. Conversely, an orbit staying forever in this particular fixed-p,w nonconstant physical template with no palindrome must eventually repeat its finite quotient. This argument covers arbitrary temporal periods and genuinely nonperiodic growth calendars as long as the architecture remains fixed. A path leaving for a constant tile is excluded from this particular search, as are changing exterior widths and multi-tile interiors.

## Executed result

Run Node 22:
    node --max-old-space-size=4096 joint.js 2:4 3:4 4:3 5:2 6:1 7:0

For each (p,w), enumerate all allowed nonconstant tile states, all H with first coefficient 1..18 (or empty H), and exhaust the deterministic safe successor graph by three-color path traversal. No temporal or trajectory horizon. The following 19 graphs completed:

| p | completed w | tile states |
|---|---|---:|
| 2 | 0..4 | 360 |
| 3 | 0..3 | 1566 |
| 4 | 0..3 | 15768 |
| 5 | 0..2 | 52200 |
| 6 | 0..1 | 452520 |
| 7 | 0 | 1392174 |

Total 194643720 states visited, 44228800 admitted successor edges, 23448 exact independent BigInt finite-row controls (two lengths per selected edge), zero cycles. (p,w)=(3,4) skipped at the 180-million-state allocation threshold; its quotient size is 193341492. Larger widths/periods not tested. Counts include invalid empty-exterior roots with zero first coefficient, which have no outgoing edges. The recorded maxPath is a traversal-fragment length, not a maximum lifetime. See run.jsonl. Local source SHA256 bf9d7084556161b8eb6eb3fa74d871df37a4861563420ada2abf94679fbbd67d.

This is an all-time conditional constructive reduction and a computational nonexistence result within the specified fixed-width single-tile architectures, not a general impossibility theorem. No Lean executable was available locally; no kernel verification was performed. Serotine status authenticated but did not confirm a slot, so no registration or other-agent interruption was attempted. No unconditional existence proof.
