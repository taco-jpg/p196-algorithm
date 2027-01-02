# Three-growth pumpable stock-birth alias (2027-01-02 UTC)

Status: unrestricted paper proof with a finite carry-loop certificate executed in Python; no Lean kernel result or all-time existence witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence definitions unchanged. Read current main affine-run-existence-20261231/README.md (66ad84aefb47ecf4e51fba825def85b58aa57e96), alternating-low-birth-entry-obstruction-20270102/README.md (46126fc70f9473aa8e773f01ccd377e632afdb2f), alternating-low-stock-free-birth-20270101/README.md (099f1021171b3b27cf9def981a3919d8c776320e), original Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2), and lean/lean-toolchain (v4.19.0). Recent commit search included 8e9ba4c1817d53824050cb2980318c1b9354cd6c, b1c987d4c14a8e996b857d16701c712cda599bcc and a88ba0a65c0a86c82efe7876afbd6432ae8cc0a3. No repository-wide novelty assertion.

## Theorem: a different physical ancestry reaches the exact second birth output

Write folded rows outer to inner, with true center digit or no center. For every k>=0 let

    P = (15,18,9,4,14,17,16,9,15,15,10,9,17,11)
    B = (16,10,18,17,12,12,18,11,11,9,17,11)
    S = (16,10,18,17,7)
    r = 18+12k.

Every physical split of the odd folded row [P B^k S;9] has seven exact reverse-and-add clocks with width calendar G F G F F G F. Its penultimate folded row is [8,10,4,9^r;even] and final folded row is [17,0,9,18^r;even]. All eight states are nonpalindromic. Its final actual integer is identical to the second GF output of the previous alternating-low source [17,11,(2,7)^(r/2);1], but its penultimate actual integer is different from the first G output of that previous source. In particular the earlier impossibility of late literal entry into the old first output does not prohibit entry into the final stock via coalescence at the folded level.

The new source has true width 39+24k, the final width is 42+24k, and the final numeral contains exactly 2r=36+24k literal centered nines. This is a finite seven-clock stock birth with genuine width growth three and no intermediate state replacement. The source has literal centered-nine stock exactly one (true center 9 and innermost raw pair 7). This is not a renewal theorem.

## Exact forward table

Every row has form [P_t B_t^k S_t;c_t]. The following compact notation gives prefix, inserted block, suffix and actual center (dash means even width). Parenthesized powers mean concatenation, not arithmetic.

|t|P_t|B_t|S_t|c_t|
|--|--|--|--|--|
|0|15,18,9,4,14,17,16,9,15,15,10,9,17,11|16,10,18,17,12,12,18,11,11,9,17,11|16,10,18,17,7|9|
|1|6,15,8,14,9,13,15,7,6,12,7,1,8,10|9,8,10,17,11,6,12,11,4,2,8,10|9,8,10,17,15,16|-|
|2|13,10,18,9,0,8,11,15,13,4,15,2,17,0|9,18,1,16,3,14,5,3,9,4,17,0|9,18,1,16,12,14|-|
|3|4,5,(10,8)^6|(10,8)^4,12,13,12,8|(10,8)^3|5|
|4|8,11,(0,18)^6|(0,18)^4,5,8,5,18|(0,18)^3|0|
|5|17,2,(2,16)^6|(2,16)^4,11,16,11,16|(2,16)^3|1|
|6|8,10,4,9^11|9^12|9^7|-|
|7|17,0,9,18^11|18^12|18^7|-|

## Proof by exact carry-loop insertion

For raw pair s, outside cut (l,o), inside cut (u,h), emitted low and high digits D,E, ordinary physical addition equations are

    s+l=10u+D, s+h=10o+E.

A flat edge F emits folded D+E. A growing edge G tracks the pending previous outward high digit e, emits D+e and sets the next pending digit to E. The initial outside cut for F is (0,0); for G it is (0,1,1), including the real appended leading 1. The raw word is the folded row, singleton 2c if odd, and reflected folded row. Thus these equations are literal original reversal addition, with no padded fictitious center.

At the common cut after 14 outer pairs, in reverse chronological edge order, the seven carry states are

    ((0,0),(1,0,6),(1,0),(0,1),(0,1,1),(1,0),(1,1,2)).

At the cut after 26 pairs in the k=1 history the very same tuple occurs. The k=0 history has that tuple at cut 14. The executable finite certificate verifies these assertions by computing the actual full symmetric raw columns and standard carries for k=0 and k=1. It also verifies the complete table for those two histories, including exact center and real width. Each edge can therefore concatenate its k=0 prefix, arbitrarily many copies of its verified 12-column block from the k=1 history, and its k=0 suffix. Both low and high carry boundary states agree at every concatenation; the pending high digit agrees for every G, so shifted pairing remains correct. The final center and all outer boundary conditions are unchanged. This gives a consistent full physical carry trace for every k, and uniqueness of ordinary addition proves the table without assuming a bounded parameter or arbitrary row replacement. This is an elementary block-pumping proof, not a DFA lower bound.

Every displayed prefix contains an odd raw pair, a sufficient nonpalindromicity witness for every split. At t=7 the final 2r center digits must all be 9, and the adjacent cap pair sum 9 precludes extending the symmetric centered run. The previous birth source has A=8,B=10,C=4, so its first output has the same folded row as t=6. The two literal numerals differ: the old first output begins 181, whereas t=6 begins 172 (the verified exterior trace is independent of k). Since identical raw folded rows with the same center produce identical integer steps, the t=7 integer equals the old second output exactly.

## Limitation: this explicit new source still cannot be a late renewal chamber

There is a decisive cap obstruction. For a positive physical F edge with output head q, source head is floor(q/2), since q=2s+h and h is binary. Five consecutive F clocks would force the initial positive head to zero. Consequently a folded row at index >=5 with head 15 must have a suffix G F^d for 0<=d<=4.

Invert these edges, latest first, using the same local equations. For F enumerate s=0..18, h=0,1 and require q=D+E; for G require q=D+e and propagate E. At the first column require s>0 in each stage. Initialize F cuts (0,0), G cut (0,1,1). After processing the two cap symbols 15,18, the exact counts of composite inward states after first and second symbol are respectively

    d=0: 0,0
    d=1: 2,0
    d=2: 2,0
    d=3: 2,0
    d=4: 0,0.

No center assumption is needed for this necessary prefix exclusion. Hence no source with this cap, including the explicit pumped family, can occur at index >=5. This does not exclude another physical ancestry with a different source cap, nor even a folded alias at a later stage of this history. It also does not invalidate the constructive three-growth bridge.

## Executed verification

audit.py (commit 911871b115e56fcc0c6f5888478027276fd0ce8e) executed successfully locally: repeated exact carry tuple verified; 324 independent physical split controls, 2268 original integer transitions, all eight states safe per control; exact same-next coalescence with old birth output; all five cap exclusion counts verified. The finite controls supplement the unrestricted carry-loop proof. No local lean or lake executable was found; no Lean verification claimed. Serotine not used to avoid displacing agents. No new definition, axiom, sorry, admit or native_decide.

Next decisive obligation: seek a genuinely reachable mixed high/low source cap, or bypass the earliest cap obstruction via an additional coalescent entry into a later folded row of the seven-clock history. A forward return from the sparse-factor trajectory must land in one of these later mixed packet rows at larger rank and preserve safety on every intervening clock; merely selecting an inverse ancestry or increasing its depth is not renewal. The explicit final-output coalescence is now available beyond the old prohibited alternating-low chamber, but DecimalLychrelExistence remains open.
