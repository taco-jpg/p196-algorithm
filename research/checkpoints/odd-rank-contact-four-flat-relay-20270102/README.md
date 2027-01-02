# Exact four-flat relay into the odd-rank stock chamber (2027-01-02 UTC)

Status: unrestricted mathematical carry certificate and constructive finite-seed family, executed JS audit; no all-time closure or Lean kernel run. Original definitions unchanged. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), contact-immediate-rebirth-20270102/README.md, contact-two-clock-return-obstruction-20270102/README.md (2e892da10ee1d5d4a9df694419b56e7346813fb5), original lean/P196/Foundations/LychrelDigitSums.lean and lean/lean-toolchain v4.19.0. Recent main commits include 48a356a5c9ddea1cb37be88119051be38f3fdb2d, b1e79e4560bc0e07d405aeb69c646e47b30d9259, 0158cff944af6d781ef053cfd57b48ba0e4b7dd3. No repository-wide novelty claim.

## Unrestricted calendar restriction

Let X_r = literal 904 9^(2r) 508. Suppose an orbit begins with positive symmetric centered-nine stock at even width, and at its first stock exhaustion, takes exactly two further steps to X_r. Previous checkpoint excludes GFF and FFF and forces r odd and the final three transitions FGF (first contact is flat overshoot from stock one, true old center 9 and new center 8). Since the orbit starts even, there was a last growth before this contact; that growth started at even width with still-positive stock. From it to the contact all clocks are flat. Five successive flats are impossible: each flat doubles the positive outer folded sum or increases it by one, exceeding 18 after five. Thus the complete local calendar must be G F^(k+1) G F, k=0,1,2,3. The intermediate odd numerals before the contact have true center 9 because their centered stock is positive.

**The only possible calendar is GFFFFGF**, i.e. exactly four consecutive flat transitions ending at contact. The following finite carry certificate eliminates k=0,1,2 at every rank, not a bounded rank search or an invariant-DFA size bound.

## Exact composed column recurrence

Encode an outside-to-inside carry state of one clock by 20*l+10*h+z, where l is low incoming, h is high outgoing, and z is the previous emitted high digit for a growth clock (zero for a flat clock). Start at 0 for F and 11 for G. For an old folded raw pair q in 0..18, choose H in {0,1} with floor((q+H)/10)=h. Write d=(q+l) mod10, e=(q+H) mod10. The new folded pair is d+e (F) or z+d (G); the new state is 20*floor((q+l)/10)+10*H plus e for G or zero for F. The first q is positive. This is physical decimal column addition, with the growth shift by the leading carry accounted for exactly. Compose these local maps for the calendar G F^(k+1) G, omitting the final F: it is already known that the latter must start from folded row [8,10,4,9^r; even] to yield X_r.

The initial source has even width, so its innermost raw pair is 18 because it has positive centered stock. It has r+2 folded pairs: the first G maps even width to odd, preserving the folded pair count; all middle F clocks preserve it; the second G maps odd width to even and adds exactly one pair. Process the prefix 8,10,4 and r-1 further target nines in the composed outer-to-inner map. Track whether the last source q is 18. The true-center test is:
- First G: l=h and pending z=9 (even midpoint joins; actual odd center is 9).
- First k F clocks: l=h=1 (true center 9 -> 9).
- Last F before contact: l=0,h=1 (true center 9 -> 8).
- Second G: h=1 and z+6+l=9 (true center 8; the new last folded pair is 9).
- Last source q=18.

No fictitious padding, inverse-state replacement, or unrestricted midpoint is used. These conditions are necessary for the proposed return. Conversely a path passing them is a genuine physical path with the prescribed widths and centers, as the reflected high-side carries join the low-side carries at each actual midpoint.

For each k the set S_r of possible composed carry states after processing 8,10,4,9^(r-1) obeys a fixed deterministic set update for one additional nine. The audit compares full state sets, not merely their cardinalities:

| k | Calendar without final F | Exact repeated sets | Accepting ranks |
|---|---|---|---|
| 0 | GFG | S_11=S_12=empty | none |
| 1 | GFFG | S_33=S_35 (562 states) | none |
| 2 | GFFFG | S_1=S_2=empty | none |

Every intervening set has zero accepted center tests. Repetition proves the exclusion for every natural r>=1 by induction.

## New unbounded constructive relay for the remaining calendar

For every j>=0, use the even folded source word P C^j T, where
```
P = 10,9,16,13,11,14,16,18,12,13,11,18,18,17,11,17,9,16,12,10,13,17,14,9
C = 15,16,18,18,16,15,9,14,18,9,9,18,14,9
T = 15,16,18
```
The 24-column prefix emits the first 24 target pairs and ends at the six-clock combined state (30,0,30,0,10,37), last-source-18 flag false. The 14-column packet C emits fourteen target nines and returns to exactly that state, including the flag. The 3-column suffix T emits three more nines and ends at (39,30,30,30,10,13), flag true, satisfying all the center conditions above. The actual extra central pair is 9. Thus with r=25+14j the physical seven-clock relay is
```
G F F F F G F
source -> X_(25+14j).
```
Source width is 2(r+2) and final width 2r+6. The source's maximal centered-nine stock is exactly two because the last pair is 18 and preceding pair 16. The first growth consumes one; the first three F clocks preserve the remaining single center nine (as certified by their true center), and the fourth F exhausts it by overshoot to center 8. The second growth has final folded raw pair 9, hence zero literal centered stock; the last flat creates exactly 2r centered nines. This is a genuine unbounded rank-parameter forward bridge through contact.

To realize the source choose left digit min(9,q) and right q-left. The first pair is 9,1, so source is positive and nonpalindromic. The source can also be chosen divisible by 11 for every j: at pair indices 1 and 2 (zero-based from outside), q=9 and 16, decrease their left digits by u in 0..9 and v in 0..2 while increasing the reflected right digits correspondingly. Since width is even, these changes alter the alternating digit sum by opposite signed multiples of 2. Their differences cover 12 consecutive integers, hence every residue modulo 11; the outside mismatch is unaffected. These changes preserve the folded word and therefore every positive-time iterate.

For all j, the output digits within the first and last five positions at each positive-time stage are fixed by the certified common prefix carry path. The concrete j=0 check gives the first mismatch indices (zero-based) [0,0,2,1,1,0,0,0] through all eight states, including the source. The fixed prefix therefore proves safety for every pumped rank, not just the tested ones. The final literal X_r is likewise nonpalindromic. This family provides arbitrarily long rank packets with an exact seven-clock safe contact bridge; it is **not an all-time orbit certificate**.

## Executed verification and decisive missing closure

audit.js, commit ab516587735f898c4b51da29723667cb72cadd19, was executed in JS. All three exact set-repeat exclusions and every prefix/loop/suffix path edge passed. 81 independent original-integer source controls (j=0..80) with source divisible by 11, 567 literal reverse-and-add transitions, all true widths, stocks [2,1,1,1,1,0,0,2r], nonpalindromicity and exact final integers passed. The unrestricted part rests on exact set repetition and a verified local packet loop, not these finite controls.

Next decisive obligation: show that a member X_(25+14j) reaches a later source with stock two and the required folded packet geometry, or another rank-compatible branch with the same safe physical relay. The source outer q must be 10, the four-flat run is forced for this return architecture, and the source rank must grow. The loop here pumps spatial rank only, not time. No proof of a reachable regenerative return is supplied. The earlier even-rank family cannot use this two-clock contact return, but this gives a distinct odd-rank family with an exact viable bridge.

Local lean/lake executables absent; no new Lean verification or theorem claimed, no custom axiom, sorry, admit, native_decide, or definition change. Serotine not used to avoid displacing agents. DecimalLychrelExistence remains unproved.
