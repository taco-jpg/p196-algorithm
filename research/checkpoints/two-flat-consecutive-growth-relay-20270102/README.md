# Two-flat extension of the consecutive-growth contact relay (2027-01-02 UTC)

Status: unrestricted paper construction of a ten-clock relay and unrestricted predecessor obstruction for its selected pumped source. No temporal renewal or decimal Lychrel existence proof. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged.

## Sources and scope

Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), consecutive-growth-contact-relay-20270102/README.md (blob 039834bbc1c36ca8508d0bcc21489b935e82f42e), its audit.js, centered-nine-master-debt-contact-20270102/README.md (blob 19a0802d3939cc01fe3033342fd18502a76b8cef), original lean/P196/Foundations/LychrelDigitSums.lean and lean/lean-toolchain (v4.19.0). Recent commits reviewed through 014fb4a226df8cee4a8364c587efef87a9a65da4 (repaired all-length quiet-gap family), including 4fb7e7b33b1bcb71d0f2bab4be565962adb87f97 and 890c892ba0bf243265cfbb775bf7ddf62c003ed6. Public web search returned no relevant repository result; authenticated GitHub reads succeeded. No repository-wide novelty assertion.

## 1. The old relay cannot itself be entered

The previous explicit GGFFFFGF relay used folded source prefix [9,10,6,7,4,9,17,1,2,2,18]. No positive integer has a next folded word with this prefix (provided the target has the whole eleven-pair prefix). This excludes all literal and folded representative returns to that particular source, not every GGFFFFGF relay.

Use state s=20*l+10*h+z, with low incoming carry l, high outgoing carry h, and pending high digit z (zero in F). For each possible input raw pair x in 0..18 (positive at the first pair), choose H in {0,1} with floor((x+H)/10)=h. Then d=(x+l) mod 10, e=(x+H) mod 10, next state 20*floor((x+l)/10)+10*H+(e if G else 0), emitted pair (e,d) for F or (z,d) for G. Start at 0 for F and 11 for G. This exhausts both width regimes and physical carry options. An odd target has the same pair count as either its odd F predecessor or its even G predecessor; the prefix therefore does not cross the predecessor's true center.

Filter these edges by each required target sum. At the tenth pair the F states are {10} and the G states are {2,13,21,32}; the eleventh required sum 18 kills every state. This is a finite local impossibility, not a rank scan.

## 2. Constructive bypass: replace the prefix and lift twice

Alter the previous relay prefix (in particular its tenth raw pair 2 becomes 11), preserving its seven-stage join vector. Lift the new prefix and old interior by two preceding F clocks. The resulting explicit folded family is p c^j t with true center 3; arrays p,c,t in audit.js have lengths 28,42,12 respectively. Realize raw pairs x as left min(9,x) and right max(0,x-9). The leading pair is 2,0. For every natural j this is a positive odd-width integer Y_j of width 81+84j.

The first nine clocks are FFGGFFFFG. Use the physical edge rule above in each stage, feeding its emitted sum to the following stage. The exact prefix path starts with the nine initial states and emits [8,10,4] followed by 25 nines. It ends at

    U = (10,30,4,22,20,10,10,10,26).

The c block emits 42 nines and returns to exactly U, for every repetition. The t suffix emits 12 nines and ends at

    V = (20,10,8,32,10,20,30,20,7).

The audit reconstructs each of these paths and checks the complete state vectors. Concatenation proves the claim for every j, including zero. The first nine output mismatch indices are [1,0,0,0,2,1,1,0,0], all inside the common prefix; hence every intermediate output is nonpalindromic independently of j. The source itself has unequal first and last digits.

True-center closure: the first two F clocks change center 3 -> 7 -> 4 with physically matching carries. At the first G, the extra pair is 8+8=16. Feed it through the remaining six stages, producing a nine and reaching (20,10,8,37,10,20,30,10,13). The second G has even input and produces true center 7. The four F clocks transform centers 7 -> 4 -> 9 -> 9 -> 8. The final G has center 8 with l=0,h=1,z=3, producing an extra pair 3+6=9. This closes every physical center rather than merely streaming outside-in digits.

Thus the nine-clock prefix ends at the even folded word [8,10,4,9^r], r=39+42j. The tenth (F) clock adds symmetric raw columns 8,10,4,9^(2r),4,10,8 and produces exactly

    X_r = 904 9^(2r) 508.

All eleven states are nonpalindromic, and the physical width calendar is FFGGFFFFGF. For the source Y_j the odd-width alternating digit sum is -36+62j, so 11 divides it iff j=2 mod 11; the corresponding ranks are r=123+462k.

## 3. Exact obstruction to using this specific new source for temporal renewal

Apply the same exhaustive one-clock inverse to the entire source family. The G case has empty reachable set by the end of p. For F the set after p is exactly {0,20}; the set after one c block is empty. Therefore for every j>=1 the source has no positive predecessor, even at folded-equivalence level. The j=0 case is exceptional: F through t leaves state 20, whose true-center equation accepts predecessor center 1 (2*1+1=3). All divisible-11 members have j>=2, hence are excluded from late ancestry. This is an unrestricted obstruction to this particular interior lift, not to the enlarged calendar as a whole.

## Verification and next action

audit.js committed at 81f9183960ab74057abfdc9b9fab5115f4e88b23 was executed in JavaScript before publication: exact prefix/loop/suffix path and center flush passed, inverse reachability claims passed, 81 independent original-integer controls (810 transitions) checked literal calendar, all mismatch indices, terminal folded word, final X_r and divisibility. The all-rank claims follow from exact path concatenation and finite inverse-state exhaustion, not from those controls.

The new two-flat bypass shows that the previous dead prefix does not obstruct the larger relay architecture. The particular lifted loop now fails a stronger late-entry test. Next decisive obligation: replace the 42-pair loop itself while imposing an extra physical predecessor constraint and exact center compatibility, or find a different forward bridge from the exact stock contact words. Do not simply extend the same dead source or treat divisible-11 compatibility as proof of ancestry. An inductively closed return with positive rank gain is still missing.

Local lean/lake unavailable; no new kernel verification claimed. No sorry/admit/native_decide, no changes to the original definitions. Serotine not used to avoid displacing agents. DecimalLychrelExistence remains unproved.
