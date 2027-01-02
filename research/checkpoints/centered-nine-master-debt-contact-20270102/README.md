# Centered-nine master debt and exact contact (2027-01-02 UTC)

Status: unrestricted paper theorem, exact executable differential audit, no Lean kernel result and no decimal Lychrel witness. Original definitions unchanged. Current main read: affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; three-growth-stock-birth-alias-20270102/README.md blob 547f807d2829761cc00251957fa5660bcdd4a1b5; lean/P196/Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2; lean/lean-toolchain v4.19.0. Recent commits reviewed included 3c9c50a549b049c2424856dd706548d2ccea8431, 04accb028dfbf0028b9f4af6115ac72eafa34803 and 618ae10585ec79801a6c5a34d98b349be171edde. No repository-wide novelty assertion.

## Theorem: autonomous exact master caps up to first contact

Take a nonempty maximal *symmetric centered* literal-nine interval, of length s>=1, in a decimal numeral with equally long exterior caps of length m>=1. The caps are integers A,C with p=10^m, p/10<=A<p, 0<=C<p, C padded to m digits. Maximality means the last digit of A and first padded digit of C are not both 9. The literal number is

    N(A,C,m,s) = (A+1)*10^(m+s) - (p-C).

Let R_m be m-digit padded reversal, interpreted numerically. Put

    H = A + R_m(C) + 1
    V = 2*p - C - R_m(A)
    g = [H>=p], b = [V>p]
    T = (2*p if b else p) - V.

Then all four combinations g,b give the following exact master cap update and reserve consumption, independently of s:

|g|b|m'|A'|C'|loss d|
|--|--|--|--|--|--|
|0|0|m|H|T|0|
|0|1|m+1|10H+9|8p+T|2|
|1|0|m+1|H|9p+T|1|
|1|1|m+1|H|8p+T|1|

Every updated cap triple is again admissible, including its maximality condition. If s>d, the actual next numeral is precisely N(A',C',m',s-d), with genuine width increase g and a maximal symmetric centered-nine interval of length s-d. If s=d, the actual next numeral is A'*10^m'+C', with no centered-nine interval. If s<d, necessarily s=1,g=0,b=1; the actual next numeral is (10H+8)*p+T with true center 8 and no centered-nine interval. Thus the master transition includes all contact regimes, not just the separated stock domain.

### Proof

Reversal of the literal word A 9^s C is the integer with padded digits R_m(C) 9^s R_m(A); leading zeros may be discarded without altering its integer value. Adding the two geometric expressions gives exactly

    step(N) = (H+1)*10^(m+s)-V.

We have p/10<=H<=2p-1 and 2<=V<=2p<10^(m+s). Hence the top digits are exactly H, with length m+g, and the low m+s digits are:
- for b=0, the word 9^s T (T padded to m);
- for b=1, the word 9^(s-1) 8 T (T padded to m).

This is ordinary integer addition with exact physical width, not an affine approximation. Regrouping the actual word about its true midpoint gives the four rows and the two contact cases.

For maximality in the b=1 cases, the new innermost right cap digit is 8. For b=0, C+R_m(A)>=p, so their leading digit sum q is at least 9 (a leading sum <=8 plus all lower digits cannot reach p). Original maximality gives q<=17. Consequently the units digit of H is (q+1) mod 10, between 0 and 8. Thus the new innermost left and right cap digits cannot both be nine. The same argument establishes no residual stock for the exact contact s=d; the overshoot case has actual center 8. A' is always a valid positive m'-digit integer and 0<=C'<10^m'. This proves the transition for all parameters, including s=1 and s=2, without a bounded rank assumption.

## Strict debt and cross-rank anti-coalescence

Define the canonical right-cap debt B=10^m-C. For the master transition, in *every* row,

    B' = 10^m'-C' = V = B + p - R_m(A) > B.

The inequality is strict since R_m(A)<=p-1. This is a monotone integer quantity for the entire rank-independent master process; it does not require an orbit to be nonpalindromic. It is not claimed to remain monotone across a contact and subsequent new stock birth.

For fixed initial caps, define the master process indefinitely by the four-row table and let D_t be cumulative reserve consumption (D_0=0). For each finite initial stock s, its first contact index is exactly

    tau(s) = min{ t : D_t >= s }.

Before tau(s), the literal orbit is N(A_t,C_t,m_t,s-D_t). At contact use the exact or overshoot formula above. This follows by induction, with no fictitious digit width or state replacement. The master process exists independently of finite reservoir lengths because every virtual cap output is admissible.

The contact is always finite: ceil(s/2)<=tau(s)<=5s. For any finite master prefix choose a sufficiently large genuine initial stock to realize it. Five consecutive F (no width growth) edges are impossible in any positive physical orbit: at each such edge the exterior raw pair q>0 becomes q'=2q+h, h in {0,1}; this follows from low incoming carry zero and high outgoing carry zero. Five such steps would give q'>=32, impossible. Thus every block of five master edges contains a G, consuming one unit, and each edge consumes at most two. This proves the bound for all s.

Two different master times have strictly different canonical B. For the same master time, different surviving initial stocks have different physical widths. Since a numeral with nonempty centered-nine stock and nonempty caps determines its maximal interval and caps uniquely, it follows that **no two different (initial stock, time) pairs with the same initial caps and time strictly before first contact can have the same actual integer.** In particular, no literal forward return to any member of the original stock family is possible before contact; nor can a precontact state have a next state equal to any original family member: either its next state has strictly larger debt or that next state has zero centered stock. This also excludes any same-next alias that would produce the original birth family directly while the reserve persists.

Palindrome status before contact is exactly A_t=R_m(C_t), independent of the surviving initial rank. This is an exact reduction, not a proof of universal palindrome avoidance.

## Application to previous seven-clock stock birth

The penultimate folded row [8,10,4,9^r;even] from the three-growth stock-birth checkpoint has an exact next literal word

    904 9^(2r) 508 = 905*10^(2r+3)-492, r=18+12k.

Indeed the low-side digits emitted from raw 8,10,4 are 8,0,5 with carry sequence 0,1,0, the central 9 columns stay 9 with zero carry, and the reflected 4,10,8 emit 4,0,9 with final carry zero. Thus A=904,C=508,m=3,B=492,s=36+24k. Every member shares one autonomous cap and debt trajectory until its own first contact, with no cross-rank or time-skew literal coalescence before contact. This rules out direct regenerative return to this stock-birth output, including folded aliases of its immediate predecessor, while the stock survives. A return via a genuinely stock-free path is still possible in principle.

For an exact renewal into this stock family, the decisive task is now a forward theorem on the master contact words: at a rank s=36+24k, follow the exact contact integer into a later mixed packet state or other birth chamber that produces a larger stock of this form. The case D_t=s+1 (odd-width center 8) must be treated separately from D_t=s (even-width exact contact). No bounded search of contact words is asserted to prove such a theorem.

## Executed verification

audit.py, commit 5579f8c830b8eb7a903974e6f95bbfb4b2d48a7e, executed successfully with Python. 53,445 independent literal integer transition controls in all four carry regimes and all admissible contact types; 21,893 synchronized original integer transitions for 32 ranks from the previous stock-birth family, all precontact states safe in those finite controls. All 32 first contacts were recovered exactly, including both overshoot and exact cases. First three contacts (s,t,width) = (36,59,66), (60,96,104), (84,137,146); last tested (780,1300,1336). Overshoot occurred, e.g. s=156 at t=258, width 271. These checks support the unrestricted arithmetic proof, but are not its justification, not an all-time safety certificate, and not evidence of a completed renewal.

No local lean or lake executable found; no Lean kernel verification claimed. Serotine not used to avoid displacing agents. No new axiom, sorry, admit, native_decide, or change to original definitions. DecimalLychrelExistence remains unresolved.
