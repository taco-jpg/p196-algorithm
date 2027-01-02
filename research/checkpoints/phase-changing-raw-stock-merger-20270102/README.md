# Phase-changing maximal raw-stock merger and exact renewal quotient (2027-01-02)

Status: unrestricted paper construction, exact executable differential audit, seven all-rank forward termination certificates. No all-time Lychrel seed and no new Lean kernel run. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged.

Read main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), centered-nine-contact-safety-20270102/README.md (16d3f7ec7e484bdd0c52e403c7020bc540626030), contact-immediate-rebirth-20270102/README.md (153876c23f527c78067b7ed296d8acee6ec6cf73), centered-nine-immediate-return-obstruction-20270102/README.md (e4163b47bcea2e402409494811d44f1c0e7f49dc), epoch-terminal-consumption-relay-20270102/README.md (89350688d18032e426d4d7b4f8fee8a384135263), original lean/P196/Foundations/LychrelDigitSums.lean (8a865176625283648a8a20dd2411ed77670eb0a2), and lean/lean-toolchain v4.19.0. Recent commit results reviewed through 69a3a9946e9cbb26cd4dd36d4fea3f41e9ea5562; related aged two-stock merger commit was listed but its direct fetch returned 422. No repository-wide novelty assertion.

## 1. Exact phase-changing folded-stock master

This pivots from centered literal-nine epochs (which can only consume their old reserve) to homogeneous *raw* stocks at phases d=1,...,8. Raw stocks admit unbounded positive jumps in rank before contact, by absorbing a separated annulus. The canonical representative is not asserted to equal the real orbit state: it has the same true folded word and center, hence exactly the same next integer.

A quotient state (q,d,s) consists of a nonempty exterior raw row q=(q_1,...,q_m), 1<=q_1<=18, 0<=q_i<=18, q_m != 2d, and centered raw stock of length s>=3. That is, its full true folded row is q followed by floor(s/2) copies of 2d, with actual center d if s odd and no center if even. Realize this row by choosing the cap pair digits min(q_i,9), q_i-min(q_i,9), and the literal central block d^s. This yields physical positive A d^s C, A,C of equal padded width m. All numerals with this same true folded row and center have identical next integers, because their symmetric raw decimal column sums coincide, including the true center. Leading zero on the reversed integer is harmless.

Put p=10^m, R=width-m reversal, S=C+R(A), a=floor(S/p), T=S mod p, c=floor(2d/10), e=2d-9c, z=e+a-c, H=A+R(C)+c, g=[H>=p]. In phases d=1,...,8, e=1,...,8 and z in 0..9. The exact low carry after C is a; the first central digit emitted is z, after which the carry is exactly c. Every remaining central column emits e with carry c. The literal successor therefore is

    H e^(s-1) z T

where T is padded to m and H has width m+g. This word has exact width 2m+s+g. It gives the following disjoint centered decomposition X e^(s-L) Y:

    g=1:          X=H,      Y=z T, L=1
    g=0, a=c:     X=H,      Y=T,   L=0
    g=0, a!=c:    X=H e,    Y=z T, L=2.

In all cases X,Y have equal width, the core is nonempty for s>=3, and the displayed decomposition has the actual midpoint. Its safety is exactly X != R(Y) (using the whole padded width); this does not depend on s or its parity. Fold X,Y and remove the maximal suffix of j raw labels equal to 2e. The next quotient state has the unremoved exterior q', phase e, and stock

    s' = s - L + 2j.

This includes raw stock growth even though the literal homogeneous block may have shrunk. The next actual folded word and true center are exactly those of (q',e,s'); normalization changes neither of these, so the subsequent integer step is still the original step. All quantities except s' depend only on (q,d), not the reserve size or its parity. We treat an empty exterior as a separate exit, not an admissible cap state. The rank identity is

    2(|q'|-|q|) + (s'-s) = g.

This exact quotient is a deterministic, phase-dependent extension of the previous affine-run method, not a substitute definition of the Lychrel orbit.

## 2. Unbounded precontact merger construction (all eight phases)

Take arbitrary d in 1..8, u in 10..18, r>=1, s>=3. Define c,e as above and choose the physical folded source

    q = [u, (2d)^r, e+9(1-c)],
    center stock phase d, length s.

There is a single seam separating a long annulus of the old phase from the true central stock. This seam raw label is odd, so the source is nonpalindromic in every physical realization. The source is admissible and maximal because its seam is not 2d.

The original single step always grows and is safe. The new phase is e and the new exact maximal raw stock is

    if u=e+9:   q'=[e],               s'=s+2r+3;
    otherwise:  q'=[u-9,u+e-9],       s'=s+2r+1.

In particular these are unbounded positive rank jumps inside one true physical clock, not delayed birth from an exhausted stock or a virtual extension. The cap width collapses from r+2 to either one or two.

Proof of physical carries (low-to-high), with r>=1:

* c=0: old annulus raw is e (even, 2..8), seam e+9, center raw e. Outer u emits u-10, carry1. The low annulus emits e+1 then r-1 copies of e, resetting carry0. Low seam emits e-1, carry1. Center emits z=e+1 then s-1 copies of e with carry0. High seam emits e-1, carry1. High annulus emits e+1 then r-1 copies of e, carry0. Outer u emits u-10, carry1, and genuine leading 1.
* c=1: old annulus raw is e+9 (e odd, 1..7), seam e. Outer u emits u-10, carry1. Low annulus emits r copies of e with carry1. Low seam emits e+1, carry0. Center emits z=e-1 then s-1 copies of e with carry1. High seam emits e+1, carry0. High annulus emits e-1 then r-1 copies of e, carry1. Outer u emits u-9, carry1, and genuine leading 1.

The s central columns in this description are the complete symmetric raw stock columns, including its doubled true center when odd. Fold the actual output from its real ends: first label u-9, second u+e-9, all subsequent labels 2e, true center e when odd. If second label equals 2e then u=e+9; the first label is e and differs from 2e. Thus the maximal stock and both rank formulas follow from exact width. Safety: if u!=11 the leading 1 and units u-10 differ. If u=11, the second high and second low digits differ: for c=0 they are 1 and e+1; for c=1 they are 2 and e (odd). This proves safety without any finite rank restriction.

## 3. Forward termination of seven complete-absorption phases

The complete absorption branch u=e+9 yields q'=[e], phase e and arbitrary sufficiently large s' (indeed s'>=8). Seven of its eight phase targets are terminal, at every such rank. The exact master of section 1 produces the following finite symbolic paths; a row is (exterior raw labels; phase). The final arrow in each listed path emits an actual palindrome. For e<=4 this is immediate because every raw column <=9.

    e=1,2,3,4: ([e];e) -> ([2e];2e), loss0, palindrome
    e=5: ([5];5) -> ([11,1];1) -> ([2,3,3];2) -> ([4,6,6];4)
    e=6: ([6];6) -> ([13,5];3) -> ([4,9,11];6) -> ([9,9,3];3) -> ([18,18,6];6)
    e=7: ([7];7) -> ([15,9];5) -> ([6,6,1];1) -> ([12,12,2];2)

The last three paths lose exactly three reserve digits in total, so remain in the exact master domain for every merger output (s'>=8). Their final input has no raw column >=10, hence the final actual step is carry-free and symmetric. Intermediate steps are safe, as recorded by the exact audit, but are not needed to exclude an infinite avoidance path. This eliminates seven entire full-absorption phase families regardless of the annulus or central stock length. e=8 (source phase d=4) is NOT proved terminal or recurrent. Its first four transitions are

    ([8];8) -> ([17,13];7) -> ([8,12,9];5) -> ([17,5,0];1) -> ([8,13,5,2];2),

all safe, cumulative loss4. The partial-absorption targets with two exterior labels are not excluded by this seven-phase argument.

## 4. Exact all-time closure target

A nonempty finite cycle of the deterministic (q,d) quotient, staying in admissible nonempty caps, with every edge safe, would itself suffice for DecimalLychrelExistence. For a cycle its total reserve increment equals the number of actual growth edges by the rank identity, thus is nonnegative. Choose a finite integer initial s large enough that s plus every prefix increment is >=3. Every repeated cycle then stays within the master domain. The exact successor property transports the quotient cycle to the true integer orbit, and every positive-time iterate is nonpalindromic. Choose the first actual output as the finite witness to cover orbit time zero. This argument does not require the normalized canonical representative at any subsequent time to be the literal state, nor does it require one parity of s. The exact cycle or a more general forward closed family has not been established.

An exploratory local finite cap graph with max cap widths 1,2,3,4 and all eight phases found no safe cycles in those restrictions (state counts 136, 2728, 51976, 987688). This finite exploratory result does not exclude any wider cycle and is not the mathematical justification of sections 1–3. No further bounded cap scan is proposed.

## 5. Verification and next obligation

[audit.js](audit.js), exact source commit 6abcd25900c47647988f0bd924a2d290c96f931b, executed as the identical JavaScript function before writing. It checked 10,912 direct original BigInt reverse-and-add controls for the general master, 11,520 literal merger controls across all eight phases and nine outer labels, both parities, and multiple independent annulus/stock sizes; exact safety, true center, true width, and folded output were checked. It also checked all eight symbolic full-absorption forward paths above, including seven terminating paths. These finite controls support, but do not replace, the general paper proofs. No local lean/lake executable; no new kernel verification or axiom claims. Serotine was not used to avoid displacing agents.

Next decisive obligation: find a safe forward closed phase-changing quotient or a multi-stock/contact family that regenerates the seam and annulus at increasing rank. In particular the previously excluded seven single-cap absorption phases should be removed from this architecture; the only remaining single-cap phase is ([8];8), together with the partial-absorption two-cap targets. The new unbounded rank-jump mechanism is not temporal regeneration. DecimalLychrelExistence remains unproved.
