# Exact backward contraction of literal zero stocks (2027-01-01)

Status: unrestricted paper proof, executed local carry and original integer regressions. No existence witness or new Lean kernel verification. Original definitions unchanged.

Sources reviewed: [affine-run checkpoint](../affine-run-existence-20261231/README.md) blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; [double-growth zero-stock checkpoint](../double-growth-zero-stock-20270101/README.md); original [foundations](../../../lean/P196/Foundations/LychrelDigitSums.lean); recent main commit list headed by cc8b5a0ca4778b517199484dc3156aeabc707fb2, including 6d0a39c05c782270de644e8df4bb441471ff0952 and ca61bfcbbc87e90042591f5f754840850fd94cd1. This continues the literal zero-stock lane via necessary backward contact conditions rather than a forward bounded scan. Novelty relative to every repository file has not been certified.

## Exact theorem

Index source folded pairs exterior inward from 0, with q_i the raw digit sum, l_i,k_i the incoming low/high carries, u_i,v_i the outgoing low/high carries, x_i,y_i the emitted low/high digits. All carries are 0 or 1. The actual equations are

    x_i + 10u_i = q_i + l_i
    y_i + 10v_i = q_i + k_i
    l_(i+1) = u_i, k_i = v_(i+1).

Let target contain L consecutive literal zero pairs (both digits zero), starting at folded index s, L>=2. This is stronger than a zero in one digit, and equivalent to zero raw folded sum there. s>=1 because a positive numeral has a nonzero leading digit.

F (no width growth): the same source interval [s,s+L-1] consists entirely of raw q=0 or entirely of q=9.

G (genuine width growth): if the two endpoint source pairs exist, the source interval [s-1,s+L-1] of length L+1 consists entirely of q=0 or entirely of q=9, except for the singleton contact-length regime L=2, which additionally permits [9,10,9]. Thus literal long zero stocks shrink by at least one in a growth clock when traced from a uniform zero or complementary predecessor stock, not merely by a bound on a sampled family. There is no additional pattern for L>=3.

If a G target with odd width has L>=2 zero pairs adjoining its true center, that central digit is necessarily zero. If a G target with even width has L>=2 zero pairs adjoining its true center cut, the odd-width source must have true center zero and its L source folded pairs [s-1,h-1] must be all q=0, where h is its number of folded pairs. Complement stock and the short exceptional pattern cannot reach that cut.

## Proof (all lengths)

Whenever x_i=y_i=0, subtraction gives 10(u_i-v_i)=l_i-k_i. Since the carries are bits, u_i=v_i and l_i=k_i. Write the common incoming and outgoing values as b_i,d_i. Then q_i=10d_i-b_i. The legal possibilities (b_i,d_i,q_i) are (0,0,0), (0,1,10), (1,1,9); the transition 1->0 would require q_i=-1. At two adjacent such pairs, carry matching forces b_(i+1)=d_i and b_i=d_(i+1), so the two inequalities b_i<=d_i and b_(i+1)<=d_(i+1) force equality of all four bits. Consequently a simultaneous-zero overlap of length at least two is uniformly q=0 or uniformly q=9, with constant ports. This proves F.

For G, the appended leading 1 changes the pairing: the target pair at i uses low digit x_i and previous high digit y_(i-1). Thus y_(s-1)=0, x_(s+L-1)=0 and x_i=y_i=0 for s<=i<=s+L-2. If L>=3, the overlap above has constant bit b. At the outer endpoint, k_(s-1)=b and u_(s-1)=b. If b=0, y=0 forces q=0 or 10; q=10 contradicts u=0, so q=0. If b=1, y=0 forces q=9. Similarly at the inner endpoint l=b and v=b, x=0 forces q=0 or 9 according to b. This proves the stronger L+1 predecessor length. The endpoint exterior bits need not equal b in the q=0 case.

For L=2 the overlap is a single pair. The constant-bit cases extend by the same endpoint argument. The only other case is q=10 with incoming bits 0, outgoing bits 1. At the outer endpoint k=1, u=0, y=0 force q=9, l=0; at the inner endpoint l=1, v=0, x=0 force q=9, k=0. This is precisely the exceptional [9,10,9] contact. It has inner u=1,k=0 and cannot meet an even source's true center, where u=k.

For an even-width source, if the zero run reaches the final target folded pair, its final source pair has x=0 and u=k by true-center continuity. In the q=0 case u=0, k=0, hence y=0. In the q=9 case u=1, k=1, hence y=0. This y is the actual new odd center. The exceptional contact has already been excluded.

For an odd-width source whose growth target zero run reaches the final target folded pair, the last low output x is emitted by the actual center column 2c, not a source folded pair. The remaining source overlap is length L-1. In the uniform case it has incoming/outgoing bit b and the center must satisfy 2c+b=10b, i.e. 2c=9b. Integrality forces b=0,c=0. If L=2 and the single overlap is q=10 with incoming bits zero/outgoing one, the center instead requires 2c+1=0, impossible. The outer endpoint extension still applies. These are all physical cases.

## Consequence for renewal architecture

A nonzero-centered odd-width zero reservoir with at least two innermost zero pairs cannot be born on a growth clock. Its immediate predecessor must be flat, same width, with the exact source center relation d=2c-9b where d is the target center digit and b is the uniform overlap bit. For odd d the predecessor has q=9 and c=(d+9)/2; for even d it has q=0 and c=d/2. In particular, a direct G-to-G transfer of centered literal zero stocks across both width parities cannot replenish reserve: the odd-source center-contact case requires preexisting literal zero pairs, and the even-source case consumes a longer uniform stock. A true regenerative construction must create longer complementary q=9 stock through a nontrivial earlier mechanism or avoid these centered contact constraints. This is a necessary local gate, not a global impossibility of noncentered or variable-calendar renewal, and does not prove existence.

## Executed verification

[audit.js](audit.js), commit 8aa3a25267a806c2a5d97f16d46a302904551958, was executed in the JS runtime in equivalent form: 156 exact local full paths over L=2..32, 155 accepted true-center controls, 12,000 actual integer steps (6,296 growth), 6,895 maximal target zero windows of length >=2, including 3,077 flat windows, 540 even-source center-contact windows, 111 odd-source center-contact windows, and 255 exceptional contact windows. All assertions passed. The proof above, not these finite tests, establishes arbitrary length.

Local lean and lake toolchain unavailable (no lean executable or ~/.elan/bin); no new Lean claim. Serotine not used to avoid competing for slots. Next decisive obligation: construct an exact increasing complementary q=9 reserve with a displaced true-center defect and prove the regeneration of that reserve after contact. The previous surviving sectors a=1,2 are not ruled out by this centered-contact theorem. No decimal Lychrel existence witness.
