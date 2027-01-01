# Joint radix-99 cut charge, strict-GF palindrome obstruction, and a variable-clock family

Status: paper proof; no all-time decimal Lychrel witness. No Lean executable was available in this session, so this is not a new kernel receipt. Original reverse-and-add and folded transducer definitions are unchanged. This is an analytic cut-transport route, not the direct mask SAT/context-product search.

## 1. Exact joint cut transport (stronger than mod 11 + mod 3)

Take an actual canonical decimal integer of width W. Index ordinary mirrored columns exterior to center by i. Write q_i=x_i+x_(W-1-i), 0<=q_i<=18; the odd true center has raw coefficient 2*x_(W//2). At a fixed cut k<=floor(W/2), let l_i be the low incoming carry and h_i the high outgoing carry (in exterior-to-center orientation). For a growth clock G, let d_i be the actual pending high digit, with d_0=1. For a flat clock F, h_0=0, while for G, h_0=1; l_0=0 in both. The normalized low and high output digits for an ordinary input pair are
u_i=q_i+l_i-10*l_(i+1),
v_i=q_i+h_(i+1)-10*h_i.
The emitted folded output is u_i+v_i on F and u_i+d_i on G, with d_(i+1)=v_i. These are exactly the original Transition/emit equations. There are at least k output pairs in either clock; no center extension is assumed at this cut.

Set Q(k)=sum_{i<k}10^i q_i and Z(k)=10^(-k)Q(k) in Z/99Z. The inverse exists since 10^2=1 mod 99. For k>=1, telescoping gives
U=Q-10^k*l_k,
V=Q+10^(k-1)*h_k-10*h_0-99*sum_{j=1}^{k-1}10^(j-1)*h_j.
On G the weighted sum of pending digits is D=1+10*V-10^k*d_k. Hence the exact transport is
F: Z'=2Z+10h-l (mod 99),
G: Z'=11Z+h-l-d (mod 99).
It also holds at k=0 by the actual initial ports. No restriction on clock itinerary, width, or true center is imposed. Reducing modulo 11 and multiplying by (-1)^k recovers the stated alternating-prefix identities; reduction modulo 9 gives the ordinary prefix mass law (and hence its mod-3 projection).

For a fixed interval [a,b) define E=Z(b)-10^(a-b)Z(a), i.e. its weighted raw charge with normalization at b. For either actual clock, with multiplier M=2 or 11 and port correction f=10h-l or h-l-d,
E'=M E+f(b)-10^(a-b)f(a) (mod 99).
This is exact even when a,b have opposite parity. For an even-length interval with identical complete physical ports at both cuts on every step of a history, E'=M E. Thus E_t mod9=2^t E_0 mod9 and a nonzero mod9 charge can never vanish. In particular such a block cannot become entirely {0,9,18}. After any G, E mod11=0 on matched even cuts, so alternating charge alone cannot protect that matched block at a later G without fresh flux. This conclusion assumes matched ports at each actual clock, not merely a terminal match or a hypothetical neutral loop.

For a chronological G followed by F, with corrections g=h_G-l_G-d_G and s=h_F+l_F at the same actual cut,
Z_after_GF = 22 Z_before + 2g+10 h_F-l_F (mod99).
In particular Z_after_GF mod11=2g-s, and Z_after_GF mod3=Z_before+2g+h_F-l_F. Thus for strict GF the alternating charge at the next G is completely determined by the preceding two sets of actual ports; it is not a separately conserved seed resource. This does NOT mean a context-product implementation is redundant: tracking the charge may help enforce otherwise missing chronological correlations.

## 2. Exact palindrome predecessor grammar and a two-clock port obstruction

If an F output is a palindrome, every ordinary mirrored pair of emitted digits has u_i=v_i. Since each carry is a bit, this forces l_i=h_(i+1) and then l_(i+1)=h_i. The initial l_0=h_0=0 implies by induction all carries through ordinary pairs are zero. If the input is odd, the true terminal equation forces the center carry to be zero too. In particular an input raw coefficient 18 anywhere (including at the actual center) excludes a palindrome F output.

If a G output is a palindrome, u_i=d_i for each ordinary input pair. Starting from actual (l,h,d)=(0,1,1), the exhaustive transition list is:
| state | input q | possible next states |
|---|---|---|
| (0,1,1) | 11 | (1,0,1),(1,1,2) |
| (1,1,2) | 11 | (1,0,1),(1,1,2) |
| (1,0,1) | 0 | (0,0,0),(0,1,1) |
| (0,0,0) | 0 | (0,0,0),(0,1,1) |

For each row, solve (q+l)%10=d and floor((q+b)/10)=h with q=0..18 and b=0,1; the next state is (floor((q+l)/10),b,(q+b)%10). The table is a complete local algebraic enumeration, and induction applies at every width. Therefore every ordinary q is 0 or 11. If the input is odd with center coefficient 18, its actual G terminal extra pair has low digit (18+l)%10 in {8,9} but pending high digit d in {0,1,2}, also excluding palindrome. Thus an actual central raw18, even if the entire remaining stock has length one, suffices for next-clock safety under either F or G.

Moreover, if a G source is divisible by 11 and has odd width and its G output is a palindrome, its center digit must be zero: every ordinary q is 0 or 11, and at odd width n mod11 = sum (-1)^i q_i + (-1)^k x_center. This is an exact original-width condition.

Suppose three consecutive actual clocks are G,F,G and the last output is a palindrome. At every fixed cut k existing throughout all three clocks, the source of the last G has q_i in {0,11} for all ordinary pairs. Consequently Z_after_GF=0 mod11 at every such cut. By the joint transport, 2g-s=0 mod11, where g=h_G-l_G-d_G in [-10,1], s=h_F+l_F in {0,1,2}. The possibilities are exactly
s=0 -> g=0;
s=1 -> g=-5;
s=2 -> g=1 or -10.
In particular the pending high digit of the first G cannot be 2,3,7,8 at ANY of these cuts. (For these digits, g lies respectively in [-3,-1],[-4,-2],[-8,-6],[-9,-7].) One such actual delay is a sufficient certificate that the third clock cannot produce a palindrome. This gives a chronological, all-width port-based exclusion, not a finite orbit test. No proof that the required delay recurs in an actual finite seed is claimed.

## 3. Explicit nonuniform variable-clock families in every divisible-11 residue class mod99

For each m>=0 and b in {0,...,8}, set a=b+2, x=min(9,a), and define the actual positive decimal seed
N_(m,b) = (10*x+b+1)*10^(2m+3)-100+(a-x).
Its literal digits are [x,b] followed by 2m+1 nines followed by [0,a-x]. Its true width is 2m+5 (odd), exterior folded pairs (a,b), and actual central stock consists of 2m+1 raw18 coefficients (including the true center). Since x>a-x, the seed itself is not a palindrome.

At odd width, the alternating charge is a-b+9=11, since an odd central strip of nines has alternating sum 9, and the strip starts at index 2. Thus N mod11=0. Its mod9 residue is a+b=2b+2 mod9, which ranges over every class as b ranges 0..8. Reversal preserves residue mod9 and sends n mod11 to plus or minus n mod11 according to the actual width, so for every t>=0 along the exact ordinary orbit,
n_t = step^t(N), n_t = 2^t N (mod99).
This proves all-time residue phases, not all-time safety. In particular b=0 gives mod99=11 (the phase of 7436, the third literal196 iterate); b=8 gives residue0 and the explicit N=99*(10^(2m+3)-1).

Let F_t and G_t count the ACTUAL flat and growth steps among the first t original clocks, F_t+G_t=t. Define R_t=2m+1-2F_t-G_t. For every t with R_t>0, the actual integer contains a centered strip of at least R_t consecutive 9 digits, with the correct actual width parity. Proof: in a centered input run of R nines, the unnormalized sums are 18 on the centered run. At the first low-index column its output is 8 or 9 and its carry is 1. Every remaining column in that run emits 9. Under F, trimming one digit from each side leaves a centered run of R-2; under G, the true width grows by one and the surviving interval from the second low-index column to the old final high-index column is centered in the new width, of length R-1. No claim is needed for a nonpositive lower bound. Induct since R_t strictly decreases and true width never shrinks. The argument does not schedule or substitute growth; it uses the overflow bit actually produced by normalization.

By Section 2, every step from a row with a nonempty centered 9 strip has a nonpalindromic output, irrespective of which original clock occurs. It follows that for every m,b and all t>=0 satisfying 2F_t+G_t<2m+1, all n_0,...,n_(t+1) are nonpalindromic. In particular n_0,...,n_(m+1) are safe, uniformly over b. The count of actual G steps gives the sharper adaptive horizon (one reserve unit rather than two per G).

For b=8, the first actual clock is G (outer pair 10), then at least two flats: first G makes the exterior sum 1, the next F makes it at most 3, and either sum forces flat independently of the inward bit. This family genuinely permits nonstrict variable clocks. No finite simulation is used in the theorem. The initial width grows with the requested horizon.

## 4. Exact gap to existence

The joint charge transport and the GFG delay obstruction give candidate local guards, and the family above is nonempty for every finite horizon and every mod99 class divisible by 11. However R_t decreases at every clock; none of this proves a persistent stock or a recurrent delay guard for a fixed finite root. Indeed global residue classes alone cannot exclude palindromes: the positive four-digit palindromes 1001*d for d=1,...,9 cover all nine multiples of 11 mod99. Neither the strictGF impossibility question nor decimal Lychrel existence is resolved. To close this route one needs an actual regenerative inequality for a centered stock or an exact inductive language of true terminal paths in which each GFG block has a recurring forbidden delay and every F is protected. No fixed-cap scan, arbitrary-length finite simulation, or conditional theorem is counted as existence.

References within repo: lean/P196/FoldedCarryTransducer/Definitions.lean (original semantics); research/checkpoints/peeled-strictgf-arithmetic/README.md (four-phase exterior); research/checkpoints/strictgf-variable-cap-terminal-lock/README.md (actual terminal gates and open cap recurrence).