# Phase-adaptive periodic overlap: exact carry-defect memory

Status: paper proofs and exact finite consistency tests; not Lean-kernel-checked.
No decimal Lychrel seed or accepted all-time certificate is claimed.
2026-12-31. Analytic lane distinct from concrete cap enumeration.

Source interface: PeriodicRayVirtual, blob 2e0405996da2cc7b7fe8a18ed2e582aa8638a3c6 (mixed_true_step, mixed_not_pal). Its Physical hypotheses are not relaxed. We work directly with actual canonical decimal digits and their genuine carries, so the result also applies to an overlap satisfying that interface.

## 1. Exact signed polynomial recurrence, arbitrary calendar

At time t let w=w_t be the actual width, d_i the digits in little-endian order, c_i the true incoming carries (c_0=0, c_w=g in {0,1}), and g=w_(t+1)-w. The usual exact column identity is
d'_i=d_i+d_(w-1-i)+c_i-10c_(i+1) for 0<=i<w.
For g=1 append d'_w=1; otherwise there is no appended digit. Positivity ensures the output has width w+g.

Let b_i be a periodic background in [0,9], with arbitrary phase depending on t, and let L_i be normalized background carries in {0,1}. The normalized background equation is
U_i=b_i+b_(w-1-i)+L_i-10L_(i+1)
on the old width, where the background is defined on the entire integer line with real reflection cut w-1. Assume the next background is U, including its extension at the new top. Define delta_i=d_i-b_i, e_i=c_i-L_i, and
P_t(z)=sum_(i=0)^(w-1) delta_i z^i,
J_w P=z^(w-1)P(1/z),
Q_t=P_t+J_w P_t.
All coefficients of P_t lie in [-9,9] and of Q_t in [-18,18].
Set
E_t(z)=sum_(i=0)^(w-1)(e_i-10e_(i+1))z^i
       +g(1-U_w)z^w.
Then P_(t+1)=Q_t+E_t exactly, as polynomials over Z. For a rebase to a different background b' rather than U, add sum_(i<w)(U_i-b'_i)z^i and use g(1-b'_w)z^w instead. The results below remain exact, with that extra rebase forcing included wherever stated.

Since J_w Q_t=Q_t, J_(w+g)Q_t=z^g Q_t. Hence
Q_(t+1)=(1+z^g)Q_t+K_t,
K_t=E_t+J_(w+g)E_t.                                      (1)

This identity retains all digits including the true middle, with its doubled middle coefficient at odd width, and uses actual carry bits and true top. No fixed clock, cap, spatial period or sign of delta is required.

## 2. No four consecutive growths

After any growth, the true leading digit is 1. At the next growth the outer sum is 1+d_0 and must be >=9 (the incoming carry at the high column is at most 1), so d_0 is 8 or 9. The new least digit is respectively 9 or 0, because c_0=0. Thus after the first growth there are at most two consecutive additional growths: 8 -> 9 -> 0, and leading 1 plus low 0 cannot grow. No four consecutive clocks are all G. Every 4 consecutive clocks contain at least one F. Also infinitely many G must occur on every positive infinite orbit: n strictly increases at every step, and bounded width would bound n.

## 3. Exact finite memory, all widths

For a<b, iterate (1):
Q_b=A_(a,b)Q_a + sum_(s=a)^(b-1) A_(s+1,b) K_s,
A_(u,v)=2^f (1+z)^k,
where f and k are the number of F and G clocks in [u,v).
If [a,b) contains at least six F, A_(a,b)=0 coefficientwise modulo 64. Since Q_b coefficients lie in [-18,18], its exact coefficients are the unique centered representatives of the forcing sum modulo 64. Every block of 24 clocks contains six F. In particular, no older digit state, cap state, or precision variable can influence the exact Q_b beyond the forcing history of at most 24 clocks. P_(b+1)=Q_b+E_b then recovers the actual digits from the next background.

This is a necessary exact reconstruction of every actual orbit and not an assumption of finite temporal periodicity.

## 4. Light cone and variable-depth precision obstruction

Say a carry perturbation has depth M if e_i=0 whenever M<=i<=w-M. If no rebase forcing occurs, E_t is supported within the first or last M+1 places of the new width, as is K_t. Multiplication by 2 does not expand this support, and multiplication by 1+z expands depth by at most one relative to the new width. Therefore, for an arbitrary block [a,b) with f>=5, at all indices at distance at least
D=max_(a<=s<b) (M_s+1 + number of G clocks in [s+1,b))
from both ends, every forced term vanishes. The homogeneous term is a multiple of 32 there. Because the absolute coefficient of Q_b is at most 18, it must be exactly zero.

With M_s<=M on a block of 20 clocks there are f>=5, k<=15, so Q_b=0 in the interior beyond depth M+16. The next P is zero beyond depth M+17, if the next carry defect also has depth M. The depth convention is: first/last D positions, i.e. i<D or i>=w-D. Empty interior is permitted. Thus uniformly bounded-depth carry defects imply uniformly bounded-depth actual digit deviations after 21 clocks, even with changing cap states and arbitrary real growth clocks. Unbounded precision in a true overlap requires interior carry defects in the preceding 24 clocks, or a genuine rebase forcing at that depth. Merely changing a bounded outer collar cannot create an unbounded deviation tail.

Special case: if all carry defects vanish and all appended top deviations vanish after a time, (1) has zero forcing and Q becomes identically zero after 20 clocks. At the following clock the actual digits equal their background everywhere. This includes signed perturbations whose ordinary digit sum is zero.

In the actual mixed-ray formula, if l_i,h_(w-i),L_i are individual bits, both rays cannot change the same physical carry cut relative to L_i: their deviations would both have sign + when L_i=0, or both sign - when L_i=1, making c_i=2 or -1. Thus the physical requirement forces disjoint reflected carry-defect supports, and the preceding depth result applies to their union.

## 5. Periodic carry-neutral top forcing cannot sustain precision

This result permits growing width and phase-dependent nonzero top injections, and is not a fixed-collar scan. Suppose e_i=0 at every cut throughout a tail, with no rebase, and on the tail the F/G calendar and appended deviations d_j=1-U_w at G clocks are eventually periodic with a common period T. The recurring period has f>=1 and k>=1 by Section 2. Use a period boundary of initial width w_0, and index macro-times by m.

Writing A=2^f(1+z)^k, recurrence (1) gives
Q_(m+1)=A Q_m + C(z)+z^(w_0+mk)D(z),
where C=sum_j d_j 2^(number of later F)(1+z)^(k-1-j),
D=sum_j d_j 2^(number of later F) z^j(1+z)^(k-1-j),
and j ranges from 0 to k-1 through the G clocks of one period. Both C,D have degree <=k-1.

On a real open interval 0<z<1 with A(z)>1, Q_m(z) is uniformly bounded by 18/(1-z). Iterating, dividing by A^m and taking the limit yields the rational identity
Q_0=-C/(A-1)-z^w_0 D/(A-z^k).
The denominators are coprime over Q[z]. Indeed any common root zeta satisfies zeta^k=1 and (1+zeta)^k=2^(-f). The left is an algebraic integer and the right a nonintegral rational, a contradiction. Polynomiality of Q_0 now forces A-1 to divide C, and A-z^k to divide z^w_0 D. The latter denominator has nonzero constant coefficient; both denominators have degree k (A-z^k leading coefficient 2^f-1). Hence C=D=0. The distinct degrees of the summands in C force each d_j=0. Thus Q_0=0 and after one ordinary clock the actual deviation vanishes everywhere. This excludes a nontrivial bounded-digit periodic carry-neutral perturbation with periodic top forcing, not the possibility of a carry-active overlap.

## 6. Stronger periodic-background boundary obstruction

For fixed spatial period p under exact normalized evolution, put M=10^p-1 and R_t=sum_(i=0)^(p-1)b_(t,i)10^i. Let S_t be the same p-digit value with the actual cut reflection of b. Since L_p=L_0, telescoping the background column equations gives
R_(t+1)=R_t+S_t-M L_0.
If L_0=0 on every clock in a tail, R_t increases strictly whenever b is nonzero, regardless of the changing width phase or calendar. It is bounded by M. For a nonzero initial background, a consecutive run of L_0=0 has length at most M-R_start (each S_t>=1); an all-time tail is impossible. If b is identically zero and L_0=0, its normalized carries are zero, and a wholly carry-neutral actual orbit would have no growth, impossible by Section 2.

Consequently a nonzero normalized periodic background cannot sustain a wholly carry-neutral physical overlap forever, even for a nonperiodic calendar and arbitrary initial perturbation. It must repeatedly incur a genuine boundary carry mismatch e_0=-1 unless the background is reset or becomes zero. For the actual mixed-ray lemma this means the boundary compensation l_0+h_w=L_0 is not optional; a carry-neutral approximation that omits it cannot close. No conclusion is asserted for genuinely carry-active caps.

## 7. Distinct nonperiodic structural pivot: carry-only chronology

Use b=U=L=0 as an auxiliary algebraic reference (not a proposed periodic overlap). Then Q_t is the actual digit-sum polynomial, coefficients 0..18, and E_t=sum_(i<w)(c_i-10c_(i+1))z^i+g z^w. Five F, at most 20 clocks, suffice for coefficientwise reconstruction modulo 32, since the valid interval 0..18 has unique residues. At every future clock, actual digits are Q_t+E_t. Thus the local carry fields and actual width increments of the last 20 clocks determine the full next row, including true middle and top, without any previous digit row.

This supplies a new exact coordinate system for variable-calendar synthesis: constraints on integer polynomial coefficients of a bounded temporal history of carry fields rather than a stationary digit collar. Digit bounds, actual leading positivity, c_0=0, c_w=g and the reconstructed row symmetrization must all be enforced; if they hold, the ordinary column division is unique and exact. For F output, palindrome iff every carry is zero: at mirrored positions i,j, equality of digits implies c_i-c_j=10(c_(i+1)-c_(j+1)), hence both differences are zero; with c_0=c_w=0 this propagates to all cuts (c_1=c_w=0 and c_i=c_(i+2)). The converse is immediate. For G output the exact palindrome test is
(1-z)Q_t+E_t-J_(w+1)E_t=0.
The full physical nonpal condition can therefore be tested entirely from carry history. This is an equivalence for genuine trajectories, not a constructed infinite trajectory. A forward-closed carry-history language with a genuine positive root and exclusion of both tests has NOT been found. This remains the next constructive obligation; do not mistake the finite-memory reduction for an existence proof.

## 8. Reproduction and scope

Independent deterministic Python checks (seed 196966964): 120 random actual decimal seeds with initial widths 2..64, background periods 2..9 and 150 clocks each; 18,000 exact integer reverse-and-add/normalized-background transition identities checked, 16,954 six-F centered-mod64 reconstruction windows checked. The random test chooses an actual periodic background carry fixed point at each clock. These tests are only consistency checks for the algebra; the proofs above are independent of their sample size. The companion checker is phase-adaptive-carry-memory-check.py.

No Lean or lake executable was available in the chat runtime. No kernel verification of this checkpoint is claimed. No Work/Codex was used. The existing PeriodicRayVirtual blob was read directly. Serotine registration was refused with AGENT_LIMIT, so the note is preserved directly in the repository. P196 remains unresolved.
