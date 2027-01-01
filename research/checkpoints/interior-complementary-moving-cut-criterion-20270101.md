# Complementary interior cuts: exact re-cutting and physical prefix game
2027-01-01; independent analytic lane. No existence claim, no Lean acceptance.
Baseline source: AntiTwinLift blob a8fe40f709aa481750ff4524f90ba3be4129f9eb (fetched verbatim). Uses its exact comp_walk, robustSafe and physical CompleteStep bridge. This note is a mathematical derivation, not a checked Lean module.

## 1. Physical coordinates and exact insertion
Let q[0..m-1] be the folded pair sums of an actual numeral, indexed outside to center. On its actual clock g, write l[i],h[i] for low/high carry at cut i, u[i]=(q[i]+l[i]) mod 10, v[i]=(q[i]+h[i+1]) mod 10. Thus l[i+1]=floor((q[i]+l[i])/10), h[i]=floor((q[i]+h[i+1])/10), l[0]=0, h[0]=g. F output q'[i]=u[i]+v[i]; G output q'[i]=u[i]+v[i-1], with v[-1]=1. At positive cuts the G delay is v[i-1].
For 1<=a<b<=m, let P=q[a:b], k=b-a, C(P)=18-P pointwise. Exact complementary ports mean l[a]+l[b]=h[a]+h[b]=1, and on G also v[a-1]+v[b-1]=9. Both cuts are already started. Write q=U P V. Insert P C(P) at cut a, i.e. L_a(q)=U P C(P) P V, retaining the true center. The existing complement-walk identity gives P: s->t=twin(s), C(P): t->s, P: s->t, so L_a(q) has the same clock and unchanged terminal as q. Its folded successor is L_a(q'), with the same k and a. The output interval has length k even when the physical center changes. P cannot be all9 since an all9 walk preserves both carry bits. P and C(P) together contain a coefficient >9 and one outside {0,11}; the existing robustSafe bridge therefore excludes a palindrome on the next actual numeric iterate. If such a cut can be maintained indefinitely, the existing complete_numeric_realization/complete_numeric_step induction supplies an actual positive seed (start one iterate later).

## 2. Exact moving-cut equivalence, all widths
For 1<=a<c and c+k<=m, L_a(q)=L_c(q) iff
    q[i+k]=18-q[i] for EVERY a<=i<c.
The center is unchanged on both sides. For adjacent cuts, this follows by expanding the two insertions: P' is tail(P) followed by 18-P[0]. Necessity for arbitrary c follows because L_c(q) agrees with q up to index c+k-1. In L_a(q), indices a+k through a+2k-1 are C(P), and every index >=a+2k is the original index 2k earlier. Comparing indices i+k up to c+k-1, induction gives q[i+k]=18-q[i]. Sufficiency follows by the adjacent identity repeatedly. Thus for fixed k the lift-equivalence classes are EXACTLY the connected components of adjacent starts with q[i]+q[i+k]=18; no remote jump past a violated edge is possible.
Moving the interval right changes P into the twisted rotation (P[1],...,P[k-1],18-P[0]); left is inverse. In particular all9 remains all9 under every permissible re-cut. Length k cannot change between true clocks in this same-clock insertion construction: the lift has exactly 2k extra folded cells, and common physical growth changes both actual numeral widths by the same amount.
Consequently, if the old interval output is all9, no exact moving re-cut can rescue it.

## 3. Autonomous antiperiodic interval arithmetic
For P not all9, its complementary normalization is UNIQUE, without specifying external carries. Let first and last be its first/last non9 entries and cat(x)=[x>9]. Then l[a]=1-cat(last), h[b]=1-cat(first). Propagate each direction using actual carry formulas. This forces l[b]=1-l[a], h[a]=1-h[b]. On G the required outside delay is 9-v[b-1]. These are also necessary for a physical interval: a non9 resets the relevant carry. The F and G interval outputs are therefore two explicit deterministic maps, but applying them alone is NOT proof of physical seam persistence.
D=10^k, M=D+1; X=sum P[i]*10^i, Y=sum P[i]*10^(k-1-i). The outgoing low digit block U=sum u[i]*10^i and high block V=sum v[i]*10^(k-1-i) satisfy U=(X+1) mod M, V=(Y+1) mod M. They lie in [0,D-1]. The missing residue D occurs exactly for all9: the only raw representation of D-1 with coefficients 0..18 is all9, by units modulo10 and induction. For G the shifted high block H=(9-v[k-1])*10^(k-1)+floor(V/10) satisfies 10H=V-9 (mod M). This is an exact arithmetic normalization, not a decimal-radix replacement.
Signed form: p[i]=P[i]-9, alpha[i]=2l[a+i]-1, beta[i]=2h[a+i]-1; alpha[k]=-alpha[0], beta[k]=-beta[0]. Let S be the twisted forward shift (Sx)[i]=x[i+1], x[k]=-x[0]. Then
    2u-9 = 2p+(I-10S)alpha
    2v-9 = 2p+(S-10I)beta
    F: p' = 2p+((I-10S)alpha+(S-10I)beta)/2
    G: p' = (I+S^-1)p+((I-10S)alpha+(I-10S^-1)beta)/2.
These formulas include the true G delay complement.
For odd k let J=sum (-1)^i p[i] mod 11. S acts on J by -1, so all carry terms vanish mod11; F sends J->2J, G sends J->0. Re-cutting multiplies J by +/-1. Hence after the FIRST actual G, every surviving odd-k moving interval is in J=0 permanently. This is an all-width restriction, not a noncollapse invariant.
For k=1, any G gives q'=u+9-v=9 since incoming low and high are equal at complementary ends. Therefore no single-cell complementary interval (fixed or moving) persists in an actual positive orbit. Every such orbit grows unboundedly (rev(n)>=1), hence has infinitely many true G steps. Re-cut equivalence cannot escape all9. This exclusion does not apply to larger intervals.

## 4. Exact sufficient global physical certificate, not an externally imposed clock
Fix K<= initial folded width. Store only actual prefix p in {0..18}^K with p[0]>0 and a lift-equivalence class of cuts a>=1, a+k<=K. For either possible actual inner high carry e=h[K], compute l from 0, h backwards from e; g=h[0] is the ACTUAL guard for that completion. Compute exact next prefix p' using u,v as in section 1. This remains valid when the true center is immediately at K, or further inside, and when width grows. Mark the starts satisfying the full complementary condition, including G delay.
A finite closed nonempty set of (p,k,class) such that for EACH e=0,1 some representative a in class is marked and (p',k,class_of_a_in_p') is in the set is SUFFICIENT for original decimal existence. Proof: realize any member's prefix as a finite even numeral (q0>0 allows a nonzero lead). Follow its actual orbit, using the actual e each step. The first lift is independent of representative; section 1 supplies its exact successor and section 2 permits the next representative. Induct actual numerical realization and robust safety; the first successor is a positive Lychrel seed. No assumption on whether the inner orbit hits palindromes. This is a genuine all-time finite certificate criterion; no arbitrary guard clock and no infinite inner word.
The universal quantification over e is deliberately stronger than actual physical realizability. Empty winning set only rejects this particular robust prefix certificate, not actual cut persistence or Lychrel existence.

Exact finite fixed-point implementation (pseudocode; positions represented by masks of (k,a)):
    expand(p,X) = union of whole twist-equivalence classes meeting X
    good(p,e) = full complementary starts computed from actual prefix formulas
    T(p,e) = next actual prefix
    W0(p) = expand(p,good(p,0)) intersect expand(p,good(p,1))
    Wnext(p) = W(p) intersect
       expand(p, good(p,0) intersect W(T(p,0))) intersect
       expand(p, good(p,1) intersect W(T(p,1)))
    iterate synchronously until unchanged.
W masks are unions of equivalence classes; each iteration is monotone decreasing. Enumerating all prefixes (including leading-zero entries only as unused array indices), all k=1..K-1 and all a=1..K-k, a local C++ implementation gave:
K=4: 50706 -> 5572 -> 479 -> 17 -> 1 -> 0.
K=5: 2002887 -> 265256 -> 33407 -> 3116 -> 312 -> 65 -> 1 -> 0.
Counts are numbers of surviving represented starts, not distinct classes. Local execution only, NOT Lean checked. No robust prefix witness at these two widths. Do not extrapolate.

## Next mathematical bottleneck
Find a physical inductive restriction on e=h[K] (or on a moving boundary) that removes impossible adversarial continuations without circularly assuming the seam. A nonempty closed set using such an independently proved restriction would yield actual existence via section 4. The signed interval maps alone, their cycles, or long safe samples cannot do this. No full closure obtained; no general result for k>=2. Lean executable was unavailable in the current runtime; no checked Lean result or existence claim.
