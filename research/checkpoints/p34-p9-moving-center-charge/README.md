# P34/p9 moving-center charge and terminal-port factorization

2026-12-31 Pacific. Source exterior: 2fc9d0c703f444d666b487bfc129c7d5a1207022, research/checkpoints/free-exterior-terminal-graph/README.md. Independent arithmetic derivation; no Lean kernel check and no existence claim. This does not repeat bounded collar enumeration.

## 1. All-width obstruction to the 72-clock physical return

Let D denote digit mass. Original reverse-and-add satisfies D(next) = 2 D(now) mod 9, including leading zero deletion in reverse. Phase-zero body 5B481?405 has mass 5+18+4+8+1+15+4+0+5=60. Every 72 clocks the exterior and body phase return, and exactly 18 digits are gained (9 pairs, one stock block). Thus any identical folded cap at both ends would require 60=0 mod 9, contradiction. More generally a return with m complete new p9 blocks requires 60m=0 mod9, hence 3|m and 216|T. All 12 phase body masses are 60,84,69,66 repeated thrice; their gcd with 9 is 3. This holds for either parity, every spatial rotation, every width, and any exact periodic return of the cap, not just a fixed-width search. It does not exclude a 216-clock or nonperiodic moving cap.

Let cut i move one column inward at each odd-to-even growth (consume clock). Local cap digit mass M obeys
  M' = 2M + A - B + gH - e Q (mod9),
where e indicates consume, g indicates growth, Q is the absorbed next-phase pair sum. This follows by telescoping actual carries; H is the new high digit of the local cap before absorption. After 72 clocks M' = M+3 at phase zero. The six successive 12-clock cumulative charge residues for initial cut P34 and even parity are 4,0,1,3,8,3; for odd parity 4,0,0,3,8,3. These are verified independently against the 12 source rows. A three-traversal lift has three distinct residue classes M,M+3,M+6; identifying these caps is invalid. The smallest viable lift has 18 temporal sheets (216 clocks), 54 growths, 27 new pairs, 3 new body blocks.

## 2. Exact mod11 cap moment

Let V be the cap integer modulo 11, indexed low-first, length n with parity p. Before removing a consumed pair the emitted integer has residue
  Y = (1-(-1)^n)V + A - (-1)^n B + g(-1)^n H.
On consume, n is odd and the new cap has even length before deleting the first/last digits. Let l be the removed low digit. Then V' = -Y+l-H. Otherwise V'=Y. Hence F-even V'=A-B, F-odd V'=2V+A+B, even growth V'=A-B+H, odd growth V'=-2V-A-B+l. The even clocks reset the dependence on V; no extra nonzero full-return monodromy follows from this residue alone. At phase zero offset zero the 72-clock terminal residues are 1 (even) and 0 (odd). For an odd cap its folded columns q_j and true center digit d give V = sum_j (-1)^j q_j + (-1)^k d mod11. This is an exact additional candidate check, not an existence certificate.

## 3. Width-independent relative-cut factorization

For a candidate with k folded collar pairs and the parity toggling at G, take T divisible by 216. Index columns j relative to the moving cut, clocks cyclically modulo T. Distinguish G+ (even-to-odd, no consume) and G- (odd-to-even, consume). At cut j use four temporal port vectors S_j=(A_j,B_j,H_j,L_j): two bit carry traces, the prior high emitted digit H_j only on G+, and a demanded low emitted digit L_j only on G-. At the outer cut S_0, obtain A,B,H by walking the published periodic exterior at the actual moving spatial index; on G- set L_0=Q_next-H_old. Thus the consumed pair really equals the next-phase stock label. All digit ports range 0..9.

For an edge S_j -> S_{j+1}, with q_t the actual folded coefficient in this relative column:
  l_t = q_t+A_j(t)-10 A_{j+1}(t)
  r_t = q_t+B_{j+1}(t)-10 B_j(t).
Require 0<=q<=18 and 0<=l,r<=9. Exact temporal transfer:
  F:  q_(t+1)=l_t+r_t.
  G+: q_(t+1)=l_t+H_j(t), H_(j+1)(t)=r_t.
  G-: l_t=L_j(t), q_(t+1)=r_t+L_(j+1)(t).

The G- equation is shifted one spatial column relative to G+: on growth the old high half shifts by one digit, then absorption removes the new outer pair. This is not a fixed-exterior terminal test. Every G- anchors q_t=L_j(t)-A_j(t)+10 A_(j+1)(t). Since consumes are eight clocks apart, every edge label is uniquely reconstructed from the two port vectors with no free q search: propagate from each anchor through its eight clocks and compare at the next anchor. F is simply affine doubling with the prescribed carry flux.

**Exact terminal predicate.** At j=k, every even clock requires A_k=B_k (the physical carry meeting). For each G+ at t, the actual new center is d_(t+1)=H_k(t). There follow three F clocks and the G- clock at t+4, so for s=1..4 put a_s=A_k(t+s), b_s=B_k(t+s). Let a=8a_1+4a_2+2a_3+a_4 and b analogously. Then the entire odd-center segment is equivalent to
  16 H_k(t)+a = 10 b + L_k(t+4).
Proof: center update d'=2d+a_s-10b_s, final emitted central digit is L_k(t+4). Telescoping gives the displayed relation. Conversely Euclidean division with digit remainder uniquely determines the quotient b in 0..15; its four binary digits are precisely the sequential carries (induction by multiplying by 2 and adding the next incoming bit). Thus every intermediate center digit is valid. No artificial center, no omitted seam, no padded leading zeros. This four-clock condition plus even carry equality is sufficient for the physical terminal.

Consequently an exact finite path of these relative-cut ports from S_0 to the terminal predicate is sufficient, at any width k>=1, for cyclic folded cap closure at T (with stock increase T/72). Its necessity follows by taking actual carries/emissions of a valid cyclic cap. This is an unbounded-width reachability formulation and an exact local compression; no path has yet been found.

## 4. Physical safety of any such certificate

The 12 source rows and true exterior carries were independently replayed, including original masks (3492,674,1349). At each step the leading digit is positive: G emits 1, and F phase outputs have leading digit 1,3,5 respectively. A mismatched mirrored pair is already present in the exterior after each of the 12 steps. Zero-based witness indices and (low,high) digits:
  0:(0,0,1), 1:(1,5,6), 2:(0,2,3), 3:(2,3,4),
  4:(0,0,1), 5:(1,5,6), 6:(0,2,3), 7:(2,7,8),
  8:(0,0,1), 9:(1,5,6), 10:(0,2,3), 11:(4,3,4).
The phase-zero prefix contains odd q, so any realizing seed is nonpalindromic. Any q in 0..18 is realizable as a pair of decimal digits, choosing the first leading digit positive. A cap path, once found, gives exact folded state replay for all stock counts: adding copies of the periodic body preserves both cut carry traces and the true leading exterior; exact terminal and growth then follow by concatenation. Iterate the T-clock macro with increasing stock, yielding all-time nonpalindromicity. No such path or Lean formalization is asserted here.

## 5. Core arithmetic verifier (Python)

The following edge/terminal code was tested on all 216 combinations of phase, parity, and spatial offset from the source rows (216 clocks per relative-cut trace); the terminal nibble relation was independently tested on 2560 local h,a,b combinations. The tests are local arithmetic verification, not collar enumeration or Lean proof.

```python
def G(t): return t % 4 == 0

def parity_trace(T,p0,t0):
    p=[]
    for t in range(T):
        p.append(p0)
        p0 ^= G(t+t0)
    return p

def edge(left,right,p0=0,t0=0):
    a,b,h,l=left; aa,bb,hh,ll=right
    T=len(a); p=parity_trace(T,p0,t0)
    q=[None]*T
    for t in range(T):
        if G(t+t0) and p[t]:
            q[t]=l[t]-a[t]+10*aa[t]
    for start in range(T):
        if not (G(start+t0) and p[start]): continue
        for delta in range(8):
            t=(start+delta)%T; nt=(t+1)%T; x=q[t]
            if not 0<=x<=18: return None
            lo=x+a[t]-10*aa[t]; hi=x+bb[t]-10*b[t]
            if not (0<=lo<=9 and 0<=hi<=9): return None
            if not G(t+t0): y=lo+hi
            elif p[t]:
                if lo!=l[t]: return None
                y=hi+ll[t]
            else:
                if hi!=hh[t]: return None
                y=lo+h[t]
            if q[nt] is not None and q[nt]!=y: return None
            q[nt]=y
    return q

def terminal(port,p0=0,t0=0):
    a,b,h,l=port; T=len(a); p=parity_trace(T,p0,t0)
    for t in range(T):
        if not p[t] and a[t]!=b[t]: return False
        if G(t+t0) and not p[t]:
            inds=[(t+j)%T for j in range(1,5)]
            av=sum(a[i]<<(3-j) for j,i in enumerate(inds))
            bv=sum(b[i]<<(3-j) for j,i in enumerate(inds))
            if 16*h[t]+av!=10*bv+l[inds[-1]]: return False
    return True
```

Preconditions: T positive multiple of 216, all A/B entries bits, H/L entries digits on their active clocks, irrelevant entries unused. A terminal path certificate must validate these domains and the true moving outer port. Next constructive objective: solve the 18-sheet port path, with three distinct modulo-9 sectors at 72-clock cuts; do not constrain the three sectors to be identical. A nonperiodic architecture is not excluded. No Lean toolchain was available here.

## 6. Local charge cocycle: exact all-width graph pruning

For any relative port S=(A,B,H,L), define f_S(t)=A(t)-B(t)+H(t) on G+, A(t)-B(t)-L(t) on G-, and A(t)-B(t) on F. The consume term follows because the appended high digit cancels against the absorbed pair's high digit. For every valid edge S -> S' with cyclic label q,
  f_S(t)-f_S'(t) = q_(t+1)-2q_t (mod9).
This follows directly from the three edge equations; no center assumption is needed. Hence at every T divisible by 6 the weighted monodromy
  C_T(S) = sum_(t=0..T-1) 2^(T-1-t) f_S(t) mod9
is exactly invariant under every spatial edge (the cyclic q terms telescope to (1-2^T)q_0). Every terminal has C_T=0: its physical mass is 0 on even clocks and its actual center digit on odd clocks, and the same scalar recurrence holds. This proves the T72 obstruction directly in the relative-port graph, at arbitrary finite width and without enumeration. For T216, prefilter reverse-terminal candidates by C_T=0 and retain distinct M,M+3,M+6 sectors across the 72-clock boundaries. The identity was independently tested on every source phase/parity/offset at T72 and T216 (432 traces). It is an exact necessary condition, not sufficient.

Also, an infinite orbit with fixed relative collar width under the prescribed calendar must eventually cycle: the joint phase, spatial cut modulo9, parity, collar q-word and center digit form a finite autonomous state. Any such cycle must satisfy the same 216-divisibility obstruction. This conclusion does not extend to unbounded relative collar widths.

## 7. Odd-length global mod11 stock compatibility

After any even-length step, original reverse-and-add produces a multiple of 11; at odd lengths N' = 2N (mod11). Therefore every subsequent N remains divisible by 11. At odd phases, let Palt,Balt be alternating sums of the prefix and body; P length 34 is even and B length 9 odd. For cap alternating moment V, the stock parity m gives total moment Palt + V when m is even and Palt+Balt-V when m is odd. A macro adding an odd number of stock blocks and returning the same odd cap requires 2Palt+Balt=0 mod11 and V=-Palt mod11. The exact (Palt,Balt) pairs for t=0..11 are (-11,-22),(-5,10),(-22,-11),(32,2),(31,4),(7,8),(-10,9),(-86,40),(-42,40),(-6,12),(20,15),(6,-12). All satisfy the compatibility condition. Thus mod11 does not rule out the minimal T216 cover; it supplies a precise moment target at each odd phase. No actual terminal path is known from this work.
