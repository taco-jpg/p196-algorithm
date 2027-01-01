# Alternating terminal gate: exact parity-changing two-stock supplier and contact constraint

Status: **all-parameter paper proof, independent arithmetic replay, Lean source candidate only**. No recursive renewal or Lychrel existence proof. Original operation and original folded CompleteStep are unchanged. Companion AlternatingTerminalGuard.lean was published at fddc088796d12dee7f2d4edf759344fd2bf9dbd7; Lean 4.19 is not available in this execution, so no kernel pass is asserted.

## 1. Exact centered-nine grammar, including the true center

Fold from outside inward, with m pairs q_i (0<=q_i<=18), low carry l_i, high carry h_i, and physical center digit c on odd rows. Always l_0=0, l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10), and h_m=l_m on even rows or floor((2c+l_m)/10) on odd rows. Write L_i=q_i+l_i-10*l_(i+1), H_i=q_i+h_(i+1)-10*h_i. A true growth is h_0=1, not a chosen clock.

For an actual odd-to-even G define
    A_i=q_i+h_i-10*l_(i+1)
    B_i=q_i+l_(i+1)-10*h_i
    W_c=2c-9*h_m.
Then exactly q'_i=B_(i-1)+A_i for 1<=i<m, and the actual extra terminal pair q'_m=B_(m-1)+W_c. For a nonnine pair, both carry directions reset to s=0 for q<=8 or 1 for q>=10, and A=B=q-9s in [0,9]. For q=9, matched00 gives A=B=9; matched11 gives A=B=0; opposed01 gives (A,B)=(10,-1), opposed10 gives (-1,10). The true center weight is in [0,9] (c<=4 gives 2c; c>=5 gives 2c-9, independent of l_m).

**Theorem.** For 1<=K<=m, the last K output pairs are all nine iff the last K old pairs have no opposed nine, and their effective weights W_i=A_i=B_i, followed by W_c, alternate with each adjacent sum equal to nine.

Proof: the last output is nine iff B_(m-1)=9-W_c. This lies in [0,9], excluding an opposed nine. Induct backward through the K-1 remaining ordinary outputs: if A_i is in [0,9], B_(i-1)=9-A_i is too, again excluding an opposed nine. The resulting equations are precisely the asserted alternating equations; substitution proves sufficiency. All quantities are the actual physical carries. No padding or independently chosen terminal port. If one wants the entire m+1 output pairs to be nine, also test the actual head q'_0=1+L_0; such a row is not a useful safe precursor to the next high birth, since its next flat result is palindromic.

Corollary: the contributing source suffix has NO identical adjacent raw pair. Equal nonnine pairs have equal integer weights (their doubled weight cannot be nine); adjacent nines have the same physical carries and thus the same weight. In particular neither an inherited 0/18 stock nor an opposed nine stock of length >=2 can be part of this alternating suffix. If a surviving stock ends at index j with its final two raw pairs equal, then K<=m-j. This bound permits the last single cell of that stock at the beginning of the suffix.

For an actual even-to-even F, the exact alternative grammar is simpler: the last K output pairs are nine iff every one of the last K old pairs is in {4,9,14} and l_i+h_(i+1)=1. For a nonnine this follows from q'_i=2*(q_i-10s)+l_i+h_(i+1); for a nine the result is 18-9*(l_i+h_(i+1)). The last source pair cannot be nine because h_m=l_m and a nine transmits the low carry. Among successive nonnines (4/14) the carry-reset signs satisfy s_(j-1)+s_(j+1)=1, using the actual left incoming sign and the terminal sign s_last. A gap of nines between two such nonnines is allowed exactly when their signs are opposed. The flat precursor cannot use any old 0/18 pair in the contributing suffix.

## 2. Necessary stock renewal accounting

The previous neutral-cap-contact-timing.md establishes that the first proper centered high stock of length >=2 after exhaustion needs an EVEN predecessor with a centered matched00 nine suffix (unless inherited). Sharpen this by taking its maximal nine length J: a flat birth creates exactly J proper terminal 18 pairs. An even-to-odd G creates exactly J-1 such pairs with actual center9. Indeed every input nine has both residues9; on G the first one instead pairs with the preceding high residue. The preceding nonnine is <=8 because the incoming low carry to the nine run is 0; its high residue is <=8 because the backward carry from the run is 0. The entire-word case of matched00 nines can only be flat. Thus growth costs one additional unit of the supplier stock. The preceding even row with that nine supplier must itself arise by the physical F or odd G grammar of section 1. This is a calendar-independent, width-dependent test of a proposed collision: an odd G supplier cannot use two adjacent cells of any surviving homogeneous reserve.

This is not a no-go for all contacts: a coupled collision can transform a long interior collar into alternating weights, and the remaining exterior reserve can stay outside the contributing suffix. It identifies exactly what the collision must accomplish, rather than requiring a return to the same P29 cap.

## 3. A port-independent new inner guard at any genuine odd growth

Suppose an actual odd growing exterior prefix P of j>=1 pairs is fixed, with the true backward carry at its right cut h, low carry l and delayed high digit d. Keep P unchanged. Replace the INNER suffix by two nonnine coefficients of weight1, followed by an arbitrary alternating weight strip: first q_j=1+9h, next q_(j+1)=1+9s (s arbitrary); then K-1 weights 8,1,8,1,... each with independent reset sign (q=W+9s). Take the true center weight to be the next alternating weight, choosing c=4 for K odd and c=5 for K even. The first coefficient forces exactly the old backward carry h, so the entire exterior's old carries and ordinary G emissions are unchanged. At the splice the first output is b=d+l+1-h, the next is 2, and the actual terminal output is 9^K, even. The low gate 2 pins the outgoing carry to zero, and the even terminal supplies backward zero. If the next actual clock is F, all K nines become proper centered 18^K. In particular if the original growing head is a nonnine q_0 in 10..17, its new head 1+(q_0 mod10) is <=8, forcing F regardless of the splice. If the actual even intermediate row has at least one high pair, that F is nonpalindromic: its first high pair has index i>=1, the preceding pair has low incoming0 and high incoming1, so its output digits differ. This gives a different physical parity guard compatible with arbitrary old cut ports. It is a constructor for a starting family, NOT permission to insert a guard into a deterministic orbit at collision.

## 4. Explicit two independent stock lengths, genuine FGF ancestry

Here is a compact exterior (not the P29 cap) with a retained opposed nine reservoir and a newly born proper centered high reservoir. Choose any N,K>=1. Put
    W = [1,6,5] ++ [4,5]^N ++ [2] ++ first(K-1, [7,2,7,2,...]).
There are m=2N+K+3 source pairs. Choose the source true middle digit c=8 if K odd, 1 if K even; its effective center weight is respectively 7 or 2. For i>=1 take q_i=W_i+9*t_i with arbitrary binary t_i, and q_0=10. All pairs are nonnine. Hence G is genuine and the head output is 1. Every interior output is the sum of two adjacent effective weights, including the true terminal pair. The exact next two rows are
    G: [1,7,11] 9^(2N) [7] 9^K ; even
    F: [2,15,2] 9^(2N) [15] 18^K ; even.
The intermediate head1 forces F; the first nine stock has opposed10 ports and the terminal stock matched00. The two lengths are independently arbitrary. The output of F has odd coefficient15, hence is safe.

Moreover the odd G source can itself be an actual F output, not an independently selected set of signs. Choose an earlier reset-sign vector e_0,...,e_(m-1), with e_0=e_1=0, e_2=1, e_(m-1)=c mod2; set e_m arbitrarily in {0,1}, e_(-1)=0. Set t_i=(e_(i-1)+e_(i+1)-W_i) mod2 for i>=1. Let b_i=q_i be the resulting odd G source, and define the earlier nonnine pair coefficients
    a_i=10*e_i+(b_i-e_(i-1)-e_(i+1))/2
and earlier true center digit C=(c+10*e_m-e_(m-1))/2. The numerators are even; the residual coefficients are in [0,8] since all b_i in [1,16], b_0=10, and incoming sum in [0,2]. (A b_i=1 cannot have incoming sum2 because of parity.) The earlier center is integral in [0,9] and returns h_m=e_m. Thus the earlier carries are exactly e_i in both reset directions, and the actual F outputs b_i=2*(a_i-10e_i)+e_(i-1)+e_(i+1) and true center c. Its head a_0=5 forces flat. The earlier row has a realizable nonpalindromic positive seed by high digit min(q_i,9) and low digit max(q_i-9,0): head digit5, terminal0. Its F output has b_1=15 (since e_2=1); G output has head pair1; final F output has pair15. Hence all three actual clocks are safe.

The independent repeat cuts in the companion source are (5,2),(11,2). Base N=3, K=7 or8; u,v insert two-cell loops to cover N=3+u, K=7+2v or8+2v, with the actual doubled center coefficient for each row. Carry/delay loop states and insertion outputs were checked independently. The general paper proof covers all N,K>=1.

## 5. Exact replay and failed recursive contact

40 parameter choices (N in 1,2,3,9,17; K in 1,2,3,4,7,8,19,20) passed the direct integer FGF chain including physical fold and nonpalindrome at every row. The two grammar equivalences were compared against actual arithmetic for all one-, two-, and three-pair positive folded words, all true odd center digits, and all suffix sizes <=m in the appropriate F/G parity, totaling 116130 comparisons. These are regressions for the preceding algebraic proofs, not evidence of infinity.

A targeted follow-up on the new exterior was made through 1001 clocks after FGF output for (N,K)=(20,20),(40,40),(40,80). The original proper high stock exhausted at clocks 63,131,264 respectively. The largest subsequent proper terminal high stock was 1,2,1; the largest centered-nine suffix on an actual odd G after exhaustion was 1,2,2. No sampled palindrome, but no recursive renewal. In particular the compact new exterior alone is not yet an exchange. Because it is deterministic, the sign freedom in the supplier cannot be exercised after its initial clock.

Minimal replay (Python standard library):
```python
def fold(n):
    d=list(map(int,str(n)));m=len(d)//2
    return [d[i]+d[-1-i] for i in range(m)],d[m] if len(d)%2 else None
def family(N,K):
    W=[1,6,5]+[4,5]*N+[2]+[7 if i%2==0 else 2 for i in range(K-1)]
    m=len(W);c=8 if K%2 else 1
    e=[0]*(m+1);e[2]=1;e[m-1]=c%2
    b=[10]+[W[i]+9*((e[i-1]+e[i+1]-W[i])%2) for i in range(1,m)]
    a=[10*e[i]+(b[i]-(e[i-1] if i else 0)-e[i+1])//2 for i in range(m)]
    C=(c-e[m-1])//2
    return a,C,b,c
def seed(q,c):
    h=[min(9,x) for x in q];l=[x-y for x,y in zip(q,h)]
    return int(''.join(map(str,h+[c]+l[::-1])))
for N in [1,2,3,9,17]:
    for K in [1,2,3,4,7,8,19,20]:
        a,C,b,c=family(N,K);n=seed(a,C)
        expected=[(a,C),(b,c),([1,7,11]+[9]*(2*N)+[7]+[9]*K,None),
                  ([2,15,2]+[9]*(2*N)+[15]+[18]*K,None)]
        for p,z in expected:
            assert fold(n)==(p,z) and str(n)!=str(n)[::-1]
            n+=int(str(n)[::-1])
```

## Remaining obligation

For a real contact-driven return, find an actual variable clock T and a retained exterior reservoir R such that the coupled inner row satisfies one of the exact supplier grammars, with K' large enough to compensate both reservoir losses (and one additional unit if the subsequent high birth is G). Prove this for an invariant parameter domain and a concrete finite root, not by choosing a new odd guard at every collision. No such identity was found here.


## 6. All-time arithmetic restrictions on a genuine return to the compact guard

This applies to the specific sign specialization in the companion Lean source (only e_2=1 and the required e_(m-1), e_m=0), not the general arbitrary-sign splice. It gives an exact restriction on variable-time recurrence even when the two stock lengths and K parity change.

Write K=2r+1 or 2r+2. The explicit earliest odd folded source a is respectively
    [5,7,17,6,7] [2,7]^(N-1) [1] [8,1]^r ; center4
    [5,7,17,6,7] [2,7]^(N-1) [1,8]^r [5,18] ; center0.
For an odd physical word the ordinary integer modulo11 is the alternating sum of its folded pairs starting with plus, followed by the signed true center. (Both reflected digits have the same sign.) The exact alternating sums of these two rows are
    A_odd(N,r)=5N+14+7r,
    A_even(N,r)=5N+24+7r.
This follows by summing the displayed two-cell loops, not by fitting sampled parameters.

After the first even-width reverse-and-add, the actual integer is divisible by11: reversing an even-width word negates its residue, and reversing an odd-width word preserves it, so zero is subsequently invariant. Thus any future return to the EARLIEST odd source of this specific FGF macro must satisfy A=0 mod11. This applies to both the old and new parameter values once the orbit has actually returned at least once. No such congruence is assumed for an arbitrary initial seed.

The endpoint after FGF has digit mass 34+18N+18K, residue7 mod9. Every actual step doubles the integer modulo9, so a true endpoint-to-endpoint return takes a multiple of six actual clocks, irrespective of the growth calendar. Its total number of growths is exactly G=4*(N'-N)+2*(K'-K), from the actual even widths.

Suppose both reservoir lengths are nondecreasing, with positive total growth, and both earliest odd source rows satisfy the required modulo11 neutrality. Put d=N'-N, s=r'-r.

* Same K parity: d,s>=0, 5d+7s=0 mod11, G=4(d+s). The least positive d+s is 4 (d=3,s=1), since the possible values for d+s=1,2,3 are {5,7}, {10,12,14}, {15,17,19,21}, none zero mod11. Hence G>=16.
* Odd K to even K: d,s>=0, 5d+7s=1 mod11, G=4(d+s)+2. The smallest d+s is 2 (d=s=1), so G>=10.
* Even K to odd K: d>=0,s>=1, 5d+7s=10 mod11, G=4(d+s)-2. The smallest d+s is 3 (d=0,s=3), so G>=10.

There can be at most three consecutive actual growths in any such decimal row: growth sends the head pair q_0>=9 to 1+(q_0 mod10). Heads 1..8 force flat; the longest possible chain is 18->9->10->1. The endpoint [2,15,2]... forces its next step flat, and the target FGF ends flat. Thus if a return uses G growths it takes at least G+ceil(G/3)+1 clocks, and its time is a multiple of six. A recurrent nondecreasing return preserving K parity consequently needs at least 24 actual clocks; a parity-changing one needs at least 18. A pair of opposite parity-changing returns needs at least 36 actual clocks and 20 growths.

These are exact arithmetic and actual-width restrictions on the compact guard, not a proof that any such contact exists. A general alternative sign pattern can change A; do not apply these numerical minima to arbitrary exteriors or sign choices. The recurrence still needs a real coupled contact generating the required two stock suppliers.
