# Exact five-cell moving macro and next contact gate

Status: original integer witnesses and paper arithmetic, finite macro only, no infinite proof. Follow-up to GAUGE.md.

## 1. Concrete moving-cut shield across a G-palindrome and three F-palindromes

Auxiliary source 20000009, folded q=[11,0,0,0]. Insert [0,14,16,0,0] at strict cut k=2, giving [11,0,0,14,16,0,0,0,0]. Real lifted seed 200570000000099009. The eight transitions below are ordinary decimal reverse-add; the listed deletion indices are zero-based positions in the lifted folded coefficient list, not digits. Head and actual center are retained.

t | aux | lift | actual auxiliary palindrome? | delete indices
0 | 20000009 | 200570000000099009 | no | 2,3,4,5,6 (initial chosen cut; other zero aliases exist)
1 | 110000011 | 1101560000000174011 | yes | 3,4,5,6,7
2 | 220000022 | 2206270000000825022 | yes | 3,4,5,6,7
3 | 440000044 | 4411550000001551044 | yes | 2,3,4,5,6
4 | 880000088 | 8813101000002102188 | yes | 2,3,4,5,6
5 | 1760000176 | 17625113000003115376 | no | 2,4,5,6,7
6 | 8470000847 | 84976243000034268047 | no | 2,4,5,6,7
7 | 15950001595 | 159062486000068535995 | no | 2,3,4,5,6
8 | 75460007546 | 758598346000752796946 | no | 2,3,4,5,6

Every listed lifted integer is nonpalindromic. The actual G/F calendar is G,F,F,F,G,F,G,F. At t=5,6 the single decoration splits at a retained coefficient; at t=7 it merges and reanchors. This is a concrete nonstationary physical marker macro, not a finite-horizon inference of Lychrel existence.

The t=8 auxiliary q=[13,9,9,13,0], lift q=[13,9,17,11,18,15,5,9,13,0], both odd center 0. The two retained 9s in the auxiliary emit zero on both sides (p11); the inserted block ends at a low 5, so the low carry into the right retained 9 changes to zero. On the ninth clock the actual auxiliary q'=[4,4,0,4,4,0], lift q'=[4,4,8,10,11,15,11,15,3,4,0], both even. There is no interior 0 to retain, so no strict coefficient deletion projection exists. This is an exact next contact failure, not a palindrome hit of the lifted orbit.

A simpler [0,18,18,0,0] decoration creates post-G [0,9,18,9,0]. At the next three carry-free auxiliary F clocks, its p00 images are [1,9,16,9,1], [3,9,12,9,3], [7,9,4,9,7]. This gives a constructive finite shield from the exact algebra, without choosing a fictitious calendar. The asymmetric 14,16 source above allows additional gauge transfers.

## 2. Stronger gauge relation permitting retained coefficient changes

Let the two actual retained source coefficients differ by D=q_lift-q_aux, and let A_i,B_i be the signed differences of the two actual port carries. At a retained pair:
   delta_x = D + A_i - 10 A_(i+1),
   delta_y = D + B_(i+1) - 10 B_i.
Identical emitted individual digits are equivalent to
   A_i=B_(i+1), A_(i+1)=B_i, D=10 B_i-A_i.
Indeed subtract the two zero digit equations: their bounded difference in [-2,2] is a multiple of 10, hence zero. Conversely these identities give both zero digit differences. The signed gauge transfers by the plain swap (A,B)->(B,A). Along a common retained region the coefficient differences alternate 10B-A and 10A-B, subject to genuine port and digit bounds. In particular a +9 uniform gauge translates a p00 retained region with q<=9 to a p11 region with q+9 while emitting exactly the same digit pairs. A one-sided gauge alternates -1 and +10. This is distinct from coefficient-equal F gauge (negative swap) in GAUGE.md. On F coefficient equality the exact condition is
   2D+A_i+B_(i+1)=10(A_(i+1)+B_i).
On G cross-coefficient equality for consecutive retained source cells it is
   D_i+D_(i-1)+A_i+B_i=10(A_(i+1)+B_(i-1)).
These local rules can be concatenated across actual cut sites, but no assertion is made that arbitrary signed port gauges can be chosen independently of actual carries, or that the gauge is automatically regenerated after a clock. The finite next-contact gate above motivates allowing signed coefficient changes across a retained 9 run, then restoring literal coefficient equality at a later true clock. This is an unclosed research route.

## 3. Sharp local obstacle to isolated high stock born on G

For three successive interior G output sums u,v,w, if u,w<=4 then v<=14. Proof: write v=x_i+y_(i-1). If v>=15, each term >=6. Meanwhile u>=x_(i-1), w>=y_i give x_(i-1),y_i<=4. Thus at both adjacent source cells i-1,i the absolute digit-pair difference is at least2. At any non-nine source cell the difference is at most1, so both source q=9. But adjacent 9s transmit the same ports and emit the same (x,y). In particular x_(i-1)=x_i, contradicting their bounds. This is an exact local statement on physical growth output, not a stationary cap scan.

Combined with README's p00 length-three argument it excludes a three-extra-cell equal-port lift shielding an auxiliary G-palindrome followed by two F-palindromes: to shield both F clocks its same triple must be [u,v,w] with v>=15 and u,w<=3, impossible in the immediately preceding physical G output. General gauge-changing three-cell lifts are not excluded by this argument; no all-time construction for them is claimed.

## Status

An actual Lychrel seed has not been certified. The five-cell macro is evidence that the dynamic gauge model can survive genuine auxiliary palindromes and split/merge contacts; the ninth step is a real failure of exact deletion, not something to suppress. New algebra is provided in GaugeLocal.lean.in as a draft, with no compiler or axiom audit receipt in this environment.
