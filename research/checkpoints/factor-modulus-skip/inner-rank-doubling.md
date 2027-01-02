# Inner rank doubling by a fractional-precision reset

This is an all-parameter literal finite transfer, not a Lychrel construction. The arithmetic is verified with true decimal widths, including the normalization at each negative inner block.

Let r>=1, h,g>=0, and put
```
a=2r-1, m=2(r+h), v=3r+h+g, w=v-h=3r+g,
z=v+h+1, u=w+m+z=2v+m+1,
v'=2r+g=v-m/2, m'=2m, z'=v'+1.
```
Let D be the a-digit repunit and A=5D. Choose c with 0<c<10^m and c-1 a true m-digit padded palindrome. Then the actual numeral
```
N = A(10^u+1)+c*10^w*(10^m-1)
```
has literal low-to-high blocks (w,A), (m,10^m-c), (z,c-1), (a,A), and exact width u+a. The gap bounds are automatic under the displayed parametrization. The original reverse digit operation gives
```
R10(N)=A(10^u+1)+(10^m-c+1)*10^w*(10^m-1).
```
Therefore the original step is
```
Y = 2A(10^u+1)+10^w*(10^(2m)-1).
```
The target has exact width u+a+1, i.e. a genuine growth. It has literal blocks (v',2A), (m',10^m'-10^r), (z',10^r-1), (a+1,2A), and exact reversal
```
R10(Y)=D(10^u+1)+10^(w+1)*(10^m'-1).
```
Both N,Y are nonpalindromic. For N, equality to its reversal would require 2c=10^m+1, impossible by parity. For Y, the inner factor gap is too small to cancel the outer repunit cap difference, as certified in Lean. Thus this is a genuine safe one-growth transition: the inner minus rank doubles, but the shift stock v depletes by exactly m/2. No recursive replenishment or unbounded component follows from this transfer by itself.

Independent literal test: 432 exact source/target/reversal/width checks across r=1,2,3,7, h=0,1,5,20, g=0,1,7, with minimal, repeated, and near-full-width palindromic c-1. The independent checker also tested two alternate outer palindromic cap patterns; the Lean theorem is explicitly specialized to A=5D. Maximum checked width 165. The tests are corroboration, not the universal proof.

## Verification
Exact [InnerRankDoubling.lean](InnerRankDoubling.lean) blob 829aa24907b7ce433328abb2e34c17f4aa0df0a5. Independent strict Lean 4.19 and official lean4checker PASS. Five endpoints rank_double, source_width, target_width, literal_rank_doubling and v_depletes have only propext and Quot.sound. No sorry/admit/native_decide or changed reverse-add convention.
