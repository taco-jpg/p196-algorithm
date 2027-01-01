# Nonaligned alternating-block repunit jumps, exact F and G families
2027-01-01. Analytic checkpoint, no Lean replay, no all-time witness. Reuses supplied scalar-body obstruction blob b4626facc16abb8045098515a675b0419ac6bfd9; that proof is not contradicted.

## Construction and convention
Let d>=3 be odd, k=3d, k'=4d, L=8d-1. Write source LSD-first as eight d-slot blocks j=0..7, omitting the last (j=7,r=d-1) slot, so true width L. At each ordinary slot r<d-1 use an 8-digit column vector a(r), one digit per block. At special slot r=d-1 use a seven-digit vector Z. Reflection maps (j,r) to (7-j,d-2-r) for ordinary slots and (6-j,d-1) for special slots. All strings below are in increasing j order, not ordinary display order.

Define
    U=00909090, V=80810109, Z=5494500
    l=00010100, h=00101000.
For F use U on even ordinary slots and V on odd. The vector of true incoming carry bits is l on even r and h on odd r. At the special slot the incoming carry is l; outgoing carry in block j is l[j+1]. Initial carry l[0]=0. At the missing top slot l[7]=0, so no growth. The digit identities
    U[j]+V[7-j]+l[j]-10*h[j] = X[j], X=90010998
    V[j]+U[7-j]+h[j]-10*l[j] = Y[j], Y=89901009
    Z[j]+Z[6-j]+l[j]-10*l[j+1] = W[j], W=5449455
are exact (all outputs 0..9 and carries 0/1). Since d odd, paired ordinary slots have opposite parity and all boundary carries match. These identities prove actual ordinary decimal addition for every d, not just a sampled word. Source leading digit 9, trailing digit 0; target leading digit 9, trailing digit 9, but target special slot j=1 is 4 and reflected j=5 is 5. Thus both nonpalindromic, true same width.

Every column of U,V,Z has sum 9 in each residue class j mod 3; every column X,Y,W has sum 9 in each j mod 4. For any d, reduction of decimal value modulo 10^(Kd)-1 groups powers by j mod K at each fixed slot r. Thus source divisible by 10^(3d)-1 with digit mass 27d, target divisible by 10^(4d)-1 with digit mass 36d. Indeed these are minimum possible positive masses for their respective repunit divisors. The quotient's source a=A-1 has width p=L-k=5d-1, NONALIGNED. Body is alternating, not constant. Target has width 8d-1, quotient <10^(4d). Example d=3: 90009010509410989400580 -> 98509509410901490490589.

## Independent nonuniform gauges with exactly the same future
Set Q=(9,0,10,0,10,8,9,8), so Q[j]=U[j]+V[7-j] and each j mod 3 sum of Q is 18. At EACH pair of ordinary reflected slots (r even, r'=d-2-r odd), independently replace U by any integer vector b with
    max(0,Q[j]-9)<=b[j]<=min(9,Q[j]),
    sum_(j=s mod3)b[j]=9 for s=0,1,2,
and replace V at the paired slot by c[7-j]=Q[j]-b[j].
All source digits and residue sums remain valid, and every actual target digit, carry and width is unchanged. At r=0 require b[0]<=8 to keep the top digit 9-b[0]>0; the source endpoints sum to 9 and hence differ. Thus the entire nonempty gauge family coalesces after ONE actual step at the same time into the exact integer target above. This is not merely a folded alias. In particular the independent b choices need not follow any periodic body.

## Growing version
For odd d>=5 retain L=8d-1, Z and k,k'. Use column vectors:
    r=0      U0=18970011; r=d-2 V0=00090909
    r=1      U1=07791201; r=d-3 V1=11978010
    2<=r<=d-4: U on even r, V on odd r.
The carry vectors at r=0,1 are l, B=10100000; at r=d-3,d-2,d-1 they are l,h,S=00000101. In the inner alternating interval use l,h at even/odd r. The four special ordinary transitions (with reflected partner) are
    U0+rev(V0)+l-10B = 08889111
    V0+rev(U0)+h-10S = 11198880
    U1+rev(V1)+B-10l = 18878112
    V1+rev(U1)+l-10h = 21197880.
The special-slot seven outputs are Z[j]+Z[6-j]+S[j]-10*l[j+1], giving 5448455. The final carry S[7]=1 is the actual new leading digit at the missing slot, making the complete special column 54484551. Each of the four source columns has all mod3 sums 9, each of the four target columns and complete special target column have all mod4 sums 9; interior columns retain the F identities. Thus the original G step has true source width 8d-1 and target width 8d, increases minimal-mass exponent 3d->4d. Source endpoints 9,1 differ; target endpoints 1,0 differ. These are positive actual all-parameter jumps, not arbitrary externally chosen clocks.

## Controls and unresolved closure
Exact integer control for F d=3,5,7,9,11,21 and G d=5,7,9,11,31 agreed with the identities, masses, divisibility, widths and both nonpalindrome tests. The proof above uses finite digit identities and arbitrary d, not the controls as premises. F target quotient is a genuine guarded quotient and one further ordinary step is again minimal at exponent 4d in these controls; the subsequent step leaves the minimal-mass class. Testing F source d=3,5,7,9,11,21,31,51 did not find the next d+2 gauge family while its required width was visited; this is diagnostic only, NOT a theorem of nonreturn. Neither F nor G is an all-time recursive macro. Need an actual closure across changing scales, higher-mass bridges, or a bounded-root ancestry construction. No result claimed about arbitrary Lychrel existence. No Lean executable available in this analysis environment; no Lean acceptance asserted.
