# First-overlap one-clock rank recovery: complete classification

## Scope and definitions

This is an exact algebraic/carry classification for a positive first-overlap state of a disjoint repunit-minus cap. It is not a recurrence proof or a proof of existence.

Write `R_p` for decimal reversal padded to exactly p digits, and F(n)=n+rev(n) for the original unpadded reverse-and-add. If Q=10^p and a disjoint cap D of p digits first crosses Q under the exact cap map D↦Q+D−R_p(D), the first-overlap numeral is

```
N=(Q−1)(Q+E+1)=1 | (E−1)_p | (Q−1−E)_p,
E=D−R_p(D).
```

Assume E>0 (E=0 makes N=Q²−1 a palindrome). E has antisymmetric signed coefficients of length p, each in [−9,9]. In particular, if E is divisible by 10^z, the outer z signed coefficient pairs are zero, recursively using the units residue. Thus its padded ordinary decimal expansion has at least z leading zeros. For exact z=v10(E), E=10^z F_0 with F_0 positive antisymmetric skew of length m=p−2z≥2.

A **disjoint larger-rank representative** means a genuine positive numeral M=(10^r−1)(D_0+1), with D_0 nonzero of length P≤r, at the same true width as the row being considered. Its literal width is r+P; its raw folded prefix of length P is anti-palindromic (paired entries sum to18), followed by ordinary raw18 columns, and doubled center18 if odd. This follows immediately from the two disjoint complementary blocks D_0 and (10^r−1−D_0), with any gap inside the lower block filled by nines. Same-folded implies the same original next integer. The excluded D_0=0 case is an all-nine palindrome.

**Theorem.** No same-folded disjoint representative of rank r>p exists at N itself. At exactly one following actual clock, the only possible larger-rank disjoint folded recovery is a genuine flat clock, at rank p+1, with raw ordinary prefix

```
[10] 9^(p−2) [8], doubled center18.
```

Its next original integer is exactly 11·10^(p−1)·(10^(p+1)−1). The canonical example E=5(10^(p−1)−1) realizes this for p≥3. Other first-overlap E can realize the same canonical output; the theorem classifies the output, not the entire inverse source family.

For the following carry arguments, q_i are ordinary raw pair sums indexed from outermost i=0. l_i is the low carry at cut i and h_i the reflected high carry, with l_0=0; h_0 is the true growth bit. The outgoing low carry is l_(i+1)=[q_i+l_i≥10], high carry h_i=[q_i+h_(i+1)≥10]. For F (flat), the output is

q′_i=2q_i+l_i+h_(i+1)−10(l_(i+1)+h_i).

For G (growth), the new first raw is 1+(q_0 mod10); subsequent pairs are the previous high digit plus current low digit. For odd input doubled center c, the center emits digit (c+l_p) mod10 and h_p=[c+l_p≥10]. The basic anti-carry identity is: if x+y=18 and a+b=1, then [x+a≥10]+[y+b≥10]=1, and the emitted digits sum to9.

## 1. No immediate larger rank at first overlap

Let e_i be the p digits of E from most significant to least and f_i the padded digits of E−1. N has actual width2p+1. Its head q_0=10−e_(p−1), interior q_i=f_(i−1)+9−e_(p−1−i) for 1≤i≤p−1, and doubled center 2 f_(p−1).

Rank p+k (k≥1) would require anti prefix length p−k+1, centered18 tail k−1, and center18. The center forces E last0 and q_0=10. The tail forces f to end with at least k nines, hence E is divisible by10^k; antisymmetry forces e_0…e_(k−1)=0. If p−k≥1, the required last anti-prefix value is

q_(p−k)=f_(p−k−1)+9−e_(k−1)≥9,

but its anti partner q_0=10 requires8. If p−k=0, the one-cell prefix would require q_0=9. Larger k leaves no positive cap prefix. Contradiction.

## 2. Trailing-zero E: one true G cannot recover any larger disjoint rank

Here z=v10(E)≥1, N head10 and doubled center18, so the next clock is genuinely G and has even width2p+2. Let A=E−10R_p(E) and T=10^z. The exact padded reversal identity R_p(E−1)−R_p(E)=Q−11Q/10^(z+1) gives

```
Y=F(N)=11Q²+A Q−A−11Q/T.
Y=10Q H+L,
H=(11Q+A)/10−1, L=10Q−A−11Q/T.
```

Indeed 0<A+11Q/T<12Q/T<10Q: both E and its padded reverse are below Q/T, and A is divisible10^z. These are genuine equal-width blocks H,L of width p+1 (L padded if needed). Set K=L/10, an integer. In LSD order H has digits h_j (this h is a digit, not a carry in the rest of this section), K has digits k_j, padded to p+1; L digits l_0=0,l_i=k_(i−1) for i≥1. Then q′_i=h_(p−i)+l_i. The exact integer identity is

H+K=(21Q−11Q/T)/10−1.

The tail of H has exactly z−1 nines, then a digit equal to the first nonzero digit from the end of E minus1, hence ≤8. L has at least z−1 leading nines, because the positive quantity A+11Q/T has at most p−z+2 digits. Thus ordinary q′ has exactly z−1 terminal18 cells, with the preceding cell ≤17. Any disjoint larger rank must be p+z (anti prefix length a=p+2−z).

### z=1

Full anti ordinary row would require q′_last=17, because q′_0=1. This forces H last digit8 and L leading9, hence E's second-last digit9. Now R_p(E) is between 9Q/100 and Q/10; E<Q/10. Consequently Q≤H<1.02Q, so H begins 10, and .97Q<K<.99Q, so K begins97 or98. H last8, K last1. The sum is

H+K=199·10^(p−2)−1.

All low p−2 digits sum to9 without carries: starting with carry0, a target digit9 cannot have raw sum19. The three high digits therefore imply k_(p−2)=8−h_(p−2).

For each anti pair i,p−i with 2≤i≤p−2, use k_j=9−h_j at the required low indices. Its equation gives

h_i−h_(i−1)+h_(p−i)−h_(p−i−1)=0.

Thus h_i−h_(p−1−i) is constant from i=1 through p−2, forcing h_1=h_(p−2). But q′_1=0+1=1, whereas q′_(p−1)=h_1+k_(p−2)=8, not17. Contradiction. Here p≥4 follows from nonzero E and its outer zero pair.

### z≥2

Anti prefix head1 requires its last value17. Since H's first digit after the LSD nines is E's first nonzero digit from the end minus1, this forces that E digit9. Then A<0, and

11Q/10−10^(p−z) ≤ H < 11Q/10,

using A/10>−Q/T and integrality. In particular H's leading two digits are10, and h_(p−z)=9.

The next anti position q′_1=0 (H second digit0, L tens0), so its anti partner q′_(p−z)=18. Put K0=p−z−1. It follows that h_z=k_K0=9.

Now H+K has digit word 20 · 9^(z−2) · 88 · 9^K0, of digit mass9(p−1). Anti prefix length a and terminal z−1 eighteens require total digit mass of Y (equivalently H plus K digit masses) equal 9(p+z). Thus H+K has exactly z+1 decimal carries. Its low K0 columns are target9 and cannot carry beginning from carry0. The only possible remaining carries are exactly the z+1 positions K0,…,p−1, so all occur. This forces h_K0=9 (first high target8, incoming0, outgoing1, hence raw18), h_(K0+2)…h_(p−2)=9 (target9 with both carries1), and h_(p−1)=0 as already established.

For inner reflected anti pairs i,j≥2 with i+j=a−1, put D_k=h_(k+z)−h_k. The low complement h_j+k_j=9 gives D_k+D_(K0−k)=0 for 1≤k≤K0−1. Hence

Σ_(k=0)^K0 D_k = D_0+D_K0 = (9−9)+(0−9)=−9.

The sum telescopes to top z digits h_(p−z)…h_(p−1) minus low z digits h_0…h_(z−1). The latter total 9(z−1)+8; the former is h_(p−z)+9(z−2). Therefore h_(p−z)=8, contradicting the earlier bound h_(p−z)=9.

## 3. E with nonzero LSD b: the flat branch

The first-overlap center is c=2(b−1)≤16. A flat subsequent recovery must again have center18, forcing c=8,l_p=1, hence b=5. The initial head is5 and the interior i=1,…,p−1 obeys

q_i=9+e_(i−1)−e_(p−1−i), q_i+q_(p−i)=18.

The actual head is flat; l_1=0,h_p=0 (center emits9). The last strict interior symbol must be high, since l_p=1 and nines only pass a carry; its reflected first strict symbol is low, so h_1=0 and output head10.

If this first strict symbol is not immediately at i=1, the final ordinary source symbol is9 with opposite low/high carries1/0, hence q′_last=9. Neither a terminal18 nor the required anti partner8 is possible.

Otherwise first and last strict interior symbols are at1 and p−1. Starting with l_1=h_p=0, the first reflected strict-low/high pair has complementary outgoing carries; the anti-carry identity propagates the complement l_i+h_(p−i+1)=1 for every i≥2. The flat formula then gives q′_i+q′_(p−i)=18 for 2≤i≤p−2, while the exceptional pair q′_1+q′_(p−1)=17 (the initial incoming pair sums0 rather than1). Thus the last output cannot be18; only larger rank p+1 is possible, whose entire ordinary row must be anti-pal about p−1.

Comparing the two anti axes forces q′_1,…,q′_(p−2) constant. If p≥4 an interior reflected pair gives constant9; for p=3 the exceptional pair with the outer partner8 gives q′_1=9 directly. Consequently q′=[10]9^(p−2)[8],c′18.

The antisymmetric signed perturbations from the baseline all-nine prefix here are +1 and −1 at its outer/inner ends. The original unnormalized symmetric sum is exactly (10^(p+1)−1)(10^p+1+10^(p−1)−1)=11·10^(p−1)(10^(p+1)−1). The example E=5(10^(p−1)−1) has source interior [4]9^(p−3)[14], so the canonical output is attained.

## 4. E with nonzero LSD b: the growth branch

Only b=1 can grow (head9); all b≥2 have head≤8. Here c=0. Genuine G requires h_1=1. The shifted anti interior as above has first strict high and last strict low (otherwise h_1=0); l_p=0. The new head is10. The new last ordinary pair is the last source high output plus center output0, hence ≤9. Thus larger disjoint rank only p+1, with full anti ordinary row requiring new last8. A trailing 9 would give9; thus the last source ordinary is strict8, first reflected ordinary10. New q′_1 is0 (high head emits0 and low source10 emits0).

The outgoing carries of this first reflected strict-high/low pair are complementary, and the anti-carry identity propagates as in section3. Each high digit of source i≥1 pairs complementarily with the low digit of its reflected source p−i≥2 (for i≤p−2); similarly for the low/high reflected pairs at i≥2. The G formula therefore gives q′_i+q′_(p+1−i)=18 for every 2≤i≤p−1. Comparison with the required anti axis p forces q′_1,…,q′_(p−1) constant, but q′_1=0 contradicts the reflected sum18. No recovery.

## Replay and conclusion

The companion JS checks small signed coefficient vectors using literal original integer arithmetic, not arbitrary clocks. The exhaustive small test is independent corroboration only; the classification above is all-parameter. It does not prove any recurring cap or rank transfer. In particular longer overlapped contacts and all-time safety remain open.
