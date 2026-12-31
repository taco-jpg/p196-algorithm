# Centered-18 renewal gate, true parity, and unit-mod-99 physical births

**Status: PAPER PROOF; independent COMPUTED controls. Not Lean-verified.**
Original decimal reverse-and-add throughout. No claim of reachability from 196, of an infinite renewal cycle, or of an original DFA obstruction. The supplied peer commit IDs 06a9d7ae67bbc10659b10e93d85c1f8dbdfd7982, dd1a3fda41e5ff40c61860247e6fbad3e3fcb992, and 32d9840c3ebeac4fdbca972e3042c2d1b323fd7e returned GitHub 422 (no commit found) during this work. Inspected main 3d82f5974a0e60b930378ba087905debaaff0829, original FoldedCarryTransducer/Definitions.lean blob 7742b0b922e0e2de96fa9fba46253f11d211bac2, Orbit196ModularResidues/Orbit196Mod9.lean blob 0b5acdf691be44fd25402945dc57eb79c57e7f54. The prior centered maximal-run theorem is documented in reports/bands/constant-runs/centred-renewal-and-companion-absorption.md; the new focus is inverse renewal, true terminal parity, and residue-compatible physical renewal constructions.

## Exact inverse gate

For canonical positive integer n of width L, use units-first digits d_i, raw symmetric coefficient p_i=d_i+d_(L-1-i), actual incoming carry k_i (k_0=0), e_i=(p_i+k_i) mod 10, k_(i+1)=floor((p_i+k_i)/10). Write g=k_L; append e_L=1 if g=1. F means g=0, G means g=1. Let R(n) be the maximal length of a centered interval of literal digit 9, or zero if absent. Positive R is equivalently the length of the full centered raw 18 interval, including the actual odd center if present.

**Theorem.** If R(T(n))=r>=3, where T is original reverse-and-add, then the source has a centered interval of length r+g, either:

* all raw coefficients 18, or
* all raw coefficients 9, with actual carries 0 throughout that interval including both ports. The latter necessarily has even source width.

Proof: Put b=(L+g-r)/2. If g=1 then b>=1 because the new leading digit is 1. The symmetric old interval J=[b,L-1-b] has length r-g>=2. Every normalized digit in J is 9. Along J the only (raw, incoming, outgoing) triples are (9,0,0), (8,1,0), (18,1,1). Thus the carry is nonincreasing. A raw 8 could occur only once and by reflection only at the unique center. Since J then has odd length >=3, its immediate left and right neighbors would be 18 and 9 respectively, contradicting reflection. There is no raw 8; J is uniformly 18 with carry 1 or uniformly 9 with carry 0.

If g=0 this is the asserted interval. If g=1, the additional high output digit e_(L-b) is 9. In the 18 case its raw value is 8 or 18; the former is impossible because its mirror p_(b-1)=8 would force k_b=0. Hence it is 18, extending the raw centered interval at both ends. In the 9 case its raw value is 9 (incoming carry 0); the mirror p_(b-1)=9 must have incoming carry 0 because k_b=0. This extends the uniform 9 interval, with both ports 0. An odd source has an even raw center coefficient, excluding the 9 case. QED.

In particular, any birth R(n)=0, R(T(n))>=3 is an even-width matched-00 complementary-nine birth. If the source maximal centered raw-9 interval has length s and both ports 0, its exact new centered-18 length is s-g: carrying gives the lower bound, and any larger centered interval would contradict the inverse gate and maximality. An odd source with no reservoir can create only a reservoir of length at most two.

For completeness, while R(n)=s>0, the exact recurrence is R(T(n))=s-1 on G; on F it is s with entry carry 1 and max(s-2,0) with entry carry 0. Indeed an old maximal interval [a,L-1-a] emits nines except possibly e_a=8. On F an extension would include e_(a-1)=9, which, since p_(a-1)<18, forces k_a=0, a contradiction with e_a=9. On G an extension would include both e_a and e_(L-a), requiring k_a=1 and p_(a-1)=p_(L-a)=8, again forcing k_a=0. If a=0, the extra leading digit 1 excludes an extension. Singleton/length-two cases follow from the same endpoints. This recovers the positive-stock drain, not an exclusion of births.

## Exact preceding F phase

If an actual even-to-even F step outputs a suffix of k ordinary folded coefficients equal to 9, every corresponding true source edge has raw q in {4,9,14}. With (low,high) carry state and the original F emission, the entire output-9 edge graph is:

    00 --4--> 01 --14--> 11 --14--> 10 --4--> 00
                 9 loop                 9 loop

The graph follows directly from (q+l)%10+(q+b)%10=9, which forces l+b=1 and q=4,9,14. True even terminal state is 00 or 11, so the last edge is 4 or 14. Give 00,01,11,10 potentials 0,-1,0,1. Each 4 edge decreases potential, each 14 increases it, and 9 loops preserve it. The terminal potential is 0, so #14-#4<=1 on this suffix. If the actual source has at most K coefficients below 9, its suffix has at most 2K+1 non-9 coefficients, and all remaining 9s lie on genuine opposite carry loops. When k>2K+1 it contains an opposite-nine run of length at least ceil((k-2K-1)/(2K+2)). This is a true-terminal phase-specific necessary condition, not an assertion of a common exterior/inner connector.

## Two-growth physical renewal: odd singleton -> empty -> arbitrary odd stock

Write folded words (ordinary coefficients; optional center). Let 10<=a<=18, 10<=b<=17, m>=0, and put A=a-9, C=b-9, B=A+C. Assume B>=10. Take the literal odd-width source

    W0 = ([a,b,9] ++ [18,9]^m; 18).

Realize it by high-side digits min(q,9), low-side digits q-min(q,9), and actual central digit 9. All actual carries after the first source column are 1, including through the 9 columns. Thus its first step is G. From the original transducer (or ordinary carrying) the complete output is

    W1 = ([A,B,C] ++ 9^(2m+1); none).

In detail, first three emitted pairs are A,B,C. The q=9 entry produces delay 0, low/high 11; each following (18,9) pair emits (9,9), returns to delay 0 and ports 11. The true odd center 18 emits the extra terminal pair 9. No projected or virtual center is used. W1's terminal complementary-nine block has actual 00 ports since C<=8, so the inverse-gate converse applies.

If a<=17, the next step is F with exact output

    W2 = ([2A+1,2(B-10),2C+1] ++ 18^(2m+1); none).

If a=18, the next step is G with exact output

    W2 = ([10,C-1,2C,9+C] ++ 18^(2m); 18).

For the F formula the low-first normalized digits are
[A,B-10,C+1] ++ 9^(4m+2) ++ [C,B-10,A+1].
For the G formula they are
[9,C-1,C+1] ++ 9^(4m+2) ++ [C,C-1,0,1].
These are complete ordinary integer transitions. Consequently the maximal centered lengths are (1,0,4m+2) on G,F, and (1,0,4m+1) on G,G. The source's last ordinary q is 9 even when m=0. The displayed non-18 boundary coefficients establish exact maximality.

All three literal integers are nonpalindromic. W0's realization has unequal first or second mirrored digit pair (b<=17). W1's leading digit is 1, low digit a-10; in the a=11 exceptional case compare the second digits, then the third digits if b=11. W2's outer digits are A and A+1 on F, 9 and 1 on G. Each folded row has at most two ordinary coefficients below 9: W0 has zero, W1 has at most two since B>=10, and the F output cannot have both 2A+1 and 2C+1 below 9 because A+C>=10. The G output has only two possible low coefficients.

**Actual seed residue compatibility.** For any odd-width realization of W0, modulo 11 the alternating sum of the raw ordinary coefficients plus the signed center digit gives

    n0 = a-b-9m (mod 11).
    n0 = a+b (mod 9).

For a=18 choose b in 10..17 representing any desired unit modulo 9, and m=5(a-b) mod 11 + 11j for arbitrary j>=0 (least nonnegative representative). Then n0 is divisible by 11, has the chosen unit modulo 9, and m is unbounded. Reverse-add always doubles modulo 9 and preserves divisibility by 11 (reversal is +/- identity modulo 11). Actual 196 reaches 7436 at age 3, divisible by 11, and remains divisible by 11; its modulo-9 cycle is 7,5,1,2,4,8. Thus every actual late modulo-99 phase is realized by these G,G births with the correct two subsequent residues. This is not actual 196 orbit membership. For G,F under B>=10, the same construction covers the unit phases 1,2,4,5,7.

## A second, preceding-F family with all seed residue phases

Let 5<=a<=8, 10<=b<=14, m>=2, D=b-10. Use the literal even source

    W0 = ([a,b] ++ 9^m ++ [4]; none).

The actual carries on the central 9^m source are opposite; the final q=4 closes the true even terminal to 00. Direct carry normalization gives low-first digits of the first and second outputs:

    [a,D] ++ 0^m ++ [5,4] ++ 9^m ++ [D,a+1]
    [2a-9,2D+1] ++ 9^(2m+2) ++ [2D,2a-9,1].

Thus the full folded steps F,G are

    W1 = ([2a+1,2D] ++ 9^(m+1); none)
    W2 = ([2a-8,2a+2D-8,9+2D] ++ 18^m; 18).

The exact centered lengths are 0,0,2m+1. The middle 9 block has genuine 00 ports, because 2D<=8 resets. Each row has at most two ordinary coefficients below 9. Realize W0 with high outer digit a-1, low outer digit 1; other splits as usual. The first source is nonpalindromic; W1 has outer digits a and a+1; W2 has unequal outer digits unless a=5, in which case its second or third mirrored digit pair differs.

Its residue mod 9 is a+b+4, covering all six units. To impose any mod-11 value, freely split the first two raw-9 pairs (indices 2 and 3 from the units end), changing their low digits from 0 to x,y and high digits from 9 to 9-x,9-y. Since the source width is even, this changes the actual integer by 2(x-y) mod 11. The choice x,y in 0..9 covers every mod-11 residue and leaves W1, W2 unchanged. Hence this family also realizes all six late seed modulo-99 phases.

## Consequence for cofinal actual recurrence and remaining gap

In any actual positive integer orbit with unbounded centered-18 lengths, every positive-stock episode terminates: original T strictly increases the positive integer, hence there are infinitely many width increases; on each such increase positive R loses one, and on F it cannot increase. Therefore unbounded R forces arbitrarily large *births*, not merely one stock transported to cofinal late rectangles. All sufficiently large births require true even-width matched-00 complementary-nine sources of unbounded length by the inverse gate. This is a necessary property of actual 196 if the stated pure-inner-18 cofinal model holds.

The constructions establish that parity, bounded local low count, and seed mod-99 residues alone do not exclude such renewal gates. In particular the preceding G phase can contain an alternating (18,9) matched-11 stock rather than a homogeneous opposite-nine stock. They are finite exact all-parameter orbit segments, not examples satisfying a global literal LowBound assumption indefinitely. No claim of actual 196 reachability is made. Unary pumping in a true even matched-00 nine suffix preserves its physical ports and mod-9 residue, but this only yields renewed centered stock, not an unsafe contact without a further argument. The unresolved obligation is an actual-seed restriction on unbounded matched-00 renewal sources, or an original accepted pumped continuation that reaches Bad; the pure periodic limit alone supplies neither.

## Independent reproduction

Run the following with Python 3.11+; these finite controls are not the proof of the arbitrary-width identities above. Tested 144 G,F/G,G controls and 100 F,G controls, including widths in the thousands, all with full original decimal integer reversal and all three rows checked.

    import sys
    sys.set_int_max_str_digits(0)
    def fold(s):
        return ([int(s[i])+int(s[-1-i]) for i in range(len(s)//2)],
                2*int(s[len(s)//2]) if len(s)%2 else None)
    def step(s):
        return str(int(s)+int(s[::-1]))
    def center9(s):
        if len(s)%2 and s[len(s)//2]!='9':
            return 0
        i=0
        while i<len(s)//2 and s[len(s)//2-1-i]==s[(len(s)+1)//2+i]=='9':
            i+=1
        return 2*i+len(s)%2
    def controls(s,t,u):
        for v in (s,t,u):
            assert v!=v[::-1]
            assert int(v)%11==0
            assert sum(x<9 for x in fold(v)[0])<=2
        assert int(t)%9==(2*int(s))%9
        assert int(u)%9==(2*int(t))%9
    phases={0:set(),1:set()}
    count=0
    for a in range(10,19):
        for b in range(10,18):
            A,C=a-9,b-9
            B=A+C
            if B<10: continue
            for j in (0,1,9,90):
                m=(5*(a-b))%11+11*j
                q=[a,b,9]+[18,9]*m
                hi=[min(i,9) for i in q]
                lo=[i-h for i,h in zip(q,hi)]
                s=''.join(map(str,hi+[9]+lo[::-1]))
                t=step(s); u=step(t)
                assert fold(s)==(q,18)
                assert fold(t)==([A,B,C]+[9]*(2*m+1),None)
                g=int(a==18)
                expected=([10,C-1,2*C,9+C]+[18]*(2*m),18) if g else (
                    [2*A+1,2*(B-10),2*C+1]+[18]*(2*m+1),None)
                assert fold(u)==expected
                assert (center9(s),center9(t),center9(u))==(1,0,4*m+2-g)
                assert len(t)==len(s)+1 and len(u)==len(t)+g
                controls(s,t,u)
                if int(s)%3: phases[g].add(int(s)%9)
                count+=1
    assert count==144 and phases=={0:{1,2,4,5,7},1:{1,2,4,5,7,8}}
    def even_source(m,a,b,x,y):
        hi=[a-1,9,9-x,9-y]+[9]*(m-2)+[4]
        lo=[1,b-9,x,y]+[0]*(m-2)+[0]
        return ''.join(map(str,hi+lo[::-1]))
    units=set(); count=0
    for m in (2,3,20,100,1000):
        for a in range(5,9):
            for b in range(10,15):
                d=(-6*int(even_source(m,a,b,0,0)))%11
                if d>5: d-=11
                s=even_source(m,a,b,max(d,0),max(-d,0))
                t=step(s); u=step(t); D=b-10
                assert fold(s)==([a,b]+[9]*m+[4],None)
                assert fold(t)==([2*a+1,2*D]+[9]*(m+1),None)
                assert fold(u)==([2*a-8,2*a+2*D-8,9+2*D]+[18]*m,18)
                assert (center9(s),center9(t),center9(u))==(0,0,2*m+1)
                assert len(t)==len(s) and len(u)==len(t)+1
                controls(s,t,u)
                if int(s)%3: units.add(int(s)%9)
                count+=1
    assert count==100 and units=={1,2,4,5,7,8}
    print('244 exact literal controls passed')

**Verification limitation:** Lean 4.19.0 was not available in the execution container and network DNS resolution for the Lean release failed. No Lean declarations or axiom receipts are registered; no checker or original definitions modified. This is one compact paper-proof checkpoint for independent review.
