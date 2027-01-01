# Signed half-block interaction at the actual center

2026-12-31 Pacific. Second, reflection-complement construction attempt. No all-time recurrence or Lean kernel verification.

## Exact physical even/odd identities

All raw coefficient arrays are LSD-first; the full decimal coefficient word is symmetric. Write comp(x)=18-x for raw pair sums, and B=10^m.

Even folded q of length m, reverse(q)=comp(q): let A=sum q_i*10^i = X+bB with 0<=X<B and b in {0,1}. The exact next integer is

    A+B(2(B-1)-A) = (B-1)(2B-A).

If b=1, actual normalized halves are X and B-1-X, no growth, and the next folded row is again anti-complementary. If b=0 and X<=B-2, the actual next integer has low block X, high block B-2-X and extra leading 1. This is a signed -1 correction to the complemented block, possibly propagating through arbitrary zeros. If b=0 and X=B-1, all raw coefficients are 9 by induction on carries, and the next integer is the palindrome B^2-1.

If q_0>=10, growth necessarily occurs, X_0=q_0-10, and the decrement in the complemented high block is local to its first digit. The new odd folded row is [h]++R with reverse(R)=comp(R), h=q_0-9 and true doubled center c=18-2h.

Odd template [h]++R, actual doubled center c, reverse(R)=comp(R), |R|=m: its full raw word is [h]++R++[c]++comp(R)++[h]. Let a=floor(h/10), u=h mod 10, A=sum R_i*10^i, A+a=X+bB, d=floor((c+b)/10), v=c+b-10d. Then the actual high block is obtained from

    Y=B-1-X+epsilon, epsilon=a+d-1.

Its normalized digits are Y mod B, outgoing carry e=1-b+floor(Y/B), final digit before overflow (h+e) mod 10, and physical growth floor((h+e)/10). All follow from exact integer normalization; the signed correction depends on the real center and head, not a prescribed clock.

If epsilon=0 and there is no overflow, the anti-complementary body persists. In the special inherited odd family c=18-2h, 1<=h<=9, epsilon=0 iff h<=4. For such steps

    h'=2h+1-b, c'=18-2h'.

The head at least doubles, so within three such steps h>=5, forcing epsilon=-1. An additional signed residue defect is unavoidable. Ignoring the actual middle carry would falsely suggest perpetual complementary symmetry.

## Genuine mirror-cap experiment

The folded even entry P ++ 9^(n+3) ++ comp(reverse(P)) is initially globally anti-complementary, with its center cap physically tied to its head. For the following P, exact affine replay raised the parameter threshold to make every run comparison valid. Each row through the first stock switch is a genuine nonpalindrome. Independent exact integer replay passed at n=N,N+1,1000 for each family.

| P | N | first switch | actual growth | true center | marked run |
|---|---:|---:|---:|---|---|
| H10 | 12 | 44 | 17 | 6 | 18^(n-10) |
| H9 | 5 | 30 | 9 | 12 | 0^(n-2) |
| H10 ++ 6^6 ++ U | 61 | 165 | 72 | absent | 0^(n-60) |
| H9 ++ 6^6 ++ U | 48 | 150 | 59 | 6 | 18^(n-46) |
| U | 35 | 102 | 46 | absent | 0^(n-33) |

Reproduce from this directory using verify.py:

    from verify import *
    for P in [H,H2,H+[6]*6+U,H2+[6]*6+U,U]:
        d=Domain()
        root=d.normalize(fixed(P)+[(9,(1,3))]+fixed([18-v for v in P[::-1]]))
        r=root; c=None; rows=[(r,c)]; gs=[]
        for t in range(1,1001):
            r,c,g,pal=d.step(r,c)
            gs.append(g); rows.append((r,c)); assert not pal
            _,v,l=marked(r)
            if v!=9: break
        else:
            raise AssertionError("no switch within horizon")
        for n in [d.N,d.N+1,1000]:
            q=expand(root,n)
            num=int(''.join(map(str,[min(v,9) for v in q]+[max(v-9,0) for v in q[::-1]])))
            for i,(rr,cc) in enumerate(rows):
                s=str(num); assert s!=s[::-1]
                fq=[int(s[j])+int(s[-1-j]) for j in range(len(s)//2)]
                fc=2*int(s[len(s)//2]) if len(s)%2 else None
                assert fq==expand(rr,n) and fc==cc
                if i<t: num+=int(s[::-1])
        print(len(P),d.N,t,sum(gs),c,v,l)

The perfect complementary symmetry is insufficient: all five tested mirror-cap families lose their neutral stock. The necessary next target is a variable-duration extinction/regeneration that absorbs the signed defect and uses another stock to retain positive width gain. No closed family was constructed. These are exact original-operation arithmetic identities and checked finite/affine trajectories, not a Lean-certified existence theorem.
