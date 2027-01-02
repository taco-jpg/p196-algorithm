# Run 24 — exterior obstruction across arbitrary interior masks; alternate lambda=5 pump

2027-01-02. Recovered main README/check.py and Run19/22/23. Issue506 accepted FrozenVectorExclusion explicitly disclaims solution; latest inspected 8312218669 is another lane's obstruction, not existence. Public MathWorld remains open. Serotine registration AGENT_LIMIT. No Lean/lake executable. No existence theorem verified.

## A. An overlooked second cap rules out ALL interior repairs at the old exterior

Run22/23 have another occurrence of the cap 0072 at the END of the first a tape, since b3,b2,b1,b0=0,0,7,2 (b_j=a_(s-4-j)). More strongly the suffix 072 alone kills every compatible recentered G state. Hence changing a6,a7, a8..11, or any bulk pump cannot solve growing ancestry while the outside a0..2, their paired totals, and e1 remain fixed. This is not a repeat of the four-coordinate grid.

There is a sharper analytic necessary gate, independent of all interior choices. Keep s=4k+2, h=(s-4)/2, u=s+1, L=3s-2, a0=10, e0=e2=e_(s-1)=0, e1=1, reflected mask, and folded P_j=9+9e_j+lambda*(-1)^j. Let 1<=lambda<=9, and p=a|(9-lambda,9+lambda,9-lambda)|reverse(a), q=(1+x^u)p. Assume physical signed integration (Run11), exact positive retention (Run16), and actual growing inverse G of some same-next representative. No restriction on e3 or later odd bits or on the rest of a beyond nonnegative physical feasibility. Since q0=10, Y=val(q) has width L+1, leading1 and units0; all preimages have width L and the same raw q (Run19). Thus G begins state (9,0,1) and reads a1,a2,... . Write x=a1, y=a2. Then b0=lambda-1, b1=18-lambda-x, b2=9+lambda-y.

The exact raw lanes at residue1 are (x,10+b1,b0); requirement t1=19 forces min(9,x)>=11-lambda, and q capacity forces b1<=8. G from (9,0,1) only accepts symbols <=9. Therefore lambda=1 is impossible, and x>=11-lambda, x<=9.

**x=9 is impossible for every lambda in this interval, even when e3 changes.** G remains exactly (9,0,1) after a 9, so y<=9. The physical t2=8 at lanes (y,9+b2,b1) forces b2<=8 by lower split capacity, while b2>=lambda>=1. At the reflected overlap 9+b2>=10, the b2 component has outgoing carry0 because b2<=8. Exact positive retention forces outgoing reverse normalization carry Ar1=1. Since a1=9, this requires Ar2=1, hence a2>=9. The G gate forces a2=9; repeat: any first non-9 in the a tape must be <=8 by G, and therefore kills the required reverse carry propagating through the 9-run. If the tape remains all 9, the immediately adjacent p-only center coefficient 9-lambda<=8 resets the reverse carry before entering a, again contradiction. All of a is strictly before true center. This proves the x=9 obstruction without the old fixed e3=0 assumption.

For x<=8 the G state after x is either (x,0,1) or (x+10,1,1); the first cannot advance, so y>=x from the exact G equation. The overlap x+b2 has incoming component carries 1 and 0 (a0=10, b1<=8). Outgoing a1 carry is 0; if b2<=9 its outgoing carry is 0 too. Hence x+b2+1<=9, i.e. b2<=8-x.

- lambda=2: x>=9, already excluded.
- lambda=3: x=8 and y>=8, hence b2<=4, and the preceding gate forces b2=0. The end of the a tape is necessarily b2,b1,b0=0,7,2, universally impossible.
- lambda=4: x=7 or8 and y>=x, so b2<=6. The same gate gives b2<=8-x. The only reflected tails are 0,6,3; 0,7,3; 1,7,3. Each kills EVERY compatible G state by the exact finite local transfer (certificate). No stock or width grid is used.

Consequently **lambda>=5 is necessary** for this entire signed retaining entrance sector to admit growing inverse ancestry. This does not exclude other a0, e1, alternate folded geometry, flat ancestry, or all-time existence.

## B. Constructive pivot to lambda=5: a new compensated pump

Paired even totals are 14, ordinary odd totals13, odd defects4. The combined reflected charge per ordinary pair is 14-13=1, per defect 14-4=10=-1 mod11; one of each compensates exactly modulo11. Choose high word U=(12,10,10,1), reflected complement W=(3,4,3,2). These obey exact stronger port identities (not just congruences):
- G((9,0,1),[6,12,4]) = H={(9,1,0)}.
- G(H,U)=H.
- G(H,[10,2,4]) = K={(2,0,0),(12,1,0),(1,0,1),(11,1,1)}.
- G(K,W)=K.
So all positive repetition counts give the same exact terminal ports. This differs from the old three-pair lambda3 pump and uses independently changed folded totals and a different mask.

Actual finite-support family: k>=1, h=5+4k, s=2h+4, u=s+1, L=3s-2. Choose a[0..h-1]=[10,6,12,4] U^k [10], a_h=2; e1=1 and e_(5+4j)=1 for 0<=j<k, reflect all these bits; all other e=0. Set b_j=9+9e_j+5*(-1)^j-a_j and a_(s-4-j)=b_j. Set p=a|(4,14,4)|reverse(a), q=(1+x^u)p. Fold p modulo x^s-1 gives exactly the specified P_j, so folding q gives the required paired t_j+t_b as in Run17, and physical integration is exact. Initial residue lanes (10,4,4):9; (6,17,4):19; (12,8,7):8; (4,12,2):9; (12,6,0):9. Inside pump the ordinary odd lanes (10,15,2):19; next even (10,14,3):8; defect odd (1,13,4):9; next even (12,3,3):9. At the last even and center (10,5,3):9 and (2,12,4):9. Last two residues (14,4),(4,14):9. All required targets lie in exact split intervals; remaining residues by reflection. All p coefficients avoid 9; each overlapping pair is one high plus low with sum 10..18, or two lows of sum<=8. Thus actual binary carry retention holds in both directions, including central and endpoint overlaps. The seam enters a0=10 so it cannot change the carry at that symbol. Source width L and Y width L+1; fixed source leading10403, Y leading10725, so numerical quotient P>H for both aliases. Residue4 permits the same +/-1 digit move as Run17 with complementary changes; H'-H=10^4+10^(L-5-s)=2 mod9. Literal Y=(10^u+1)P and T(Y)=(10^u+1)T(P), and exact physical signed normalization has full initial borrow and isolated nonuniform spikes e. The recentered transfer holds exactly. Selected original integer tests s22,30 verify both aliases and four safe rows; no universal safety of future clocks is claimed.

However the new exact low terminal port K is killed by the fixed end cap b3,b2,b1,b0=(0,2,7,4), for every positive pump count. This is not an inductive orbit return and no actual growing inverse has been constructed. The cap is before true center, so center closure cannot remedy it. The next task is to connect a new exterior pair-word to H and its reversed complement to K with nonempty end cap and continue through the overlap to the actual G center (outgoing carry c=d on the final paired transition). For this lambda5 pump a modularly balanced boundary modification alone is insufficient; require both physical interval and binary gates and exact port compatibility. Then seek full forward rank/width/quotient renewal. Do not repeat the old lambda3 interior cap repair.

Evidence: run24_check.js commit 8a7095dfb2272b32e676b9fd7d7af76f9551fc22, exact readback blob 040a177d7f315193ca11da1b989376e5e68c824d. Executed local suffix/port checks and two selected original BigInt groups (both aliases) PASS. Analytic necessity and construction as above; no enlarged seed grid, no Lean execution, no existence claim.
