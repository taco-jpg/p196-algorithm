# Run 22 — compensated signed defect pump; universal fixed-cap obstruction

2027-01-02. Recovered current main README/check.py and Run19–21. Issue506 remains open (updated 15:15:32Z, explicit P196_status UNRESOLVED in its root evidence); public MathWorld still conjectural. Serotine join rejected AGENT_LIMIT. No Lean executable available locally. No existence theorem found.

## A. Exact recentered charge and compensation

Use Run19's genuine width-growing inverse G, with state (p,a,b), next (r,c,d), c=floor((r+a)/10), floor((p+d)/10)=b and observed v=r+a+p+d-10(b+c). Let t=p-10a+b, t'=r-10c+d. Direct substitution gives t+t'=v+11(b-a). Thus modulo 11, every two observed symbols (A,B) shift t by B-A, regardless of actual carry choices. For paired folded totals 12 and P (P=15 ordinary, P=6 defect), the reflected pair (P-B,12-A) shifts t by B-A+12-P. The complementary triple (10,3,2) sends t to 9-t mod11. With entrance E_3, m stock pairs and k defects, the terminal charge after the reflected stock is consequently 6-3m+9k mod11. This is only a necessary modular condition; it does NOT establish physical carries or closure. The following exact carry pump realizes the compensation without modular-only inference.

Let E_t be precisely the compatible state sets from Run21. Direct local transition identities:
- G(E_3,[10,12,10,14]) = E_9.
- G(E_9,[10,2,10,14,10,14]) = E_9.
- G(E_9,[10,3,2]) = E_0.
- G(E_0,[1,2,1,2,4,2]) = E_0.
- G(E_0,[1,2,3,2]) = E_0.
The low pump is the reversed complementary pair tape of the high pump (folded odd totals 6,15,15). These are exact sets, not just charges; repeated composition is valid for every k>=1. The first two ordinary entrance pairs are (10,12),(10,14). The high pump uses one defect (10,2), followed by two ordinary pairs (10,14),(10,14). Each pump contributes zero net compensated charge and actually repeats both carry-state sets. This overcomes the entire Run21 reflected-stock drift, not simply one long finite prefix. It is an inverse PORT pump, not an orbit return.

## B. Actual physical signed sources

Set m=2+3k, h=13+2m, s=2h+4, u=s+1, L=3s-2, with k>=1. Use the fixed Run21 exterior prefix and folded center, all even bulk A=10. At odd positions 13,15 set B=12,14, respectively, then repeat 2,14,14 at odd positions 17 through h-2. Remove e spikes at j=17+6l and s-4-j for l=0..k-1, in addition to Run21's fixed omissions. Keep a_h=3, mirrored a_(s-4-j)=9+9e_j+3(-1)^j-a_j, p=a|(6,12,6)|rev(a), q=(1+x^u)p.

For interior odd ordinary B=12 or14, the three physical raw lanes are (B,25-B,2), total27, minimum digit split <=8, maximum >=19; required t_j=19. At the following even residue the lanes are (10,B+2,15-B), total27, minimum <=8 and maximum >=19; required t_j=8. At odd defect B=2 the lanes are (2,14,2), total18, split interval [5,13]; required t_j=9. Its following even residue is (10,4,4), total18, split interval [1,17]; required t_j=9. These cases include adjacency of defect and ordinary stock. At first even entry j12 the fixed lanes are (10,8,0), t=9. At h the lanes (3,13,2) have total18 and split interval [4,14] for t=9. The mirrored residues inherit the complementary split intervals. All other boundary rows unchanged from Run21. Every new overlap consists of exactly one high term plus a low term, or two low terms whose sum is <=8; high sums are in [10,18]. Thus positive retention binary C=(1+x^u)B holds with the unchanged exterior asymmetric 9 condition. The exact Run11 paired-residue realization, unchanged alias adjustment at residue4, and Run21 outer bounds apply: actual n,n'=(10^s-1)H with literal width L, common Y=(10^u+1)P of width L+1, quotient increase, retained Z=(10^u+1)T(P), exact nonuniform signed borrow mask and changed quotient mod9. Selected original integer checks for k=1,3 verify four safe consecutive rows, both aliases, exact recentered transfer and all gates. These checks do not prove all-time safety or quotient digit-count growth.

## C. Universal fixed cap kills every possible growing inverse

The run through the whole high stock, complementary center and reflected stock now survives for arbitrary k; the entrance and exit maps yield E_0. However, the remaining reflected fixed cap starts [0,0,7,2], independent of k. This cap is impossible from ANY compatible G state, not just E_0. Let S contain all compatible (p,a,b), 0<=p<=18, a,b binary, p<=9 if a=0 and p>=9 if a=1. The exact successive sets are:
- after 0: (0,0,0),(0,0,1),(9,1,0),(9,1,1),(10,1,0),(10,1,1)
- after 00: (0,0,0),(9,1,0),(9,1,1),(10,1,0)
- after 007: (6,0,1),(7,0,0),(16,1,1),(17,1,0)
- after 0072: empty.
This is a universal local obstruction to all preceding-stock modifications while this cap is retained, even arbitrary defects and variable carry paths. The cap lies before the true center (s-4-11 to s-4-8), so it cannot be excused by center closure. As in Run19, all same-next representatives of Y have true width L and identical q. No actual growing inverse exists for any such representative. A flat predecessor is not excluded by this cap. No closed renewal or all-time existence result.

## D. Precise next task

Keep the compensated pump, but jointly redesign exterior a8..a11 and e mask / paired totals to eliminate the impossible reflected 0072 cap, preserving exact source split intervals and binary retention. In particular merely replacing the two zero symbols is insufficient if the replacement still cannot feed 72; enforce actual forward and backward G port sets through the full revised cap, then across the remaining p/q overlap and true center. Require actual growing predecessor and eventually a closed forward rank/width/quotient macro. No more stock lengthening with the fixed cap.

Evidence: run22_check.js commit 0c8a20d6b69d889f2981a3384eb2c7f4265ee1d9; fetched main blob a4ef213f950a4860bffcdbaddeba5c198a4c4b0a independently executed again. Seven exact local port identities/exclusions and both selected literal BigInt groups (s50,s74, both aliases) PASS. No enlarged seed grid, no Lean execution. No Serotine post (AGENT_LIMIT).
