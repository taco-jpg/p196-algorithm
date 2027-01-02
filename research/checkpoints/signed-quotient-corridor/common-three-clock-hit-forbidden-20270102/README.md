# Common interior forbidden block for every growing palindrome at time >= 3

2027-01-02. Paper proof, exact finite transition audit, and independently verified Lean 4.19 local arithmetic core. No existence certificate. Read d0c384a524a19522b45249c5908c39fd1d463bca and current fg-binary-target-language checkpoint (including its independently repaired local core); main README still reports unresolved. This extends the FG target language to BOTH possible three-clock calendars, not a staggered wall or a fixed calendar.

**Theorem.** If an original positive decimal orbit reaches a palindrome by a growing step at time >=3, write the target as 11K with K a literal symmetric binary word of length L (the pre-hit width). Then its exterior-to-center half word cannot contain the contiguous block W=00110110010. This applies to every width, either parity, and in particular the divisible-11 sector.

## Exact local derivation

Use the known exact growing-hit criterion: the raw symmetric pair sums of the last input are 11 times the symmetric binary digits of K, with first bit 1 and odd central bit 0. Since a growing step produces leading digit 1, its output has outer raw sum <=10; a growing palindrome requires outer sum 11. Thus the final two clocks are FG, and the final three are exactly FFG or GFG.

For a flat step, let outer carry port p=(u,v), inner port r=(a,b), all bits. Raw pair x in 0..18 produces digits s=(x+u)%10, t=(x+b)%10 provided a=(x+u)//10 and v=(x+b)//10. Define E(p,y) to contain (r,x) iff those equalities hold and s+t=y. The final F in either calendar is scanned against E(z,11*m) for target bit m. This is exactly the earlier FG decoder, not an approximation.

FFG: the simultaneous port is (p,z) in {00,01,10,11}^2. Its next port (r,t) is permitted iff (t,x) in E(z,11*m) and (r,q) in E(p,x) for some q. Both steps have the same width. Every actual trace is a path of this 16-state graph.

GFG: the first step grows, so use (p,h,z), where h is the high-side digit produced by the previous old paired column (initially h=1, the new leading digit). If the old raw pair is q, the old low and high output digits are s=(q+u)%10, t=(q+b)%10 with a=(q+u)//10, v=(q+b)//10. The actual new raw pair is x=s+h, not s+t: reflection shifts by one after growth. The next port is ((a,b),t,z') if (z',x) is in E(z,11*m). This 160-state graph permits all arbitrary previous digits and carries; no spatial periodicity, sign, or head constraints are assumed.

Center detail: if the new width L is odd, the old width L-1 is even and all floor(L/2) target half columns correspond to ordinary old paired columns. If L is even, the old width is odd, and the last target half column uses the old single center digit as its low output. In the G graph allow this column by setting q to twice the old center digit, a=v and b=u; the two computed output digits then agree, and the low output is exactly the actual center digit. The fictitious high output is not subsequently consumed. Thus all actual half columns are covered, including a block ending at the true center. This is a necessary graph relaxation, not an assertion that all graph paths assemble.

## Universal interior exclusion

Start each graph with ALL its ports, so the following result holds anywhere in the half mask. The reachable-set sizes after successive bits of W are:

| prefix length | FFG | GFG |
|---:|---:|---:|
| 0 | 16 | 160 |
| 1 | 11 | 84 |
| 2 | 6 | 44 |
| 3 | 6 | 22 |
| 4 | 6 | 6 |
| 5 | 5 | 3 |
| 6 | 5 | 4 |
| 7 | 5 | 1 |
| 8 | 4 | 1 |
| 9 | 4 | 1 |
| 10 | 4 | 0 |
| 11 | 0 | 0 |

For hand-checkable terminal rows, the FFG port pairs (encoded by concatenating their four bits) at prefix 9 are 0011,0111,1011,1111; at prefix 10 they are 0010,0110,1010,1110. None has a bit-0 extension because its last port is 10. The GFG unique state at prefixes 7,8,9 is (01,0,11). On bit1 the last flat decoder requires x=15, but s+h<=9 with h=0. This eliminates the path. All earlier rows are obtained by the explicit finite formulas above (reproducer checks each). Both graphs therefore reject W independently of the actual prior history. The FFG graph does not need the center condition for rejection; the GFG graph includes the true center as explained.

## Strict new separation, arbitrary finite width

W is not itself forbidden by FG: from 00 it ends at 10. The binary half word H=101 W 1 ends at 00 starting at 00. Its unique FG raw half is [5,10,5,0,0,5,15,9,15,5,0,0,5,10,5]. For each r>=0 append r zeros to H, reflect, and let K_r be the resulting literal even-width binary integer. The corresponding source X_r is decimal
595005999500594 | (2r zeros) | 110000606000010.
Its mirrored raw half is exactly the given list followed by r zeros. Alternating digit sum is unchanged by insertion of an even number of zeros, and is divisible by 11 (direct digit sum check). The last port at H is 00, so the zero extension remains 00 and the actual even center is consistent. The exact FG decoder proves F^2 in the original map here has calendar FG and gives 11K_r. The first input and first output are nonpalindromic (outer raw sum 5 for X, exterior digits 6 and 5 for the intermediate). However 11K_r cannot be reached by a growing step at time >=3 on ANY original orbit. Flat final steps are not excluded.

## Strict exponential improvement over the FG language

Count only binary half continuations allowed by the deterministic FG decoder and avoiding W. Let port order be 00,01,10,11 and positive weights w=(1000000,754878,569840,754878). Enumerate the 8192 binary words of length 13 from each port, reject internal W and undefined FG edges, and sum the endpoint weights. The exact four sums are 1493631330,1129448848,851456030,1129448848. Each is <= its initial weight times (175482/100000)^13, as verified by integer cross multiplication. In any globally W-free word each disjoint 13-column block is internally W-free, so multiplying the nonnegative transfer gives a weighted bound for all lengths by induction. For n=m-1 remaining bits after the compulsory leading 1, write n=13j+r, 0<=r<13. The number of target halves is at most (754878/569840)*2^r*(1000000/754878)*(175482/100000)^(13j) (or use the simpler 1000000/569840 constant). This ignores center acceptance, so is an upper bound for either parity. In particular the exponential base is <=1.75482, strictly below the original FG transfer Perron root, the unique root >1 of x(x-1)^2=1 (approximately 1.754877666). This is a target-language bound only, not a probability bound along the actual deterministic orbit.

## Executed evidence and status

All-port trace exhausted exactly, 32768 weighted word/port checks, 300000 literal positive starts for three clocks (28 FFG and 60 GFG growing hits, all admitted by corresponding actual-head graph and none containing W), 501 explicit divisible-11 strict separation family audits for r=0..500. All passed. The all-width conclusion follows from local graph emptiness and physical alignment, not the finite literal sampling. The author's original local draft was uncompiled because no local compiler was installed. The unchanged mathematical statements and proofs in `Core.lean`, exact blob `e273d3e99340462ee672d9b45cca542840333d68`, now pass independent strict Lean 4.19.0 and official `lean4checker` for all five local endpoints (standard axioms only). The physical width/center embedding, strict separation family, and weighted enumeration-to-count correspondence remain paper/Python only; no original-word Lean adapter or all-time result is claimed. Serotine registration returned AGENT_LIMIT. No Work/Codex or paid credits. No global invariant or finite Lychrel seed. The new common forbidden block is a backward bad-set exclusion valid across variable prior width calendar; to establish existence one still needs an actual global forward construction preserving a witness of this type and excluding flat hits.
