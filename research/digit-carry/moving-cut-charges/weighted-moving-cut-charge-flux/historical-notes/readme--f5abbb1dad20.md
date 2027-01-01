# Signed moving-cut carry-charge flux and two-stock renewal (2026-12-31 Pacific)

**Status: conditional arithmetic construction; no decimal Lychrel seed found. Not Lean-kernel checked.** Original reverse-and-add, not an alternative normalization. The original definitions are in lean/P196/Foundations/LychrelDigitSums.lean (reverse10, step, orbit, IsLychrel, DecimalLychrelExistence). The twelve-row exterior is from commit 2fc9d0c703f444d666b487bfc129c7d5a1207022, independently replayed here. This is not another fixed-center P34/p9 collar search: the inner word is independent, may have a different spatial and temporal period, and the junction can move with signed drift on *any* clock. The experimental calendar is still GFFF; other calendars are not excluded.

## Exact moving-cut law

Use folded coefficient q_i = digit_i + digit_(N-1-i), with actual decimal width N. At a cut i in the pair region, A_i is the incoming low carry and B_i is the outgoing high carry (toward the exterior). The emitted low and high digits are

    L_i = q_i + A_i - 10 A_(i+1),
    R_i = q_i + B_(i+1) - 10 B_i.

Carries are bits, digits in 0..9. For actual growth g in {0,1}, the folded image away from the true center and exterior endpoint is

    q'_i = L_i + R_(i-g).

At i=0 and g=1 substitute the actual leading overflow digit 1 for R_(-1). This is exactly ordinary decimal normalization of the symmetric raw column sums.

Define the oriented sum S_f(i,d) = sum_{i<=k<i+d} f_k for d>=0, and minus sum_{i+d<=k<i} f_k for d<0. For an arbitrary integer cut displacement d put

    F_g(i,d) = A_i - B_i - S_L(i,d) - S_R(i,d-g).

For any interval [a,b) fully inside the pair region whose two new endpoints a+d_a,b+d_b stay in that region (and for which the new interval is nonempty), write Q = sum_{a<=i<b} q_i and C = sum_{a<=i<b}(A_(i+1)+B_i). Then the exact identity is

    Q' = 2Q - 9C + F_g(a,d_a) - F_g(b,d_b).

Proof: sum L_i+R_i over [a,b), telescope the incoming minus outgoing carry differences, then change the endpoints of the L sum by d_a,d_b and the R sum by d_a-g,d_b-g. This proves the identity for signed displacements without assuming that stocks grow at every elementary clock. In particular F_1(i,0)=A_i-B_i+R_(i-1), F_1(i,1)=A_i-B_i-L_i. Iteration modulo 9 gives

    Q_T - 2^T Q_0 = sum_{t<T} 2^(T-1-t)(F_left(t)-F_right(t)) (mod 9).

For a centered periodic word of period p with one consistent cyclic carry field, its full-period mass M satisfies M'=2M-18C_circ, since both summands of the folded update traverse all p residues once. Thus (2^T-1) M_0=0 mod 18 for a temporal return. This is a necessary bulk constraint, not a sufficiency claim.

## True centered inner word, exact direct-splice construction

Let N=2m+par, par in {0,1}. If the actual next overflow is g, put e=floor((par+g)/2), par'=par+g-2e. Use inner coordinate y=x-m. An inner bi-infinite q(y) of spatial period p obeys q(y)=q(par-1-y), with q(0) even when par=1. Normalize cyclically with digit l(y) and carry c(y) entering y. Its exact centered update is

    q'_I(y) = l(y+e) + l(par'+e-1-y).

The reflection identity and odd-width true-center evenness are preserved directly. Except for the uniform all-nine raw word, the circular carry is unique: a coefficient not equal to 9 fixes the outgoing carry, then propagate once around. All-nine permits both constant carries, but the image is all-zero or all-eighteen, each fixed under any calendar, so all-nine cannot occur in a nontrivial periodic orbit or itself be a periodic orbit. Consequently selecting the zero-first normalization in the code does not omit a periodic centered-word cycle.

Let O be an exterior-anchored periodic bulk with a genuine finite head; I is the independent centered periodic word. At the old physical cut a, their residues are i=(a-headLength) mod p_O and j=(a-m) mod p_I. The two carries must match:

    A_O(i)=c_I(j), B_O(i)=c_I(par-j).

These are the actual full-word carries at the two symmetric physical joins. On growth, old cut coordinate x=a is the only mixed output cell: its value is L_I(j)+R_O(i-1). For a new cut at a+d:
* if g=1 and d<=0, this cell belongs to the inner word, so require R_O(i-1)=l_I(par-j);
* if g=1 and d>=1, it belongs to the outer word, so require L_O(i)=l_I(j).

Those equalities are precisely flux matching for the elementary d=0 and d=1 cases once carries match. For arbitrary signed d, further require equality of the *next* pure bulk outputs at all reassigned positions x=a+k with d<=k<0 or g<=k<d:

    q'_O(i+k)=q'_I(j+k-e).

No extra condition if those intervals are empty. This is sufficient, not merely a charge screen. Old physical carry fields concatenate through both joins, the actual head fixes the true carry-in and growth, and the true center is a restriction of the full centered symmetric periodic word. Thus ordinary normalization and refolding produce the specified next complete finite word: away from the cut this follows from the respective bulk rules, at the mixed cell from the emitted digit equality, and on reassigned cells from next-output equality. Choose stocks large enough to keep all these cells away from the head and true center.

The exact next state is (t+1, i+d mod p_O, j+d-e mod p_I). Unlike the restriction d<=e, this permits temporary inner depletion or negative outer displacement, including movement on F clocks. Only macro nondepletion is required.

## Integer weighted cycles: constructive closure with two stocks

For a closed walk of T clocks in the finite phase-residue graph, set D=sum d, G=sum g, E=sum e=G/2 (parity closes). Need 0<=D<=E and G>0. Then p_O divides D and p_I divides E-D by residue closure. The counts of both stocks increase by the integers D/p_O and (E-D)/p_I, respectively. An initial reserve exceeding every negative partial stock displacement, plus head/center margin, keeps the full exact splice valid. Since the macro gains are nonnegative, the same reserve works on every repetition. This establishes an all-time *coefficient* renewal if a closed walk is supplied, with actual width increase G each return.

For any strongly connected component of this graph in which every closed walk has positive G, there is such a closed walk iff there is a cycle with 2D-G<=0 and a cycle with D>=0 **in that same SCC**. Necessity follows from decomposing a closed walk into directed cycles and adding the weights. Sufficiency: if either selected cycle meets both bounds, use it. Otherwise let a have D_a<0, and b have 2D_b>G_b>0. Join their starting vertices by fixed paths in both directions, with combined drift D_c and combined growth G_c. For positive integer M use a M D_b times and b -M D_a+c times, with fixed c>0 such that D_c+c D_b>0. The resulting closed walk has constant positive D=D_c+c D_b, and growth G=G_c+M(D_b G_a-D_a G_b)+c G_b growing to infinity. Take M large enough that 2D<=G. This gives an explicit integer walk and handles connector costs; no unjustified convex circulation or requirement of a single feasible simple cycle. The code obtains the two cycles using Bellman-Ford negative cycles, or zero cycles in the tight-edge graph if all cycles are nonnegative.

To obtain an actual positive seed from any finite symmetric raw coefficient word of the indicated form, split each q_i into decimal digits min(q_i,9) at the high side and q_i-min(q_i,9) at the low side. The outermost q_0>0 ensures a nonzero leading digit, and an odd true center uses q(0)/2. Thus the seed has exactly that raw coefficient word. In the present exterior all twelve head rows contain an odd coefficient; whenever n is a palindrome every raw coefficient is twice a digit and hence even. Every phase would therefore be nonpalindromic, including the seed. The splice + weighted walk would give original IsLychrel, not merely an infinite abstract word. The missing object is a compatible closed walk.

## Reproduction and scoped outcome

The C++ search enumerates every even-center symmetric periodic raw word for p=1..8, follows its deterministic 8-clock map to a cycle, then tries all relative phase alignments with the fixed 12-clock exterior (shifts modulo gcd(12, inner temporal period), in steps of 4 to respect GFFF). Every periodic orbit for these p passes an even-center clock. For p=9..14 it uses 10,000 random starts per p with deterministic seed 196. It checks the exact phase-residue graph with -4<=d<=g+4, restricted by equal-output overlap. The graph is not a collar graph and includes displacements on F. Search source has a trajectory cap at 100,000 macro steps (none reached in these runs) and a mixed-walk expansion cap of 10M edges (no warning in these runs).

    g++ -O3 -std=c++17 shift.cpp -o shift
    ./shift 1 8 200000 4
    ./shift 9 14 10000 4
    python3 replay.py

Observed result: no feasible weighted walk.

    p=1 exhaustive inputs=19 visited=19 cycles=6 cap=0 lengths 1:4 3:2
    p=2 exhaustive inputs=19 visited=19 cycles=6 cap=0 lengths 1:4 3:2
    p=3 exhaustive inputs=361 visited=361 cycles=14 cap=0 lengths 1:10 3:2 9:2
    p=4 exhaustive inputs=361 visited=361 cycles=12 cap=0 lengths 1:4 2:4 3:2 12:2
    p=5 exhaustive inputs=6859 visited=6859 cycles=18 cap=0 lengths 1:4 3:8 9:2 17:2 39:2
    p=6 exhaustive inputs=6859 visited=6859 cycles=35 cap=0 lengths 1:16 2:5 3:6 6:2 8:4 9:2
    p=7 exhaustive inputs=130321 visited=130321 cycles=46 cap=0 lengths 1:14 2:4 3:18 10:4 12:4 25:2
    p=8 exhaustive inputs=130321 visited=130321 cycles=26 cap=0 lengths 1:8 2:10 3:2 12:2 15:4
    p=9 random inputs=10000 visited=39607 cycles=43 cap=0 lengths 1:10 2:4 3:9 4:4 9:2 23:2 24:4 27:2 63:4 95:2
    p=10 random inputs=10000 visited=44188 cycles=54 cap=0 lengths 1:4 2:3 3:9 4:1 6:5 7:4 8:4 9:2 10:2 17:2 26:4 27:4 39:2 64:2 78:2 114:2 116:2
    p=11 random inputs=10000 visited=110604 cycles=38 cap=0 lengths 3:5 4:2 5:4 7:1 9:2 21:2 23:2 37:4 51:2 90:4 103:2 153:2 217:2 237:2 303:2
    p=12 random inputs=10000 visited=121226 cycles=58 cap=0 lengths 1:12 2:8 3:2 6:9 8:7 9:2 12:2 14:1 20:1 32:2 36:2 40:4 60:2 332:2 336:2
    p=13 random inputs=10000 visited=329641 cycles=39 cap=0 lengths 1:1 21:1 23:4 33:1 36:2 45:2 49:2 56:2 57:2 59:4 75:2 97:2 101:2 109:2 387:2 521:4 939:2 1725:2
    p=14 random inputs=10000 visited=392913 cycles=55 cap=0 lengths 1:1 2:6 3:9 4:1 6:2 10:4 12:4 18:2 25:2 26:2 37:4 84:2 114:2 176:2 284:2 369:4 471:4 630:2

Independent replay materialized complete positive integers, used n+int(str(n)[::-1]) and compared all resulting raw coefficient columns against predicted finite rows, including the true center and leading overflow. Output:

    outer checks passed
    exact integer seam replay: 31777 negative cut moves: 1975 nongrowth forward moves: 1958 inner stock borrowing: 2429
    exact oriented carry-flux checks: 2000

No Lean toolchain was available here; arithmetic and graph results are not kernel certificates. The source is a search implementation, not a verified checker. This negative result concerns the one fixed P34/p9 exterior, pure periodic inner words with the stated period coverage, and bounded direct-cut displacement, not variable collars, arbitrary exteriors, all calendars, or decimal existence. The materially useful extension is the signed-overlap splice and SCC-level two-weight walk construction: apply it to independent free-exterior SCC paths and different calendars, not to a repeated fixed-center P34/p9 solver. Serotine registration returned AGENT_LIMIT; no unauthorized bypass attempted.
