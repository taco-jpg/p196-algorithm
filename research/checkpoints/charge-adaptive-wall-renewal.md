# Charge-adaptive mixed-wall renewal: exact lift and obstruction

2026-12-31. Status: PAPER PROOF (not Lean-verified); finite profile checks and seam experiments COMPUTED. No decimal Lychrel seed established.

Sources: primitive mod-9 calculation blob afa83814061e9b563562e82264ed380a103bd32e; complete T54 p3/p5 profile data blob 8720735730e78a7a6dc734382accaf7bac9898a5. The latter explicitly has trueReps=false for its head proposal. This checkpoint does not treat that head as physically certified.

## 1. Exact integer lift, including the exterior and center

Let m=floor(L/2), q_i the sum of reflected digits indexed from the exterior, and z the actual center digit if L is odd. Set l_0=0, l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10). At the true center h_m=l_m for even L and h_m=floor((2z+l_m)/10) for odd L. The actual growth bit g=h_0. Put a_i=q_i+l_i-10l_(i+1), b_i=q_i+h_(i+1)-10h_i; these are genuine output digits.

For F (g=0), q'_i=a_i+b_i. For G (g=1), q'_0=a_0+1 and q'_i=a_i+b_(i-1) for 1<=i<m. If old L is even, the new center digit is b_(m-1). If old L is odd, the new last pair is q'_m=2z+l_m-10h_m+b_(m-1); the new row is even. For F on odd width the center digit becomes 2z+l_m-10h_m. These formulas are for m>=1. All other formulas below use these original clocks, not arbitrarily chosen clocks.

Define P_i=sum_(0<=j<i) q_j. Then exact telescoping gives

F: P'_i=2P_i-l_i+h_i-9 C^F_i,
C^F_i=sum_(1<=j<=i) l_j + sum_(0<=j<i) h_j.

G: P'_i=P_i+P_(i-1)-l_i+h_(i-1)-9 C^G_i,
C^G_i=sum_(1<=j<=i) l_j + sum_(0<=j<i-1) h_j, for 1<=i<=m.

In the odd G case these also hold for i=m+1 after extending q_m=2z and l_(m+1)=h_m. F holds for 0<=i<=m. At G i=0 use P'_0=0 rather than a fictitious exterior. Proof: sum the actual a and b digits. The exterior 1 in G exactly cancels -h_0. No reduction modulo 9 is used.

For the infinite interior wall, choose integer primitives Q and C with increments q_i and l_(i+1)+h_(i-g). Let A_0 Q(i)=2Q(i), A_1 Q(i)=Q(i)+Q(i-1), J_g(i)=-l_i+h_(i-g). Then

Q'=A_g Q+J_g-9C

has exactly the correct next increments. For a wall asymptotic to periodic left/right profiles, transport their reference primitives by the same equation. Define Delta_Q as the right constant offset of Q relative to its reference minus the corresponding left offset; define Delta_C analogously. Because A_g doubles constant offsets and J_g agrees on the tails,

Delta_Q'=2 Delta_Q-9 Delta_C.

Thus over T actual clocks,

Delta_Q(T)=2^T Delta_Q(0)-9 sum_(t=0)^(T-1) 2^(T-1-t) Delta_C(t).

If the reference primitives are re-normalized to zero at the origin after a clock, add the provisional right reference value at zero minus the provisional left reference value at zero. A moving origin likewise requires the exact reference translation correction. The lift is not a free control: Delta_C depends on physical carries.

## 2. Concrete failure of charge-only control

Take the genuine even decimal seeds

- 69909884240000010110 -> 71010884244248901106
- 69955884240000000110 -> 71055884244248856106

Their folded rows are respectively [6,10,10,0,10,8,8,4,2,4] and [6,10,10,5,5,8,8,4,2,4]. Both have mass 62, equal prefix primitive at every cut outside their two-column seam, and identical incoming seam ports (l=1,h=0). Both have actual g=0 and true even center. Yet the first successor digit mass is 70, the second 88: exact carry totals are 6 and 4, respectively, by s(n+rev(n))=2s(n)-9C_total. Therefore the same integer primitive offset, stock phases and incoming seam ports do not determine the carry correction, even in a true finite decimal row. Charge alone cannot specify the macro transition. This is a counterexample to sufficiency of the charge abstraction, not to all charge-decorated grammars.

## 3. Bounded isolated stock theorem (arbitrary actual clocks)

Fix positive periods p,r and uniform bounds H,C,W for the exterior, center collar, and intervening wall. Consider a genuine orbit whose folded pair-sum row at every clock has a fixed-size H-column head, an exact p-periodic stock, a wall of at most W columns, an exact r-periodic stock, and a fixed-size C-column central collar, plus its genuine parity and actual center digit. Both stocks must remain long, e.g. at least B=4(p+r+10) columns, and each cyclic profile must contain a symbol other than 9. Assume the two periodic profiles at a given clock are distinct as infinite words, even after independent shifts (otherwise there is no genuine separating wall). Use the first disagreement with the left periodic continuation and the last disagreement with the right continuation to fix the wall boundaries, clamping the right boundary at the left if their matching regions overlap. A common factor of length lcm(p,r) would force both continued periodic words identical; thus any ambiguous overlap has bounded length.

Theorem: the normalized finite state of this orbit is ultimately periodic. For each sufficiently late period of the state, the changes of both stock lengths are fixed integers. The actual growth calendar also repeats. In particular no nonperiodic sequence of renewal choices or macro velocities can be obtained from a bounded isolated wall simply by allowing the exact integer charge to vary.

Proof:
(1) In a periodic stock with at least one non-9 symbol, the carry at a cut is reset by the first non-9 in the relevant direction. Indeed q<9 forces carry 0 and q>9 forces carry 1 regardless of incoming bit, whereas q=9 passes the bit. This bounds the range of dependence into a stock by its period. The central boundary uses the exact center rule from section 1.
(2) Pump k whole periods strictly inside either stock, leaving at least two periods on both sides of the cut. Incoming and outgoing carry bits coincide before and after the inserted copies, since the stock has a carry reset, and every inserted copy has the cyclic physical carry profile. All columns outside this insertion have unchanged a_i,b_i, up to reindexing. The exterior h_0 and hence actual g are unchanged; width parity and the true center are unchanged. For F the output q row is the old output with k periods of the updated stock inserted. For G the same holds because its single-neighbor formula agrees on the periodic buffer at both sides of the cut; the exact newborn center formula is unchanged up to reindexing. The inserted output has the same period, whether minimal or not. This is a commutation identity for the original step, not a formal calendar imposed on a finite row.
(3) Store the head, both periodic profiles including their phase relative to the adjacent collar, canonical wall word and its two phases, center collar, parity and center digit, and the stock lengths modulo M=lcm(p,r). There are finitely many such states. Two long rows with identical state have a common shorter row formed by retaining the shorter stock length on each side. The other two are obtained by pumping whole multiples of M. The common shorter row is still long and is realizable by genuine digits: every q is in 0..18, q_0>=1, and the center/parity are genuine. The exterior digit can be chosen nonzero; q and the center uniquely determine subsequent q rows. Part (2) shows that the next normalized states agree and the actual stock increments agree. Canonical wall recovery commutes with the pumping: transformed stock profiles are determined on their untouched interiors, and the first/last disagreement is confined to the interface neighborhood. Distinct periodic tails ensure it cannot move into an inserted block merely by an ambiguous common factor. The hypothesis applies to the actual successors, not to an arbitrary choice of interface.
(4) The finite state follows a deterministic partial map (on states actually encountered while the hypotheses hold). Pigeonhole and induction give an eventually periodic state trajectory and a fixed net increment for each stock on its period. Nonnegative lengths over infinitely many repetitions force each net increment to be nonnegative. The sum of increments is half the number of growth clocks in the repeating period, because parity returns and the head, wall, and center collar sizes return. This completes the proof.

Scope: this does NOT rule out an unbounded wall, stock collisions, unbounded head/center collars, new bulk periods, or a periodic normalized construction. It also does not establish any actual state cycle satisfying the original exterior and center. It identifies exactly why simply adding an unbounded integer charge as a steering variable does not enlarge the deterministic bounded isolated dynamics. A genuinely nonperiodic renewal of this kind must leave at least one hypothesis infinitely often.

For T54k of the supplied profiles, if the stock phases return, the common wall displacement d obeys d=12k-15j. The known mod9 obstruction additionally gives 9|j. With both stocks indefinitely isolated, their net changes are d and 12k-d, so 0<=d<=12k. Hence any cycle with both stocks strictly growing needs j>=9 and 12k>135 (k>=12). This is only a necessary condition; it neither supersedes additional exterior constraints nor claims a T648 cycle.

## 4. Exact safety reduction for the supplied 54-clock bulk data

Independently replayed all 54 profile transitions for both p3 and p5 against the physical formulas in section 1 (cyclic interior carries). All 108 transitions matched and all computed digits were 0..9. The calendar has 24 growth clocks. The longest common factor of the two cyclic profiles at matching clock phase, allowing arbitrary rotations, is 2; the longest run of 9 in either profile is 2.

At a physical F clock, any carrying column anywhere rules out a palindrome: if output is palindromic then a_i=b_i, so l_i-h_(i+1)=10(l_(i+1)-h_i). Each difference is in {-1,0,1}; hence both sides vanish. Starting l_0=h_0=0 forces all paired carries zero, and the true center cannot generate a carry either. In particular a q_i>=10 or an odd center with 2z>=10 excludes palindrome. At a G clock a local inequality a_i != b_(i-1) at any genuinely interior column excludes palindrome.

With both stocks intact and enough buffer for a full interior period, these tests cover 51 of the 54 clocks. Only zero-based clocks 20,25,38 (all F) remain. Their p3/p5 profiles are:

20: [2,6,6] and [7,8,2,8,7]
25: [4,8,4] and [5,5,2,2,2]
38: [6,2,6] and [8,8,8,4,4]

A physical head, wall or true center must provide a carry at these three phases. The source head proposal is not a certified witness. Conversely, a certificate with exact stock closure and those three additional carry witnesses would have all intermediate palindrome exclusions (after checking the initial seed separately).

## 5. Exploratory seam experiment, not an all-time theorem

Used the exact doubly-infinite interior operator with the fixed supplied T54 calendar; tested the 15 bare joins (all independent phases of p3 and p5, zero initial collar). At every clock computed actual two-directional carries using the periodic tails as boundary conditions; recomputed cyclic profiles from the same arithmetic; extracted the first and last disagreements. No normalized translating cycle was found before the defect width exceeded 1500 in any of the 15 runs. The crossing clocks in lexicographic phase order (x,y), x=0..2, y=0..4, were:

2148,2126,2144,2129,2141;
2168,2171,2180,2135,2144;
2160,2151,2137,2125,2136.

These are finite interior observations only. In particular the fixed calendar need not be realizable by a genuine finite head. They are evidence to pivot away from bare seams, not a proof that all seams expand.

Reproduction algorithm (zero-based absolute coordinates; tail arrays rotated by x,y initially):
- State (a,b,w,u,v), q(i)=u[i mod 3] for i<a, w[i-a] for a<=i<b, v[i mod 5] for i>=b.
- Initialize a=b=0, w empty, u=rot([6,10,10],x), v=rot([2,4,8,8,4],y).
- On each clock g, read q on [a-5,b+5]. Seed its left incoming carry from the nearest preceding non-9 in u and right incoming carry from the nearest following non-9 in v. Compute l forwards and h backwards via the carry equations. On [a-4,b+5] compute q'=a_i+b_(i-g). Update both infinite profiles using the same cyclic rule.
- Canonical a' is the first mismatch to the updated u on that window, b' is max(a',1+last mismatch to updated v). The five-column guard is sufficient because the tail 9-run bound is 2; exterior matches were checked at both window ends. Normalize by a' (rotate profiles accordingly) for cycle detection, including clock phase t mod54. Stop at width>1500 or 2700 clocks.
- All finite profile and seam computations used exact small integers; the explicit seeds above were checked with BigInt addition and digit reversal.

## Remaining obligation

A useful alternative is a collision-driven two-stock return: use the exact pumping identity only on isolated legs, then solve a finite true-boundary interaction at depletion and find a replenishing cycle or an inductively closed family of interaction states. This is a distinct mechanism from choosing arbitrary velocities by charge. It still needs a genuinely nonempty physical return, actual head/center checks, and the three critical F carry witnesses. No such return has been found here. A Lean 4.19.0 formalization/kernel replay has not been performed. No claim of decimal Lychrel existence.
