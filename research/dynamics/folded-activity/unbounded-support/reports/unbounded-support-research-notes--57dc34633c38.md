# Unbounded folded activity in every indefinitely continued decimal reverse-add orbit

**Statements.** Let n_0>0 and n_(t+1)=n_t+rev(n_t) be the ordinary decimal operation, continued also when its input happens to be a palindrome. At every row take genuine unpadded width L, ordinary folded sums q_i=a_i+a_(L-1-i), i=0..floor(L/2)-1 (digits indexed from the LSD), and if L is odd its true single center digit d. Then:

1. The number of strictly positive ordinary folded sums q_i is unbounded along this infinite trajectory. In particular the digit sum and the number of nonzero ordinary decimal digits cannot stay bounded.
2. More strongly the number of **nonextreme ordinary folded sums** 1<=q_i<=17 is unbounded along the trajectory.

These are global structural results, NOT assertions that any orbit avoids palindromes. Statement 1 and digit-mass unboundedness are already consequences of the existing original `DecimalUnboundedMass.digitSum_unbounded_after` in `P196.Foundations.LychrelDigitSums`; the new result is statement 2, unbounded nonextreme ordinary folded support. They exclude every fixed-spacing positive sparse factor semiconjugacy requiring bounded residue digit masses, without any graph width cap.

The proof below uses ordinary decimal arithmetic. Its finite local identities have an independent exhaustive checker in unbounded integers, and 99,991 literal one-step replays are diagnostics. The accompanying `UnboundedNonextreme.lean` is a second proof directly on the full symmetric original finite column word (therefore including the true center). Exact source blob 90652777fbfd23478f095eef8dc9f4318ca3a7e5 independently passed strict Lean 4.19 and official lean4checker. Its `numeric_active_unbounded_after` theorem quantifies over every positive original numeric seed, every bound and every starting time. The actual ordinary count is `wordSum (active (columnSum d L)) (L/2)`, verified by the original canonical representation and the symmetric full-to-half bound. All printed endpoints use only standard axioms.

## 1. Physical columns and true fold

For each ordinary input pair q_i let l_i be the incoming carry at its low (LSD-side) physical column and h_(i+1) the incoming carry at its high (MSD-side) column. Then its emitted digits and outgoing carries are exactly

    u_i = (q_i+l_i) mod 10,     l_(i+1) = floor((q_i+l_i)/10)
    v_i = (q_i+h_(i+1)) mod 10, h_i = floor((q_i+h_(i+1))/10).

All carries are bits and l_0=0. The true width grows by one exactly when h_0=1, and otherwise stays fixed. Growth adds a leading digit 1. For a flat clock the next ordinary q'_i=u_i+v_i. For a growing clock, q'_0=1+u_0, and at interior ordinary positions 1<=i<m (m=floor(L/2)) the next q'_i=u_i+v_(i-1).

At an even source L=2m, l_m=h_m (they are the same physical carry). If it grows, the new true single center is v_(m-1). At an odd source L=2m+1, the center emission w=(2d+l_m) mod 10, h_m=floor((2d+l_m)/10). On a flat clock w is the new true single center; on a growing clock (next even length 2m+2) the final ordinary pair is q'_m=w+v_(m-1). These formulas follow directly by aligning the actual output digits after appending the genuine leading carry. In particular they do not posit a fictitious terminal column.

Because n>0, rev(n)>0 even with trailing zeros, so n strictly increases, its width is nondecreasing and unbounded along any indefinitely continued trajectory. We can discard finitely many initial rows so that width >=4 and q_0>0 at every row below.

## 2. Positive-support result: ancestry of a long ordinary zero run

Suppose an ordinary input pair emits u_i=v_i=0. If q_i=0, all four port carries l_i,l_(i+1),h_i,h_(i+1) are zero. If q_i>0, the two positive sums producing emitted zero must each be exactly 10: thus q_i is 9 or 10 and both outgoing carries l_(i+1),h_i are one. Two adjacent such zero-emitting input pairs cannot be one zero and one positive. A positive pair immediately to the left sends low carry one into the zero pair, and a positive pair immediately to the right sends high carry one into the zero pair; both contradict the zero pair's ports.

Assume at most S ordinary positive q cells on every row, for some finite S>=1. Call a run of ordinary zeros NONTERMINAL if to its inner side there is a nonzero ordinary q or (in an odd row) a nonzero true single center d. Otherwise its maximal ordinary run is a terminal suffix. This distinction expressly counts a nonzero center even though it is not an ordinary pair.

**Flat step.** In any output zero run [a,b], every corresponding input pair emits both digits zero. By the preceding carry conflict all these source pairs are zero or all are positive. In the latter case its length is <=S. In the former case there is a source zero run containing [a,b].

**Growing step.** An output zero run [a,b] has a>=1 (new head sum is positive). If it is nonterminal, all involved input ordinary indices a-1,..,b exist: in odd->even growth the added final ordinary index m cannot lie in a nonterminal run ending there, and in even->odd growth the last ordinary index is m-1 as in the source. In an output run of length ell=b-a+1, the input pairs a,..,b-1 emit both digits zero. If ell>S+1, there are more than S such pairs, hence they are all source zero. The two edge equations extend this inherited block by both edges. At a, zero input/emission gives l_a=h_a=0; the equation u_a+v_(a-1)=0 forces v_(a-1)=0. If q_(a-1)>0 it must equal 10 (its high incoming carry h_a=0), which sends low carry one into q_a, contradiction. Thus q_(a-1)=0. At b, the adjacent all-zero block gives l_b=h_b=0; u_b=0 then forces q_b=0 or10. The latter sends high carry one into q_(b-1), contradiction. Thus q_b=0. The source contains a zero run [a-1,b] of length ell+1.

There is no hidden creation of an inner nonzero center behind these ancestors. If the inherited source zero block belongs to a terminal zero suffix beginning at s, then at every input ordinary index j>=s+1 all emitted digits are zero: the previous zero pair supplies low carry zero, and the high carry is zero backward through the zero suffix from the true center equation (odd d=0 or the true even carry equality). The suffix's own center emission, if odd, is zero. On flat the output is zero beyond s+1; on growth it is zero at ordinary indices >=s+2, and the even->odd new center v_(m-1) or the odd->even last pair w+v_(m-1) is also zero. These conclusions hold when the source suffix contains at least two ordinary cells, which it does for every inherited large run above. The inherited large output run ends at b>=s+1, so all positions strictly inside it toward the actual center, including the terminal position, must be zero. Therefore an output large NONTERMINAL run cannot inherit from a terminal suffix. (Short suffixes cannot be ancestors of large runs.)

Take K=max(S+1,L_initial), with the initial width measured after discarding the finitely many small rows. Every initial run has length <=K. Inductively a nonterminal zero run longer than K would have to inherit a nonterminal zero run of equal or greater length by the flat or growing argument. Impossible. This yields a uniform bound on every nonterminal zero gap.

There are at most S positive ordinary positions plus possibly one nonzero true center. Since q_0>0 and all nonterminal zero gaps have length <=K, all positive positions are within a fixed distance, e.g. B=(S+1)(K+1)+3, from the head. At sufficiently large widths and all later times the true center is zero if single, and q_i=0 for every existing ordinary index i>=B.

Let D=n mod 10^B and E=rev(n) mod 10^B. E>0 since its LSD is the genuine nonzero leading input digit. Choose width large enough that position B is deep in the common zero band in input AND next row. Its source digit and its mirror are zero, its next actual digit is zero, so the incoming carry from the low B columns is zero. Equivalently D+E<10^B, and D'=D+E>D. Thus D strictly increases forever but is always an integer below 10^B. Contradiction. This proves statement 1, with no assumption on palindromes.

## 3. Dual exact extreme ancestry

Now assume only at most S ordinary NONEXTREME cells on every row; allow arbitrarily many 0 and 18 cells. Choose S>=1. The zero-run argument applies unchanged because its positive BOTH-zero-emitting source pairs are q=9 or10, hence nonextreme. We need the dual ancestry for long output 18 runs.

An ordinary input with BOTH emitted digits 9 is either q=18 with both incoming and outgoing carries one, or q=8 or9 with both outgoing carries zero. (In the former case the raw+incoming value is 19, in the latter 9.) Adjacent such emitting pairs cannot mix the two types: a q18 pair requires a one on its input port from its neighbor, whereas the nonextreme type sends zero. Thus on a flat clock a run of output 18 longer than S consists entirely of input q18.

On a growing clock the same interior alignment q'_i=u_i+v_(i-1) applies. An output 18 run has a>=1 since q'_0<=10. If it is nonterminal (defined below), the involved input ordinary indices a-1,..,b exist for exactly the same parity reason as in Section 2. If its length ell>S+1 the input pairs a,..,b-1 all emit both 9 and must all be q18, as they cannot mix and >S cannot be q8/9. To extend to the edges: at a the incoming and outgoing ports of q_a18 are all one, and v_(a-1)=9 with incoming h_a=1 implies q_(a-1)=8 or18. If it were 8, its low outgoing carry would be zero, contradicting l_a=1. Thus it is18. At b, u_b=9 with l_b=1 implies q_b=8 or18; if 8, its high outgoing carry would be zero, contradicting h_b=1 at the previous q18 pair. Thus q_b=18. This is the dual source run of length ell+1.

For type t=0 or18 call an ordinary maximal run terminal only if every deeper ordinary position is type t AND (if the actual width is odd) the true center digit equals t/2. Any opposite extreme OR nonextreme single center is therefore an inner separator. In particular an ordinary 18 suffix followed by center d=0 is NONTERMINAL.

If an inherited source 18 block belongs to a terminal 18 suffix beginning at s, then at input indices j>=s+1 the previous18 supplies low carry one, and the high carry one follows backward from the true terminal: in even width l_m=h_m=1; in odd width d=9 and l_m=1 give center emitted digit9 and h_m=1. Thus all deep input pairs emit both9. Exactly as for zero, the flat output is 18 beyond s+1; the growth output is 18 at ordinary indices >=s+2, with the actual even->odd new center9 or odd->even last pair18. The inherited long run cannot become nonterminal by hiding ANY other true center. The zero case has already been proved.

An 18 prefix is harmless for this inference. On growth the output head is <=10. On flat, q'_0=18 requires q_0=9 and h_1=0, from the true head equations. All source pairs corresponding to an output 18 prefix emit both9; by the nonmixing result they must all be nonextreme q8/9 (since the source head is 9). Such a prefix has length <=S. Initial width supplies a finite bound for any initial prefix.

Consequently, with K=max(S+1,L_initial), induction shows **every nonterminal extreme run** (either zero or18, including a possible high head prefix) has length <=K. An output run longer than K would inherit a source run at least as long, and a source terminal ancestor cannot yield a nonterminal output. Long growing ancestors that start at index0 are just high head prefixes, already bounded. A zero head prefix is impossible.

## 4. Counting transitions and ruling out either permanent extreme tail

Bound the number of directly adjacent ordinary extreme transitions 0|18 or18|0. On flat, the zero-side cell of each such boundary has an incoming carry1 from its high neighbor: at a 0|18 boundary the high-side incoming carry to zero is1; at 18|0 its low incoming carry is1. Its next raw sum is 1 or2 (the other incoming carry is a bit). One next nonextreme cell can be assigned at most two of these boundaries. Thus there are at most 2S such boundaries on a flat clock. On growth, the corresponding next q' at the shifted boundary is exactly9: for 0|18 it is low emission8 from 18 (low incoming0) plus high emission1 from0; for 18|0 it is low emission1 from0 plus high emission8 from18 (high incoming0). Distinct such boundaries give distinct ordinary output indices, so at most S on growth. These arguments apply to all ordinary boundaries, including head-adjacent and penultimate-ordinary ones.

There are at most 3S+1 maximal ordinary extreme runs: a run starts initially, or after a nonextreme cell (at most S), or after the opposite extreme (at most 2S). All except a possible terminal run have length <=K by Section 3. Since there are at most S ordinary nonextreme cells, all positions up to the beginning of a terminal run are bounded in total by (3S+1)K+S. At sufficiently large widths a terminal run must exist; otherwise the entire ordinary word fits within that fixed bound.

Fix B=(3S+1)K+S+4. On all sufficiently late rows q_i is a single uniform terminal type t in {0,18} at every ordinary index i>=B, with matching true center d=t/2 when odd. Increase the starting time to ensure B+3 is an ordinary input/output index. The type cannot change from one row to the next: at a fixed deep index B+2 the local emissions come from adjacent pairs of that same type, with both carries 0 for zero or 1 for18 (the neighboring uniform pair forces the respective incoming carry). The exact flat/G output formulas give the same q at that index. Hence the whole late terminal type is permanently zero OR permanently18.

For permanent zero, the proof at the end of Section 2 applies. For permanent18 use the genuine central decimal digits 9. At the fixed low block boundary B, the source raw sum is18 and the target actual digit is9. The incoming carry from the low B columns MUST be one, since 18+0 emits8 and 18+1 emits9. This statement is at a fixed physical index in the sufficiently deep common uniform band, not a guessed carry port. With D=n mod 10^B and E=rev(n) mod 10^B, it means D+E>=10^B and

    D'=D+E-10^B < D,

because E<=10^B-1. The nonnegative integer D cannot strictly decrease forever. This excludes the permanent18 case. Statement 2 follows.

## 5. Scope, check and application to sparse commuting factors

Both contradictions apply even if the ordinary trajectory passed through one or more palindromes. They give no proof of a decimal Lychrel number. They are unconditional all-width, all-calendar support-growth results, not finite lower bounds.

For a fixed positive spacing p and a sparse positive repunit factor P_k=sum 10^(pj), carry-free multiplication of C by arbitrarily many copies requires the sums of digits of C in every residue class mod p to be <=9 (once k exceeds the finite support span). Such a condition along every C-iterate would bound its total digit sum by 9p, impossible by statement 1. This eliminates the proposed carry-free bounded-root transfer for every spacing, not merely p=3. Multiplication with carries and other arithmetic coalescences remain open.

The companion checker enumerates all 76 legal single-column triples (q,l,h_next), all 1,444 physically adjacent ordinary pairs, both extreme output types, their growing left/right inherited-edge constraints, matching true terminal suffix ports, extreme-transition births and the actual high-prefix gate. It also checks the genuine folded update/width/center formulas on 99,991 literal inputs (diagnostic only). Reproduce: node unbounded-folded-activity.js . The checker is only supplementary; the independent full Lean theorem above is the formal result.

### Earlier narrower residue result

The independently replayed p3 bounded-residue mass graph (JS exact blob 32d62ce18a74d2d68d188ea498762ee4c7b68b65; proof exact blob 2d4c26df6bbd4408277f9988bd1d3915dc183933) is retained as scoped earlier work. The general theorem supersedes its nonexistence conclusion without a finite graph.
