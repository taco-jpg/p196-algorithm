# Global scalar quotient gate and arbitrary-length cap transducer

2027-01-01 UTC. **No finite Lychrel witness, no new Lean kernel acceptance.** This is a constructive all-word synthesis attempt, not another local wall or finite-width scan. Read signed-quotient-corridor checkpoints d0c384a524a19522b45249c5908c39fd1d463bca and global-folded-language-20270101, recent native commits through 70bde1897e430dfc492c46e6ba423483b5f35e40, and strictGF recurrent-prefix sources. The current public literature still describes decimal existence as open (https://mathworld.wolfram.com/LychrelNumber.html). Original reverse-add and original existence statement are unchanged.

## 1. A strictly weaker global signed-quotient gate

Let N=11K>0, N'=N+rev(N)=11K', L=width(N), M=L-1. Use the signed quotient normalization b_i of the previous checkpoint, with B=sum_{i=1}^M b_i; C and C' count multiplication-by-11 carries of K and K', including genuine padding; E counts all ordinary reverse-add outgoing carries of N, including terminal overflow. Write s for decimal digit sum. Direct digit-sum normalization gives
  s(N)=2s(K)-9C,
  s(N')=2s(N)-9E,
  s(K')=2s(K)-9(C+B),
  s(N')=2s(K')-9C'.
Eliminating digit sums proves the exact all-width identity E=2B+C'. This proof includes both growth and nongrowth, because the terminal signed carry b_M is included in B and every true additional leading digit in the digit sum.

Here is an elementary independent proof of the exact next-palindrome classification. Put q_i=a_i+a_(L-1-i) for the ordinary decimal source digits. The ordinary carries e_i satisfy e_0=0, e_(i+1)=floor((q_i+e_i)/10), output p_i=q_i+e_i-10e_(i+1), e_L=g, with g the actual growth bit.

Flat g=0: if the output is a palindrome, p_i=p_(L-1-i) and q is reciprocal, so e_i-e_(L-1-i)=10(e_(i+1)-e_(L-i)). The binary ranges force both differences zero. For i=0 this gives e_(L-1)=0 and e_1=e_L=0. The two mirror identities imply e_i=e_(i+2) for 0<=i<=L-2, so all carries vanish. Conversely no carries implies a palindrome. Equivalently all q_i<=9.

Growth g=1: the palindrome condition p_0=p_L=1 forces q_0=11 and e_1=e_L=1. Inductively suppose q_(i-1)=11e_i and e_(L-i+1)=e_i. Then p_i=p_(L-i)=e_i+e_(L-i), so q_i=10e_(i+1)+e_(L-i). At the reflected column L-1-i its output digit is
  10(e_(i+1)-e_(L-i)) + e_(L-i)+e_(L-1-i).
If the two indicated carries differ, this is >=10 or <=-8, impossible. Hence e_(i+1)=e_(L-i), q_i=11e_(i+1), and induction continues to the actual center and beyond. Conversely q_i in {0,11} with growth implies e_(i+1)=q_i/11 and reciprocal outgoing carries. Thus the exact target is 11 times the binary-digit palindrome whose L little-endian digits are e_1,...,e_L. In particular C'=0. The number of 11-columns is even: reflected positions occur in pairs and an odd center q is even. Consequently s(N) is divisible by 11 and s(N') by 4 at any growth palindrome. The classification holds for arbitrary positive decimal N, not only multiples of 11.

It follows that the original pointwise gate T_i>=0 can be safely replaced by B>=0 and C'>0. Indeed E>=C'>0 excludes flat palindromes, and C'>0 excludes growth palindromes. More generally E>0 and (g=0 or C'>0) suffice; negative total B and arbitrary signed borrow placement are allowed. This is a genuinely global charge criterion, not an induction claim. K=546 (N=6006 ->12012) has B=0, T=[1,-1,-1,1], positive C,C', and demonstrates strict weakening. K=955 (10505 ->61006) has B=-1, T=[0,-1,0,-1,0] and is safe under the even weaker gate. Independent original integer-reversal audit: K=1..200000 plus 10000 deterministic random K at 5,10,20,40,80 digits. All 210000 exact checks passed, including E=2B+C', both palindrome classifications, and the growth digit-sum consequences. Counts: old gate with source charge 75062; scalar gate with source charge 85375; weaker gate 157311; actual palindrome 30392; actual growth 72525; negative B 45839. The paper proof, not these checks, establishes the general arithmetic.

## 2. Pivot to exact whole-word cap synthesis

Avoid another finite cap bound. Reuse the previously verified arithmetic correspondence and literal strict GFGFGFGF head cycle in research/checkpoints/strictgf-recurrent-subsets-20270101. Its phase-0 whole-prefix identity graph has 19984 reachable subsets, 1094 cyclic vertices in three SCCs. A prefix subset S records all simultaneous eight-clock physical carry tuples at a cut. Each tuple stores low carry l, backwards high carry h, and delayed output digit d on a growth clock. Prefix identity and the exact head constraints are imposed during construction. The head itself guarantees all eight steps nonpalindromic by the classification in section 1. Every genuine finite positive folded word is realized by splitting each pair sum q as min(q,9) and q-min(q,9), with a genuine center digit if odd.

A macro with four genuine growths adds exactly two folded pairs. Consider the following candidate constructive renewal, at any finite cap length, with the actual center retained:
    (S,W) -> (S',W')
where the output suffix is a b W', S'=next(next(S,a),b), W and W' have the same length, and W'_i is related to W_i by a fixed letter relation. The relation can vary every macro. This permits distinct nonconstant caps, not just one periodic word. A cycle with actual cap words and actual prefix subset transitions would immediately give a positive finite seed, since the accumulated prefix grows by two columns each macro and is preserved exactly. Any infinite such path in the finite prefix graph eventually stays inside a cyclic SCC. Thus necessary edges are exactly the 1206 internal two-letter extension paths on those SCCs.

For every extension (S,a,b,S'), synthesize the full regular language of source caps admitting this relation. There is NO bound on cap word length. Use a finite NFA state (tuple,q0,q1), where q0,q1 is a length-two FIFO of required output letters or letter classes. Initial states are all tuples in S with exact queue (a,b). For each input cap column x in 0..18, run all eight original layer transitions, retaining actual low carry and backwards-compatible high carry at every layer. The output column y must match q0, then update queue to (q1, sigma(x)), where sigma encodes the chosen required output letter/class. Thus the FIFO enforces the full word equation output=a b W', not just a prefix.

True terminal: choose even center (no physical digit) or one odd center with actual doubled digit in 0,2,...,18. Starting at the final common cut, for each of the eight clocks expand the residual cap to its true symmetric raw coefficients, normalize from the actual low carry and require the terminal carry to equal the actual reflected high carry. On growth append the stored delayed high digit and refold. This is exact even for the empty residual cap and for odd center. At the eighth terminal, require the residual two pairs to match the FIFO and the actual center to equal the initial center. Every guessed carry is thereby closed. Conversely every genuine macro satisfying the relation gives exactly such a path. This establishes whole-word NFA correspondence without a finite length assumption. Hashes are only lookup acceleration; state keys and tuple-set comparisons are exact.

NFA language nonemptiness for all 1206 extensions is computed together: union all initial states, exhaust the finite reachable graph, mark actual terminal masks, then propagate masks backwards to all coaccessible states. An edge is enabled for a chosen center exactly when one of its initial states can reach that actual terminal. This is a necessary projection of a real cap recurrence: it intentionally allows different witness caps on different edges, so a cycle of this projection is NOT a solution. Acyclicity, however, rules out every genuine recurrence in the class at arbitrary length.

## 3. Complete all-length results

Modes:
0 identity; 1 reflection x->18-x; 2 swap aliases differing by 10, fix 9; 3 swap 0..8 with 9..17, fix 18; 4 swap 1..9 with 10..18, fix 0; 5 double residue modulo 9 separately in 0..8 and 9..17, fix 18; 6 arbitrary independently chosen output alias congruent to source letter modulo 9 (not a fixed symbol function). The actual center is unchanged on every macro. Mode 6 allows an arbitrary number of changes at arbitrary positions and arbitrary cap length.

| Mode | Reachable NFA states | Arcs | Coaccessible states | Enabled prefix edges |
|---|---:|---:|---:|---:|
|0|6269070|7041090|4438|110|
|1|5334816|5903852|3836|212|
|2|5803778|6372894|4800|268|
|3|5622145|6245989|3076|112|
|4|5622145|6245989|3076|112|
|5|5443918|6022498|3684|186|
|6|13855624|33010514|108796|296|

All seven traversals completed; the first 2-million/12-million resource-capped attempts were superseded by complete runs, not interpreted as empty. Every projected graph has zero sink-deletion survivors for each of the 11 actual terminal choices. More strongly, the UNION of the seven projected relations has 1296 mode-labeled nonempty edge records, 650 distinct (source,target,a,b) paths, and zero survivors for each fixed actual center. This allows arbitrary changes of the chosen relation between macros. Longest path in the union, for even and then odd center digits 0..9 respectively: [10,9,7,9,9,9,9,9,9,7,9]. For mode 6 alone longest path is 5 for every actual center. Thus within the recurrent prefix graph, not even arbitrary modulo-nine alias replacement at a fixed-length cap can maintain more than five successive macros; mixing all seven rules cannot maintain more than ten. This is a width-independent obstruction for this exact constructive class, not a general result about Lychrel existence. It is also not a larger finite cap scan.

For comparison, a separate whole-word delayed equality solver attempted U V^r W -> U V^(r+1) W for arbitrary U,W lengths under short calendars and safety at all original clocks. It exhausted 492 representable calendar/parity cases with p=2..8, including four initial resource-capped cases completed with a higher state budget; no accepting loop of length equal to half the growth count was present. The solver tests exact carry-loop return, not finite survival. This restricted single-stock class is not the main result; longer calendar and phase-changing stock remain possible.

## 4. Reproduce / limitations

Run g++ -O3 -std=c++17 class_cap.cpp -o class_cap; ./class_cap 35000000 MODE > modeMODE.log 2>&1 for MODE=0..6, then python union_edges.py mode0.log ... mode6.log. Run python check_quotient.py for the arithmetic control. Class source exact executed Git blob 2f7bca6f9a7453a2709cc2b2413a96fbc2390aac (SHA256 49d462370daa736be0541534d98c2545bc9bb108ef75e64ec209807ccb06e972). The earlier modes 0..5 used the identical relation with two five-bit exact-letter FIFO fields instead of six-bit class fields; the change is an injective re-encoding, no state or transition semantics differ for exact modes. Mode6 executed on the published source. Arithmetic checker blob a395ddfe2e3d3a28aeeb537c0a43531ff702c0eb. Exact completed log SHA256s:
0 92d8201aa94a8c37bc3fb35ca623991e8e49e02bf7723194a084534e983d3ae2
1 49e54325b7d8ebdf9f47311e4b6324a87fa6daf44d65762315718f5dd44b5f5a
2 2523afe1dec394fc955b9a60935591f5b8bc0640e92c1a5b644a43ba6766b48d
3 69ef916e5aa4e214b204302ce2ec9f6341fb67e27f46e46c7e0846878f7c21e7
4 0fc538024e05d391a81d9c9a89e9fbadeb9d27faad7456119724682951c66bc4
5 a580785743bfdf17e03d3824e95bc5086261c42479a44d3bef9976988dcdb1c5
6 cb313c519b2cdebd67335aced9038b31485c3a36038900f952a2b74f19d88bbd

Mode7 arbitrary mod10 aliases timed out at 20,602,870 discovered states; no result claimed. Future work: construct a regular invariant allowing cap length to change, nontrivial shifts/transport of the class word, or genuine variable center; use exact whole-word preimage/image with the weaker scalar quotient gate. Do not repeat the finite cap scan or the seven complete modes. No all-time witness, no Lean executable in container, no new formal theorem accepted; no Work/Codex or paid credits used.
