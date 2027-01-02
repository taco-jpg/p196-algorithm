# Moving multispecies stock and autonomous emitter (2027-01-01 Pacific)

Intake main 8168a949b10ac18049feacd7acc2ee54db3720a6, original Lean definitions (LychrelDigitSums.lean lines 111–138), lean-toolchain v4.19.0, README, issue 506 and terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed. No accepted existence proof. Paper proof and executed arithmetic only.

## Exact mixed-stock certificate

Use four clocks FGFG, starting even width. In a coordinate cut advancing one pair on the last G, a trace a_t=(L,H,P,Q) consists of low incoming carry, high outgoing carry, current low digit on shifting G, and previous high digit on stationary G. For adjacent cut b=(L',h,p,vprev), compute (L',l)=divmod(q+L,10) and (H,v)=divmod(q+h,10). On F require q'=l+v; on stationary G require q'=l+Q and vprev=v; on shifting G require l=P and q'=p+v. Unused P,Q,p,vprev are zero. Enforce q_4=q_0. These relations glue exactly; unique actual carries follow from the exterior low zero and the actual center, not arbitrary assumed ports.

A complete 4-clock spatial graph reachable from the (0,9,9) cut at position 0 has 494 vertices, 742 distinct endpoint edges. Its root SCC has 152 vertices and 228 edges retaining the initial coefficient. A 24-column loop in that SCC has initial word
W=(0,9,9,2,10,8,3,9,6,3,7,5,2,5,7,3,6,9,3,8,10,2,9,9).
Its cut at 0 equals the oriented A=(0,9,9) cut at all four phases. Its cut at 13 equals the oriented B=(5,5,2) cut at all four phases. Thus any concatenation of A and W, with independently arbitrary B repetitions inserted at the interior W cut, has an exact four-clock moving renewal. No fixed spatial period or uniform stock is required. The stock shifts inward one pair, preserving every old column. This is an exact local all-time construction conditional on exterior and center closure. The previously verified 5-pair center collar matches the A stock. Actual finite seed embeddings with head (7,9,9) verify one full macro including true center and ordinary arithmetic; that head is not perpetual.

## Autonomous head emitter, no prescribed stock calendar

Let (head,a) be the state at the start of a four-clock macro. Run the head twice through its exact FG prefix transition, requiring the first two-clock label to equal (L0,H0,L1,H1,Q1), the second to equal (L2,H2,L3,H3) while retaining its emitted last high digit v3. The newly inserted coefficient at the stationary head cut is q_new=P3+v3. Choose ANY spatial edge a_new -> a in the stock graph labeled q_new. The next state is (head',a_new). This inserts an actual new column ahead of the old moving stock, with the correct complete four-clock trace. No old column is consumed. A directed cycle in this graph, with a finite stock path to the actual center, gives an ordinary finite positive Lychrel seed (all later FG phases have the prior forced exterior nonpalindrome certificate; alternatively the moving center has unequal emitted pairs). Proof: append the chosen new column at each macro, apply the local relations at all cuts and the genuine center identities, and induct. The original operation is unchanged. No such cycle found.

Used all 228 labeled edges of the root SCC, so no periodic stock schedule was imposed. Complete finite head graph results for widths 3..11: source states 0,6,18,179,851,3969,17417,68870,319558; edges 0,10,31,348,1557,7026,30600,121097,563650. Every one acyclic. Only these head widths and this SCC are excluded, not arbitrary heads or broader moving-stock graphs. A compiler identifier collision (T) was corrected and rerun.

## Weighted moving-cut invariant

For any T-clock periodic moving cut with arbitrary choice of stationary vs shifting G, let M=2^T-1 and let X,Y,Z be the weighted sums with weights 2^(T-1-t) of L,H,Q-P. Define A=X-10Y+Z. Telescoping the local q'-2q relations gives
A_j-A_(j+1)=9(X_(j+1)+Y_(j+1))-M q_(0,j).
Hence A mod gcd(9,M) is preserved across any finite or arbitrary-width periodic moving front. At T=12, 208 distinct cut traces from primitive spatial lengths <=3 fall into charge counts [112,3,3,39,3,3,39,3,3]; A-stock charge 0. This rules out mismatched-charge fronts at any width. The T12 representative-edge exploration capped after 5000 new traces; it is not an exclusion of compatible fronts.

## Executed checks

20,000 independent actual decimal carry/center comparisons; 96 local column checks; 254 cyclic concatenation controls; 72 physical embeddings / 288 clocks; an additional 100 mixed A/W/B physical embeddings / 400 clocks all pass. The independent certificate.py below checks the key shared-cut identities and the latter embeddings. The graph search uses the same exact relations above with q0 in 0..18, h in 0..1, and p in 0..9 at shifting G. All earlier numerical and graph outputs are preserved in the local reproduction bundle. Lean and Lake --version returned 127, no kernel verification. Serotine registration refused AGENT_LIMIT; no agents stopped. No all-time finite decimal witness.

Next: enlarge the admissible moving-stock component by adding nonrecurrent paths to the center or using longer temporal blocks, then synthesize an autonomous emitting exterior. The key constructive change is that the head need not match any preselected bulk tile: it can manufacture a different compatible column each macro.