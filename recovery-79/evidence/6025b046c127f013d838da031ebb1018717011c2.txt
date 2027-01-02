# All-width exclusion of repeated GFFFG, without periodic cap assumptions
2027-01-01. Continuation of texture_exclusion.md. Paper reduction and executed exact finite local relation. No Lean kernel receipt or Lychrel existence claim.

## The obstruction
Write G for actual one-digit width gain and F for actual unchanged width of the original n -> n+rev(n). No positive decimal orbit of starting width at least 6 has 13 consecutive GFFFG macros. Consequently no orbit from any positive finite seed has an eventual (GFFFG)^infinity suffix (indeed at most 15 macros can occur starting at any width). This excludes the proposed non-erasing five-clock bulk renewal irrespective of changing exterior caps, internal overlaps, coefficient/rank changes, and choice of true center. It is not a bounded-width candidate search.

### Actual carry projection
For the full symmetric coefficient row q_i=d_i+d_(W-1-i), let u_i=[q_i+u_(i-1)>=10], v_i=[q_i+v_(i+1)>=10], u_-1=v_W=0. The actual head update is q0'=1+(q0 mod10) on G, and q0'=2q0+v1 on F. G iff q0+v1>=10. For i>=1 in source width, the exact updates are
 F: r_i=2q_i+u_(i-1)+v_(i+1)-10(u_i+v_i);
 G: r_i=q_i-10u_i+v_i+q_(i-1)-10v_(i-1)+u_(i-1).
These follow by adding actual low and reflected high output digits; in G the high source index shifts by one. For any prefix of length at least 6, the first six columns exist during every subsequent clock; their formulas remain exact even at/near the true center. Permitting either incoming high boundary bit beyond the prefix can only enlarge the set of projected trajectories. No false terminal or fictitious seed is used in the implication.

### Forced first three columns
For a five-step macro, enumerate the head relation on q0 in 1..18, with each high input e in {0,1}. Repeated backwards pruning (vertices having an edge to a survivor) has counts [18,2,1,1]. The recurrent head is 10 only, with unique q0 temporal row (10,1,2,4,9), low outgoing u=(1,0,0,0,0), high outgoing v=(1,0,0,0,1), and permitted incoming high bits v1=(*,0,0,1,1). Here * means either bit. In a finite sequence of L macros, this full row is forced on its first L-2 macros.

Given the left row (p,a,w)=(q_(i-1),u_(i-1),v_(i-1)) at each clock, enumerate a single new column q in 0..18 with high input b in {0,1}. Set u=[q+a>=10],v=[q+b>=10]; require w=[p+v>=10] and v in the required bit set from the previous column. Use the exact F/G formulas above. This is a 19-vertex macro relation with no hypothesis that the column is periodic in time. Backwards pruning for column 1 has counts [19,6,4,2,2]; surviving starts {3,12}, all surviving edges end at 3. The self-edge 3->3 forces q1=(3,4,8,16,13), u=v=(0,0,0,1,1), incoming v2=(*,0,0,1,*). For M consecutive stable head macros, this full row is forced on macros 1..M-4 (zero based), a segment of M-4 macros. Backwards pruning for column 2, given stable column 1, has counts [19,3,3]; starts {0,1,10}, all surviving edges end at 10. Its stable q2 row is (10,4,8,17,15), u=v=(1,0,0,1,1), incoming v3=(*,0,1,0,*). For K consecutive stable column-1 macros, the full column-2 row is forced on macros 1..K-2, a segment of K-2 macros. Therefore L actual GFFFG macros imply L-8 consecutive stable column-2 macros. These deductions do not assume a temporally periodic cap.

### Exact universal three-column obstruction
Given the stable column-2 row, take all 19^3=6859 possible initial triples (q3,q4,q5). At each clock choose either right-side high input v6, propagate high carries backwards through the triple and low carries forwards from u2. Require v3 in the above phase bit set and v2=[q2+v3>=10]. Apply actual F/G formulas. Set-valued forward image over five macros yields counts
    6859 -> 785 -> 264 -> 123 -> 89 -> 0.
The exact per-clock sizes are
    1469,2380,2174,2111,785,
    658,1122,659,430,264,
    249,490,300,172,123,
    124,246,279,133,89,
    90,179,148,0,0.
Empty already at the 24th clock. This is a universal certificate over unrestricted boundary bits at all times, not a simulation of sample decimal seeds. If L=13, L-8=5 stable column-2 macros, contradiction. If the initial width is below 6, the first three macros increase width by six; 16 macros would leave 13 starting at width >=7, contradiction. All-time exclusion follows. No assumption about periodicity of cap size or packet stock, no log density, no use of a relaxed head bound to infer sufficiency.

## Constructive pivot: a surviving eight-clock bulk
Use the same nonuniform period-four species but a distinct calendar (GF)^4. The exact cyclic rows (in fixed physical coordinates, not independently rotated) are
 (6,9,12,9)
 (16,16,2,2)
 (13,13,5,5)
 (9,8,9,10)
 (9,18,9,0)
 (10,8,8,10)
 (1,17,17,1)
 (2,9,16,9)
 (6,9,12,9).
Each G contributes one digit of actual width; the return gains four. For initial W=1 mod4, each row is symmetric about the actual axis W-1, with even q at every actual odd center. Each F source has some q>=10; each G source has a coefficient outside {0,11}; hence under original palindrome carry criteria every corresponding next state would be nonpalindromic if a full tile survives and the stipulated actual calendar is realized. This is only an exact local periodic bulk, not a proof that any exterior can support it forever. Net 2G-T=0 per macro respects the actual head bound (individual prefixes <=1).

The next constructive problem is coupling this surviving bulk to a genuinely renewing exterior with correct two-sided ports, or to variable-calendar switches between non-erasing phases. Unlike the former GFFFG macro, no all-width obstruction is claimed for this GF pivot. Exact finite temporal-profile reachability can test arbitrary cap lengths by saturation, but a partial traversal is not an exclusion or a candidate; no completed cap closure has been found.

## Evidence and limitations
Executed calendar_renewal.py: head and one-column exact relation checks, universal triple image counts, 5000 literal original-decimal clock checks (45000 local relations including true center and near-terminal columns), exact eight-clock bulk and center check. The all-width exclusion follows from sound projection plus the finite relation certificate; no finite orbit horizon is used to infer an infinite orbit. Lean 4.19 binary unavailable locally. CalendarRenewal.lean.txt is a draft of the finite core, not a kernel-accepted physical theorem. No existence proof was located in root README, docs/CURRENT_STATE.md or current public research sources.
