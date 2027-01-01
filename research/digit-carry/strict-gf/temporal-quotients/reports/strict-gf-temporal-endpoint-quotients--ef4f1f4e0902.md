# Exact temporal endpoint and arbitrary-length body quotients
2026-12-31 Pacific. **Exploratory exact arithmetic; decimal existence remains open. No Lean kernel receipt.** Original semantics are unchanged. The original kernel-checked strict GF proof consumer is [StrictGFMaskCertificate.lean](../robust-chiral-body-and-center/StrictGFMaskCertificate.lean); this work seeks a concrete closed language, not another conditional proof consumer.

## Model and exactness

Folded q_i are outer-to-inner symmetric digit sums in 0..18, q_0>0. The center is absent or one actual digit c. An ordinary cut carries low bit l, reverse high bit h, and in growth a delayed high digit d. At a pair x guess next high bit j and require floor((x+j)/10)=h. The next low bit is floor((x+l)/10), low digit (x+l)%10, high digit (x+j)%10. Flat emits their sum; growth emits the low digit plus previous high digit, with initial previous high digit the real new leading 1. True even terminal requires l=h, odd terminal requires floor((2c+l)/10)=h. Growth gives true center d for even source, or newborn pair (2c+l)%10+d for odd source.

For two actual strict GF clocks, use the five-component port (l,h,d,L,H). For x, guess high bits j,J; require floor((x+j)/10)=h. Set y=(x+l)%10+d; require floor((y+J)/10)=H; emit z=(y+L)%10+(y+J)%10. Next port is ((x+l)//10,j,(x+j)%10,(y+L)//10,J). Even source terminal requires l=h and floor((2d+L)/10)=H, with next true center (2d+L)%10. Odd source requires floor((2c+l)/10)=h, y=(2c+l)%10+d, b=floor((y+L)/10), floor((y+b)/10)=H, and emits the actual extra pair (y+L)%10+(y+b)%10, with no center. No padding or altered operation.

The ordered-support partition records the presence of five disjoint coefficient categories {0}, {11}, {1..8}, {9}, {10,12..18}, plus first and last non-nine reset types (<9 or >9, or absent). There are 86 reachable summaries including empty. Store a literal outer prefix and actual center separately; body is arbitrary nonempty length. Product automata run the exact transducer and input/output summary together. Each reachable accepting product state has a real finite word witness by concatenating its edge labels, and every actual word has a path. Therefore each edge is an exact existential class transition; multi-edge paths can splice different witnesses and remain an overapproximation. Residue-zero variant tracks source body q-sum mod9 and checks actual prefix and center mass; output remains residue zero by ordinary modular doubling. Empty/unrealizable classes are not counted as survivors.

For any-clock games, the original next-palindrome Bad condition is exactly all q<=9 and center absent or <=4, or q0=11 and all q in {0,11} and center absent or 0. For the strict GF games, a Bad class contains a word whose actual GF macro escapes the required head. On the variable-head route only q0=17 is required (all other prefix coefficients may change). Outer 17 at G gives end digits 8 and 9, and the G image gives leading 1, trailing 7; an all-time strict GF outer-17 orbit is safe at both clocks.

The temporal endpoint quotient records phase, actual complete G/F start and terminal ports, and actual center. Its graph shares the complete intermediate body of two consecutive macros. The actual first newborn pair, when present, is consumed by the second macro before its terminal. It does not round at the intermediate macro. Every class counted as valid has a finite realization. A nonempty complement of the backward escape basin would yield a concrete inductive language; no class survived.

## Executed results

| Calculation | Parameters | Valid classes | Survivors |
|---|---|---:|---:|
| Synchronized two-ended arbitrary middle | p=1,s=1 | 3762 | 0 |
| Same | p=2,s=1 or p=1,s=2 | 71478 each | 0 |
| Same | p=2,s=2 or p=3,s=1 or p=1,s=3 | 1358082 each | 0 |
| Exact ordered support, any clocks | literal prefixes 1,2,3 | 16830;319770;6075630 | 0 each |
| Exact ordered support, residue zero | literal prefixes 1,2,3 | 16302;309738;5885022 | 0 each |
| Fixed four-phase GF, exact two clocks | unrestricted | 3740 | 0 |
| Same | residue zero | 3620 | 0 |
| Fixed four-phase GF temporal endpoints, exact four clocks | unrestricted and residue zero | 6880 each;44312 edges each | 0 each |
| Variable head GF, only outer 17 fixed | prefixes 1,2,3 | 935;17765;337535 | 0 each |

Independent actual-integer replay passed 9990 exhaustive controls (10..9999), 30000 random folded+Bad controls, 30000 random two-ended projections, 30000 two-clock strict GF controls, and 22843 consecutive good-first macro controls. These are finite arithmetic audits, not formal Lean proofs.

## Outer-18 obstruction (paper)

If an infinite strict GF orbit exists, G-start outer sum x>=10 (x=9 with growth produces 10, inconsistent with F). G gives x-9, flat F gives 2(x-9)+e where e is a bit. Hence d=18-x obeys d'=2d-e and remains bounded, forcing a constant mature outer sum 17 or 18. For outer 18 and at least two folded pairs, G gives y0=9. F flat requires its incoming reflected carry from y1 to be zero, so y1<=9. For source second pair x1 and reflected bit h=floor((x1+j)/10), y1=(x1+1)%10+8+h. Thus x1=0 or 9, giving y1 in {8,9}. The next F second pair is 2y1+J in {16,17,18}, because its low carry is zero and y1+J<=9. It cannot be 0 or 9, so another strict GF macro cannot follow. Width grows by one per macro, so width>=4 is eventual. This paper argument rules out only infinite strict GF with head18; novelty relative to existing repository not established.

## Scope and reproduction

Sources and raw logs were executed locally. The complete local archive SHA-256 is afc50e1c680c6fc09390d63fc14bd673da192559763c781ac7092029f6f6f9cf. Main reproducible temporal endpoint and variable-head source files are to be retained beside this note. Compile with g++ -O3 -std=c++17. No Lean/lake available, no claim of new kernel verification. Serotine registration refused AGENT_LIMIT; no private messages read or posted. No accepted existence proof, no concrete passing mask. All the finite quotient obstructions concern the specified partitions, not the original dynamics. A next approach must preserve actual compatible regular-body constraints along entire spurious escape paths; simply widening a literal prefix or extending finite seed simulations is not a proof.
