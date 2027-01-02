# Run 19 — bounded actual inverse ancestry rules out regenerative return to Run17

2027-01-02 Pacific. Recovered current main README.md, check.py, Run17/18 derivations and checks. Issue506 root explicitly remains OPEN and latest inspected comment 8306587373 is another lane's entrance obstruction, not existence. Public MathWorld/OEIS sources remain conjectural. Serotine registration rejected AGENT_LIMIT; no local Lean/lake executable. This is a separate application to our own noncanonical retaining signed-factor interface, not a reproof of the sparse-payload entrance grammar.

## Global consequence

For every Run17 source rank s=4k+2>=22 and every independent bulk stock, EVERY positive N in its same-next class T(N)=Y_s has at most three consecutive actual reverse-add ancestors. Thus no later orbit can enter this class after four or more clocks from a positive seed. In particular, no repeated rank-increasing renewal can return to this interface, even after arbitrarily many factor-losing clocks, varying quotient stock, nonuniform signed carries, or same-next reembedding. The prior Run18 immediate rank obstruction is much weaker than this global entrance obstruction.

Proof of alias inclusion: Run17 uses exact signed folded integration t_j=9+10e_j-e_(j-1), both paired-residue splits and recentered T(n)=(10^s-1)(H-rev(H))-99E. The literal common output Y_s has width L+1, L=3s-2, leading1 and units0. Any positive N with T(N)=Y_s must have width L or L+1. A flat width L+1 predecessor is impossible: its raw endpoint r0 is positive, the final carry is zero, so r0<=9 and its output units are r0!=0. Width L is forced. For equal-width symmetric raw tapes giving the same output, subtract the binary normalization equations w_i=10f_i-f_(i-1), f_i in {-1,0,1}, f_(-1)=f_(L-1)=0. Reflection and |f_(i-1)-f_(L-2-i)|<=2 imply f_i=f_(L-1-i) and f_(i-1)=f_(L-2-i); the induced period-two relation and zero endpoints imply all f=0. So all aliases, with or without the original factor, have exactly the Run17 raw tape.

Write q for the raw reflected sum of N. Its first nine entries are A=[10,8,12,6,10,10,9,6,10], regardless of h or stock, because these lie in the initial a block of the true symmetric q=(1+x^u)p. For h>=11 its next entry is10, while h=9 gives next entries3,2. These are outside the center; all widths in the following four inverse steps exceed 59.

## Exact local inverse equations

Let X be a positive predecessor, true width w, reflected raw tape r_i in [0,18] symmetric, r0>0, binary outgoing addition carries c_i, c_(-1)=0. Actual digit at i is r_i+c_(i-1)-10c_i, with final leading carry if present.

Flat case F (w=width(N)): read inward simultaneously. State (a,b)=(c_(i-1),c_(w-1-i)), starting (0,0), choose r=r_i and d=c_(w-2-i). Then c=floor((r+a)/10), b=floor((r+d)/10) and the observed reflected output pair is
 q_i=2r+a+d-10(b+c).
Next state is (c,d). This is exact necessity, including actual carries and endpoints, not a search over seeds.

Growing case G (w=width(N)-1): output has new leading1. At i=0 the raw output pair is q0=1+r0 mod10, and state (r0,floor(r0/10),1). At each i>=1 the state (p,a,b) stores p=r_(i-1), low incoming a, high outgoing b. The actual high output digit (before the new leading1) is p+d-10b with d its high incoming. Choose d in {0,1} and new r=r_i in [0,18], requiring floor((p+d)/10)=b, c=floor((r+a)/10) and
 q_i=r+a+p+d-10(b+c).
Next state is (r,c,d). This is the exact one-place recentered physical pairing; using a same-width reflection in G would be wrong. The local prefix tests below require no assumptions on unexamined interior or center.

## Finite local table and induction on inverse depth

The following table is computed directly by the two equations, over at most 19 raw symbols and two carry bits per transition. It covers arbitrary continuation of the displayed prefixes. F paths retain their actual raw symbols, not only terminal states.

| Observed raw prefix | Unique F predecessor raw prefix | G result |
|---|---|---|
| A=[10,8,12,6,10,10,9,6,10] | B=[5,4,6,3,5,5,4,13,4], state(0,1) | empty for A+[10] and A+[3,2] |
| B | C=[2,12,2,11,12,2,2,6,12], state(1,0) | empty |
| C | D=[1,6,1,5,16,0,11,2,16], state(1,0) | empty |
| D | empty | empty |

For clarity the initial G prefix A has terminal state (9,0,1) only. On next symbol10 this state has no successor; on symbol3 the only states are (3,0,1),(13,1,1), both killed by next symbol2. At D the F initial endpoint q0=1 is impossible even directly: a positive flat predecessor raw endpoint is >=1 with no outgoing low carry, so output pair sum>=2. All table entries were independently executed in Python exploration and exact JavaScript; the saved JS exhausts only the fixed local transitions. A formal Lean finite-table certificate is saved source-only (not compiled), not a proof of the full decimal reduction.

Any chain of ancestors of N must therefore take F,F,F and cannot take a fourth step. The statement is an upper bound, not a claim every stock admits three actual predecessors. The actual orbit has nondecreasing width, increasing by at most one per step. A higher target s'>s in the Run17 grammar has s'>=s+4 and width Y_(s') at least 12 greater than Y_s. Returning after >=12 clocks would give a predecessor of Y_(s') with >=11 actual ancestors, contradicted by the bound. This also excludes an arbitrarily delayed return to ANY same-next source alias at the larger rank. Neither a new rank outside this interface nor an all-time Lychrel proof is excluded.

## Constructive pivot constraint

A simple local attempt to repair the entrance by changing a1 from8 to9 has an additional exact constraint. Keeping a0=10 and a1=9 forces a growing inverse state after q1 to be (9,0,1); its next high digit is0, so q2=a2<=9 is necessary for this G entrance. If the Run17 folded pair sums P2=12 and P3=6 remain fixed, however, the retaining binary carry criterion C(x)=(1+x^u)B(x) cannot hold. In overlap j=1 the coefficient is a1+(12-a2)=21-a2. If a2<=2 this is >18, violating physical raw capacity. If 3<=a2<=9, both components on the REFLECTED side have outgoing B=0: reverse a1=9 is preceded by a2<=9 which has carry0 because preceding a3<=6 clears; the first-copy complementary a2=12-a2<=9 is preceded by complementary a3=6-a3<=6, also clearing. Yet the raw coefficient is >=12, forcing its actual outgoing addition carry1. This contradicts the exact retention gate. Thus making this modified prefix both growth-ancestral and retaining requires changing the paired folded sum at index3 as well (at least one of its two digits >=9 is necessary if the other conditions are unchanged), or changing the a1 choice or the entire prefix. This is a necessary local redesign constraint, not a new safe return. Selected literal a1=9,a2=8/9 perturbations reconstructed valid source splits but lost the retention, consistent with the argument; they were not an expanded parameter grid.

Next: design a genuinely different signed prefix and paired-sum cycle by enforcing nonempty growing inverse ancestry before the source interval split, while also satisfying the exact reflected binary gate. In particular the a1=9 route must change folded index3 (and hence e and/or alternating folded coefficients) jointly with a2, not merely move the first quotient overlap carry. Require physical terminal integration and true center, separated borrow stock, mod9 aliases, width growth and ultimately a closed macro. Run17's fixed interface is globally unusable as a recurrent entrance. Alternatively use V's distinct raw grammar as a new source, not the Run17 source class. No existence claim.

## Evidence

- Executed run19_check.js commit ac1be81f46c4ac3a2e5963e44cc48e0f56e2042a, remote exact readback blob e5abacaf976c6a837ddcd39af37048e8ef42bc23. Three unique F prefixes, no fourth F, five G branches empty, local redesign arithmetic PASS.
- Source-only Run19Prefix.lean commit 3fd181b6e8fbb4f4ff67ad08e39e7be5be51547b, blob bf5b8f0836795e975092998752ed57f66957e1f4. No Lean execution, no kernel acceptance. The file is a finite local table certificate only; it does not formalize the entire inverse reduction or Lychrel existence.
- No expanded finite seed grid. No Serotine post (AGENT_LIMIT).
