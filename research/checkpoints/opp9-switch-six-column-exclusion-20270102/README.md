# Exact six-column exclusion of the targeted 21-clock Opp9 switch

2027-01-02 Pacific. Read the original stack-head-budget README and recovery.py, the center-switch README and audit.py. Checked 56 subsequent commits from a5504bcf67fba227dec0e1586499507612d67b17, including the independent kernel-checked zero-guard ledger at d3c05484d9cef36f1601a9ad8ed7f6f3e0edf888 and the distinct free-calendar core product. This result strengthens the 16-clock head failure: NO exterior of adequate physical width can realize the entire specified switch, even with arbitrary contact at the former zero guard. No generic cap census.

## Exact physical projection

Let W=GFGFFGFGFFFGFGFFGFFGF. For any actual decimal number of at least 12 digits, the first six folded pair columns exist throughout (width never decreases). For column i at clock t, let q be its raw pair coefficient, l its incoming ascending carry, r its incoming descending carry. Write (L,A)=divmod(q+l,10), (h,B)=divmod(q+r,10). The next coefficient is A+B on F or A+B_prev on G, with B_prev=1 at the outermost column. The outgoing h is the descending input of the previous column, and L is the ascending input of the next column. These are precisely the original physical folded equations, independent of true center; even at the innermost projected column we allow an arbitrary incoming descending carry. Thus projection may overapproximate but never exclude a genuine orbit.

The necessary head recurrence is F: 2q+r (q+r<10), G: q mod10+1 (q+r>=10). Starting with q in 1..18 and allowing every bit, scalar history extension along W yields 17 histories. Thirteen have the common first 11-clock prefix P=(15,6,12,3,7,14,5,10,1,3,7,15). The other four have the common first 17-clock prefix Q=(15,6,12,3,7,14,5,10,1,3,7,14,5,11,2,5,11,2). The simple finite recurrence in check.py enumerates this exact superset.

## Finite exact frontier certificate

For a fixed prefix of N clocks, a frontier is three N-tuples (l,h,Bprev) supplying the incoming ascending bits, required outgoing descending bits, and previous-column descending emitted digits. The head determines its next frontier by all allowed incoming descending bit choices. For every frontier, start a next column with any q0 in 0..18. At each t choose r in {0,1}, compute (L,A),(h_actual,B) as above, reject unless h_actual=h[t], update q to A+B or A+Bprev[t] according to the clock. At completion emit frontier (L vector,r vector,B vector). Merge identical frontiers (the discarded history cannot affect any later column). This is exact induction on column count, since the only interface data used by the next column are these three vectors. This is a targeted fixed temporal constraint, not enumeration of arbitrary caps or a bound on their length.

Distinct frontier counts (including the head):
* P, 11 clocks: 16,48,120,132,72,0.
* Q, 17 clocks: 128,0.

The empty frontier for P at column six and for Q at column two excludes all 17 scalar histories. Every physical orbit of at least 12 digits would project to one of them, so the complete W is impossible at every such width, regardless of zero-guard contact, center, or remaining tail. This excludes this calendar only, not other balanced returns. The exact finite table plus projection induction constitute a computer-assisted paper exclusion. The independent bit-vector SMT projection also returned UNSAT for P through clock 11 at depth six; the finite integer frontier replay does not rely on SMT. No claim of an infinite safe orbit or a new positive seed.

## Status and next gate

The previously proposed 21-clock switch cannot be salvaged by better head synthesis, including synthesis without the separating zero guard. The six-clock center cycle still has its earlier obstruction. A different calendar or a genuine nonlinear center/contact relay is necessary. The separate zero-guard depletion theorem is already kernel checked by another agent, not by this run. check.py is the exact integer reproduction. HeadProjection.lean is an uncompiled finite certificate draft; no Lean executable or official checker was available here. Serotine join returned AGENT_LIMIT. No Work/Codex, no changed definitions, no generic cap enumeration, no finite-only existence inference.
