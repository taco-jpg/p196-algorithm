# Independent review: V3 original-source terminal15

Status: source-semantic review PASS; independent finite-data recomputation PASS. These are review statuses. Lean compilation and official replay remain with the assigned parent gate.

## Exact sources

Directory: lean/P196/V3LateRefill/.
OriginalSuffixFrame export 0c6ad1775a6e90b2a95c2f9da3e756f1329c477f;
SourceTerminalData ba94c0cae08be1511fe1392538ed9f8ba00303c0;
SourceTerminalSemantics 0b1860bf68a75e24f46d1ff385ffa8efbf8e5381;
OriginalTerminal15 1be0e19917f69cf8bb876dd468e92cda3c54bc3d;
SourceGuardCollapse 7d796deb32b1473f1266edbc0ca6360dbf6097b6.

The public odd_factor/even_factor are the existing proofs with only private removed. No second normalization lemma is introduced.

## Finite certificate audit

A separate JavaScript decimal normalizer checked every literal table row with c=0 and c=1. All 5574 guarded transitions enter the declared next table; zero failures. Declared widths, complete source cuts 和 terminal15 shapes also pass.

| Stage | Rows | Accepted labelled transitions |
|---|---:|---:|
| 0 | 361 | 722 |
| 1 | 128 | 256 |
| 2 | 252 | 504 |
| 3 | 182 | 364 |
| 4 | 358 | 716 |
| 5 | 283 | 295 |
| 6 | 290 | 580 |
| 7 | 208 | 416 |
| 8 | 411 | 822 |
| 9 | 334 | 668 |
| 10 | 47 | 15 |
| 11 | 15 | 30 |
| 12 | 12 | 24 |
| 13 | 24 | 48 |
| 14 | 19 | 38 |
| 15 | 38 | 76 |

Independent arithmetic: norm processes x as digit=(x+c)%10, next carry=floor((x+c)/10). oddTail is the zip-sum of norm(S,c).digits and reverse(norm(reverse(S),1).digits). evenTail is the zip-sum of norm(S,c).digits.tail followed by (w+exit)%10, and reverse(norm(reverse(S),floor(w/10)).digits).

All two-inlet exits at tables12,13,14 are respectively0,1,0, as SourceGuardCollapse requires. This is finite computational review, not a substitute for the module's kernel-decide checks.

## Full-word semantics

Tracks i W means W=A++S for an actual earlier word A and a certified suffix S. At each step the chosen table inlet is the actual lowCarry t A. Its binary bound is derived from the full bounded source. odd_factor retains the actual reverse exit of S in the earlier output. even_factor retains its entire resulting earlier word.

The stage5 filter follows from the actual carriedBit-one output suffix[14,8,8]. It is not an independently supplied suffix choice. The stage9 cut cancels the actual packet[12,13,16]; one known coefficient moves into the preceding word while three known cells remain tracked. Using inlet0 for this cut is sound because operation9 is carry independent.

Every later carry guard is obtained by norm_append from the whole actual word. The new collapse argument first uses the actual first exit1, then derives successive exits0,1,0 from table membership. No carry is selected for convenience.

## Physical operator mapping

Stages0 through9 are exactly:
P++[14,14];
middle(s,...)++buffer(s+1);
returnedPrefix;
middle(s+2);
advance(s+2);
middle(s+4);
nextPrefix;
middle(s+6);
advance(s+6);
middle(s+8)=beforeNine.

Cutting beforeNine yields the original remainder K. The next six operations are
leftOdd(s+9) K1;
Recharge.leftPrefix(s+10) ... 6;
leftOdd(s+11) ... 1;
Recharge.leftPrefix(s+12) ... 9;
leftOdd(s+13) ... 1;
Recharge.leftPrefix(s+14) ... 17.
These are the existing PacketFourteen stems and finalStem without phase substitution.

## Exact conclusion and scope

OriginalTerminal15.original_terminal_fifteen assumes s%6=0, bounded P, 2<=P.length, actual carriedBit s P=1, and actual LinkedCarries(s+9)(remainder s P). It concludes finalStem(s+9)(remainder s P)=Q++[15].

original_U_terminal_fifteen obtains the length premise from the existing U(s)-prefix hypothesis. no_original_terminal_sixteen compares the actual last coefficient.

SourceGuardCollapse.original_linked_iff_first_carry proves that, in this same original source class, all four LinkedCarries equations are equivalent to the first actual exit1. original_terminal_fifteen_of_first_carry uses that equivalence. Thus the three later carries are no longer independent assumptions.

This is an all-width obstruction to terminal16 within the guarded original construction. It does not assert the first exit universally, actual later odd LEFT ports, a sustainable return, impossibility of other recuts or arbitrary ordinary continuation, or P196.

No semantic defect was found in the exact reviewed sources. Compilation remains pending.

## SourceTerminalData memory repair review

Replacement dc6ed6bff2d98accd0e76f96ade8320b6599bc2f preserves the table, operation and Guard definitions exactly. The public endpoints are unchanged. Successor indices are witness data only: checkEntry proves pick(nextTable,index)=some(operation) under each guard; mem_of_pick derives genuine membership, so out-of-range or default entries cannot establish an edge.

Each entries list is the zip of source rows and successor pairs. A separate exact equality entries.map Prod.fst=table proves complete row coverage and prevents silent truncation. all_from_slice joins each checked32-row slice with its checked remaining suffix via take_append_drop; final suffix checks are retained.

Independent recomputation checked all5924 labelled cases, including5574 active guards and350 vacuous guards, with zero invalid witnesses or missing source rows. This is a review of the memory repair, not a Lean compilation claim.
