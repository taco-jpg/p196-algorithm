# SAME u5=15 / q6=17: earlier six-column restriction

Status: SOURCE_ONLY_UNCOMPILED. This packet contains Lean source and full imported contracts. Its DATA comparisons do not elaborate or kernel-check the proofs.

## Exact scope

The original guarded theorem from 7a2804d4e1583e80c2045d0425d6fddbf0ab1a4f remains unchanged. The new raw theorem retains its full System, GrowingTenJoin, EightAcceptedIncoming and EightFifteenSeventeenPorts first. In particular, A6=4, A7=9, q7=18, the genuine nine state at7, all true carry ports, and the supplied first-exit bound k>=5 remain.

The selected actual theorem is a compact pointwise application to the existing System, Join0, IncomingB and SAME beforeB/beforeC fields. It returns the whole guarded result and both original maps first. Root owns the single unified Original9 attachment, whose existing q4=8/u5=15/q6=17 guard supplies these fields. This source does not redefine that endpoint or add an Original9 caller premise.

Notation: ordinary cut c_X(i)=carry X i; reflected cut beta_X(i)=carry X (width_X-i). All cells below are extracted from the complete physical maps on the SAME rows. The scalar helper variables are not independent new history choices.

## Nongrowing B -> A

The existing high-fifth supplier gives A4=9, A5=16, c_B(4)=1 and beta_B(4)=0. At each column the exact equation is

    A_i + 10*(c_B(i+1)+beta_B(i))
      = 2*B_i + c_B(i) + beta_B(i+1),

with both true carry recurrences and all coefficient/bit bounds.

Column4 has two possibilities. If c_B(5)=0, B4=4 and beta_B(5)=0. If c_B(5)=1, B4=9 and beta_B(5)=0. Column5 then fixes B5=8 or7 respectively, c_B(6)=0, and beta_B(6)=c_B(5).

Before applying the already-proved A6=4 selection, the exact A6=4/13 correlations are:

| A6 | B4 | B5 | B6 | c_B(5) | beta_B(5) | c_B(6) | beta_B(6) | c_B(7) | beta_B(7) |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 4 | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 13 | 4 | 8 | 6 | 0 | 0 | 0 | 0 | 0 | 1 |
| 4 | 9 | 7 | 12 | 1 | 0 | 0 | 1 | 1 | 0 |
| 13 | 9 | 7 | 16 | 1 | 0 | 0 | 1 | 1 | 1 |

These are symbolic consequences of the three true cells, with a case split on c_B(5)=0. No numeric enumeration or inverse table is run. The old guarded theorem selects A6=4; its rejected A6=13 possibility is not reintroduced.

## Full SAME C -> B and E1 -> C

C starts [2,14,11,17]. The true column3 cell into B3=16 gives c_C(4)=beta_C(4)=1. The two surviving B alternatives force:

| B4..6 | C4..6 | C cuts5 | C cuts6 | C cuts7 |
|---|---|---|---|---|
| [4,8,2] | [11,13,10] | (1,1) | (1,1) | (1,1) |
| [9,7,12] | [14,3,6] | (1,0) | (0,0) | (0,0) |

Each ordered pair is (ordinary, reflected). E1 starts [1,7,5,18], maps nongrowingly to C, and has c_E1(4)=beta_E1(4)=1. Its corresponding exact cells give:

| C4..6 | E1_4..6 | E1 cuts5 | E1 cuts6 | E1 cuts7 |
|---|---|---|---|---|
| [11,13,10] | [15,6,5] | (1,0) | (0,0) | (0,0) |
| [14,3,6] | [16,11,2] | (1,1) | (1,0) | (0,1) |

## Growing E2 -> E1 removes only the first B alternative

E2 starts [10,15,9,8], has width J with J+1=L, true terminal carry1, c_E2(4)=0 and beta_E2(3)=0. The exact growing equation is

    E1_i + 10*(c_E2(i+1)+beta_E2(i-1))
      = E2_i + E2_(i-1) + c_E2(i) + beta_E2(i).

The reflected recurrence at the current coefficient is retained, as is the shared ordinary cut.

For E1_4=15, column4 forces E2_4=7 with cut5=0/beta4=0, or E2_4=16 with cut5=1/beta4=1. The first phase cannot produce E1_5=6: its exact cell requires an output at least7. The second phase forces E2_5=9, c_E2(6)=1 and beta_E2(5)=beta_E2(6)=0. Column6 then requires E1_6>=9, contradicting the SAME nongrowing extraction E1_6=5.

This is a contradiction for the B4=4 alternative under the supplied complete maps. It is not an exclusion of the whole q6=17 branch.

## Retained correlated family

For B4=9 the true maps retain B4..6=[9,7,12], C4..6=[14,3,6], and E1_4..6=[16,11,2], with every cut in the second rows of the tables above.

The growing column4 retains two correlated possibilities:

- E2_4=8, c_E2(5)=0, beta_E2(4)=0.
- E2_4=17, c_E2(5)=1, beta_E2(4)=1.

Column5 initially allows E2_5=3 or12 with their true cuts. The SAME column6 output E1_6=2 rejects the former and forces:

    E2_5=12, c_E2(6)=1, beta_E2(5)=1,
    E2_6=9, c_E2(7)=1, beta_E2(6)=0, beta_E2(7)=0.

Both column4 phases remain. The existing actual supply also keeps its original n=beta_E2(4) record and center qualification; n is never silently fixed.

This is necessary compatibility only. No complete symmetric word or actual196 occurrence is asserted. The next joint column, its inner reflected cuts, and the remaining whole guard/center conditions stay outside the proved record.

## Actual supply without a new Original9 premise

The latest parent already retains SAME B/K and C/H records. They give K=L, H=K, canonical C at (t-9)-2=t-11, its prefix and full nongrowing C->B map. The copied existing supply helper calls actual_two_fourteen_incoming_history from source548575 once on that exact C. Its complete result is retained: canonical E1 at t-12, canonical E2 at t-13, I=H=L, J+1=I, widths, full maps, true terminal carries, prefix and carry-port records, n, and the existing center condition.

The raw room8<L comes from EightEntrySystem. It implies all used columns lie inside C/E1 and the growing E2 width. No new caller age, room, independent word, FwdW3 membership or classifier is assumed.

The compact actual theorem retains the complete supplied System/Join/Incoming/SeventeenPorts and both SAME B/C maps first. It does not replace any Original9, FirstGReturn or PostReturn predicate. Root owns the application to the whole latest history. The previously published cumulative e82f draft and its audits are preserved as unselected source history; the scope change does not alter the raw mathematics.

## Custody and verification scope

New raw source: 248b9310cb98a84360a676df4970ac37346194d1.
New actual source: 45e3e3ccc73dee80ac308cf1ea9845851aae3126.
Public audit:6 examples/89 arguments/2 bodies (raw5/66 and pointwise actual1/23).
Additional used-contract audit:8 examples/34 arguments/7 bodies.
Combined imported audit:277 examples/2167 arguments/152 bodies; the original263/2044/143 audit is literal.

Only immutable blob creation and whole readback plus JS text/DATA checks are performed. No host, Lean invocation, provider proof, enumeration, native gate, branch or ref action is claimed.
