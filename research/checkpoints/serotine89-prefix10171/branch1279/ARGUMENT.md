# Fourth-column obstruction for the 12,7,9 branch

Status: complete scalar, transport, and consumer source; all new Lean
theorems remain SOURCE_ONLY_UNCOMPILED pending the separate targeted gate.
No native proof process, seed enumeration, or external publication was run.
Researcher94 retains the universal inverse and temporal classifications.

## Exact physical hypotheses for a consumer

Let B,C,D,E,F,G be one complete trajectory of admissible symmetric decimal
pairwords. Their widths are L,L+1,L+1,L+1,L+2,L+2, initially with L>=3.
Admissibility and the prefix (12,7,9) imply L>=6: symmetry excludes widths
3 and 4, and the odd middle coefficient excludes width 5. Every edge
is the original nextColumns edge at its stated source width. The actual
terminal carry clock is 1,0,0,1,0. Their first three coefficients are:

| Row | Prefix | Forward carries at cuts 2,3 |
| --- | --- | --- |
| B | 12,7,9 | 0,0 |
| C | 3,10,16 | 1,1 |
| D | 7,1,13 | 0,1 |
| E | 14,3,7 | 0,0 |
| F | 5,8,10 | 0,1 |
| G | 10,17,1 | Not needed |

Write b=B(3), c=C(3), d=D(3), e=E(3), f=F(3). For each row X of
physical width W_X, define its inward cut r_X(j)=carry X (W_X-j).
All inward carries below are binary, by the existing carry_bounded theorem.
The Lean record field b2 means r_B(2), c3 means r_C(3), etc. They are not
independently chosen ports in the intended physical consumer.

## Equations and deductions

The growth emission formula is

    nextColumns X W i = (X(i)+carry X i)%10 +
                        (X(i-1)+r_X(i))%10

for the positive interior indices used here. It is the existing
folded_emission_overflow combined with folded_delay_update. The nongrowth
emission is the existing folded_emission_no_overflow. Every inward update
is the second component of folded_carry_transition:

    r_X(i) = (X(i)+r_X(i+1))/10.

1. B->C: C(2)=16 implies r_B(2)=0. The update at B(2)=9 then forces
   r_B(3)=0. The update at B(3) gives b+r_B(4)<10, while C(3)=b+9.
2. C->D: D(2)=13 forces r_C(3)=0. Hence c+r_C(4)<10. Since c=b+9,
   this forces b=0, c=9, r_C(4)=0. The actual nongrowth emission is
   d=(9+1)%10+(9+0)%10=9.
3. D->E: E(2)=7 forces r_D(3)=1. Since d=9, its inward update forces
   r_D(4)=1. Thus e=(9+1)%10+(9+1)%10=0.
4. E->F: e=0 resets r_E(3)=0, independently of the binary r_E(4).
   Its actual growth emission gives f=0+(7+0)%10=7.
5. F->G: f=7 resets r_F(3)=0, independently of binary r_F(4).
   Since F(2)=10 and carry F 2=0, G(2)=(10+0)%10+(10+0)%10=0.
   This contradicts the proposed target G(2)=1.

The original guessed sequence b,c,d,e,f=0,9,9,0,7 is therefore forced
by these correlated physical scalar equations. The implication follows
directly from these equations; no search was performed.

## Formal source and boundary

Scalar.lean.txt imports only P196.Foundations.LychrelDigitSums and contains
the original three public statements, with their statements unchanged:

- P196.Prefix10171.Branch1279.forced_fourth_columns
- P196.Prefix10171.Branch1279.final_third_zero
- P196.Prefix10171.Branch1279.no_target_third_one

It now factors the common arithmetic through two additional public lemmas:

- `incoming_1279_forces_nine`: the first six scalar equations force
  B(3)=0 and C(3)=9. It uses only the five corresponding B/C carry bounds.
- `nine_fourth_forces_tail`: C(3)=9 and the eight C/D/E continuation
  equations force D(3)=9, E(3)=0, F(3)=7. It requires no incoming B row.

PhysicalTransport.lean.txt, authored separately by the environment agent,
attaches all physical column equations to the accepted Foundation APIs.
Its namespace is `P196.Prefix10171.Branch1279Transport`. Its canonical
adapter identifies the original successor and its actual width through
full canonical representations. Infinite tails outside the physical
width are irrelevant; no zero padding or independent inverse word is used.

Consumer.lean.txt imports the scalar and transport modules and exports:

- `P196.Prefix10171.Branch1279.physical_nine_fourth_third_zero`: for SAME
  C,D,E,F,G with widths W,W,W,W+1,W+1, W>3, C admissible, clock 0,0,1,0,
  the fixed C/D/E/F prefixes and C(3)=9 force G(2)=0. The proof derives
  all ten tail equations from those actual physical rows and carries.
- `P196.Prefix10171.Branch1279.no_physical_1279_chain`: for SAME B through
  G with the complete stated widths and clock 1,0,0,1,0, B admissible and
  L>=3, the fixed B/C/D/E/F prefixes cannot end with G(2)=1. It derives
  the six incoming equations, forces C(3)=9, and applies the shared tail.
  The incoming/tail derivations cover all fourteen distinct scalar
  equations; their two common C equations refer to the same C row.
- `P196.Prefix10171.Branch1279.canonical_orbit_nine_fourth_third_zero`:
  the shared tail on five full canonical representations of consecutive
  values of the original `Lychrel196.orbit n t` through time t+4.
- `P196.Prefix10171.Branch1279.no_canonical_orbit_1279_chain`: the full
  forbidden chain on six full canonical representations of one original
  orbit at times t through t+5. Specialization to n=196 is direct.

Every used scalar carry in Consumer is instantiated with its same-row
actual carry. All bounds come from `carry_bounded`, all forward carries
from the fixed physical prefixes, and all inward recurrences from
`local_facts.high_eq`. Admissibility propagates along the actual edges.
The source contains complete proof terms and no pending mathematical hole;
Lean elaboration, accepted object production, replay, and dependency audit
remain unperformed. A generic exclusion of the entire 10,17,1 branch does
not follow: the other incoming branches remain with researcher94. The
shared tail is the exact reusable result requested for that separate work.

The current three-control hosted gate is a separate frozen scope. These
new scalar sources are not claimed checked by it.
