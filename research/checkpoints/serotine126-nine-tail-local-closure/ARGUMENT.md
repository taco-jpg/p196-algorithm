# Parameterized nine-tail closure: exact local obstruction

Status: SOURCE_ONLY_NATIVE_PENDING. No compiler, replay, imported audit, old proof, original artifact, or ordinary-seed census was invoked.

## Outcome

The finite equations currently exposed by the incoming and forward prefix interfaces do not by themselves close the proposed next-column invariant. One explicitly fixed correlated patch has initial Q[0..9] = [7,4,9,9,9,1,9,9,9,16], while retaining all six preceding local edges F→E→P→S→V→R→Q and the nine selected forward edges. It satisfies every low/high recurrence and every displayed emission, the complete clock sequence, the seven forward head pairs, the established seventh/eighth conclusion fields, and all applicable growing-nine upper-cut consequences inside the patch. Its displayed terminal prefix is [8,8,0,3,9,9,9,9,9,9].

This is a counterstate to the finite LOCAL implication only. It is not a full symmetric word, an admissible orbit, an actual196 occurrence, or a counterexample to any canonical theorem. No existing cover or exclusion changes.

## Exact indexing

Rows0..15 mean F,E,P,S,V,R,Q,Q1,Q2,Q3,Q4,Q5,Q6,Q7,Q8,Q9. Q is row6 of the table; forward row6 is table row12. Columns0..9 are displayed. Each low-cut and reflected-side high-cut row has indices0..10. The same cut value is used in its row recurrence and both neighboring emission formulas.

For C=coefficient, l=lowCut, h=highCut, the checked local laws are:

- l[k,0]=0, all coefficients≤18, all cuts≤1.
- l[k,j+1]=(C[k,j]+l[k,j])/10.
- h[k,j]=(C[k,j]+h[k,j+1])/10.
- Nongrowth: C[k+1,j]=(C[k,j]+l[k,j])%10+(C[k,j]+h[k,j+1])%10.
- Growth at j>0: C[k+1,j]=(C[k,j]+l[k,j])%10+(C[k,j−1]+h[k,j])%10.
- Growth at j=0: C[k+1,0]=C[k,0]%10+1.

Every applicable established growing-nine consequence is retained: if h[k,0]=1, C[k,j]=9, l[k,j+1]=0 and h[k,j+1]=1, then h[k+1,j+1]=0.

The clock list across the16 displayed rows is [0,1,0,0,1,0,0,1,0,1,0,0,1,0,0,0]. The selected Q..Q8 sublist is exactly010100100.

## The particular transition that survives

The incoming patch is:

| row | coefficients0..9 |
|---|---|
| F | 6, 0, 9, 10, 0, 4, 4, 17, 13, 9 |
| E | 12, 1, 9, 0, 1, 8, 9, 15, 8, 0 |
| P | 3, 4, 10, 9, 1, 9, 18, 5, 14, 8 |
| S | 6, 9, 0, 9, 4, 9, 16, 12, 8, 18 |
| V | 12, 18, 0, 18, 9, 9, 13, 5, 18, 17 |
| R | 3, 12, 9, 9, 9, 0, 4, 9, 14, 17 |
| Q | 7, 4, 9, 9, 9, 1, 9, 9, 9, 16 |

The critical port assignments are:

- E6=9, lowE7=0, upperE7=1; the accepted growing boundary gives upperP7=0, which the patch retains.
- P7=5, upperP8=1; S7=12, upperS8=0; V7=5, upperV8=1.
- P8=14, upperP9=0; S8=8, upperS9=1; V8=18, upperV9=1.
- R8=14, lowR9=1, upperR9=1; Q8=9 and upperQ9=1.
- P9=8, upperP10=1; S9=18, upperS10=1; V9=17; R9=17, upperR10=1; Q9=16.

This is different from the earlier reduced V/R invariant failure. It retains two more incoming rows F/E, the full selected forward local window through the terminal prefix, and the applicable growing-boundary consequence. It also differs from the older (10,0) sixth-profile collar.

The fixed terminal rows are:

| row | coefficients0..9 |
|---|---|
| Q1 | 14, 8, 18, 18, 18, 3, 9, 9, 9, 12 |
| Q2 | 5, 13, 17, 18, 18, 12, 13, 9, 9, 2 |
| Q3 | 11, 7, 16, 18, 18, 6, 7, 9, 9, 5 |
| Q4 | 2, 9, 14, 16, 18, 15, 13, 16, 18, 14 |
| Q5 | 5, 9, 9, 14, 18, 12, 8, 14, 18, 9 |
| Q6 | 11, 9, 9, 9, 18, 5, 18, 9, 18, 0 |
| Q7 | 2, 2, 0, 0, 9, 14, 14, 9, 9, 9 |
| Q8 | 4, 4, 0, 1, 9, 9, 9, 9, 9, 9 |
| Q9 | 8, 8, 0, 3, 9, 9, 9, 9, 9, 9 |

In the surviving forward arm, G3=0, G4=G5=G6=1, forward row6 coefficient7=9 and coefficient8=18, but the next upper cut H6 is0. Consequently the proposed shifted implication H4=1→H5=H6=1 is not supplied by the displayed terminal equations: H4=H5=1 and H6=0 remain locally compatible. The theorem checks this fixed port assignment; it does not search for possible states.

## A new reusable adjacent-output bound

The separate scalar endpoint proves:
p=(x+1)%10+(a+(x+c)/10)%10,
q=(y+(x+1)/10)%10+(x+c)%10,
x≤18, c≤1
imply p≤q+a+2.

Both formulas share the SAME c and quotient. The proof uses
(x+1)%10+(x+c)/10≤(x+c)%10+2,
the remainder bound, and nonnegativity. It has no independent-bit or width premise.

For the previously considered incoming arm E7=15,P8=12, this gives P9≥5, excluding a proposed P9=1 continuation. The surviving patch instead has E7=15,E8=8,E9=0 and P8=14,P9=8, which satisfies14≤8+5+2. Thus this extra ancestry constraint eliminates one tempting local arm but does not close the complete next-column argument.

## Exact missing global obligation

The names lo and hi are port functions in this certificate. No theorem identifies them with carry of any complete row. A full physical realization would still need:

1. One actual width for each row, with the exact growth increments.
2. Complete admissibility, including coefficient reflection and any center parity.
3. Equality of the displayed low/high cuts when their actual indices meet, plus carry0 at the true boundary.
4. Every full-row successor equality, including all undisplayed columns.
5. The entire terminal row low, rather than just its ten displayed coefficients.
6. For an actual196 result, the canonical orbit supplier at the same times.

The source imposes none of these missing conditions silently. The root's canonical central-high result is therefore compatible with this obstruction: a high undisplayed center and the simultaneous far-port matching remain substantive obligations. A valid inductive closure must retain enough global matching or another invariant to reject the displayed transition; the three initial nines and current finite local state alone are insufficient.

## Source and verification framing

Paired source/audit: 9bd9e7034d6355fec9e95d3cd1da5981c88826df.
Source file: sources/NineTailLocalClosureObstruction.lean.txt.
Audit file: sources/ImportedAudit.lean.txt.

The module imports only Std. Forty-six opaque, closed per-row/per-edge/per-port certificates check the one displayed table; Fin.cases assembles them without evaluating a nine-step candidate or enumerating input states. Public imported examples expose both complete theorem types. All source bodies remain uncompiled, with no claimed kernel or axiom acceptance.

The author performed fixed arithmetic identity checks on this explicit table. The first handwritten draft had its last forward high outlet0 and failed the terminal-prefix condition; it was not published. Correcting that specific outlet to1 yields the preserved table. This was a fixed-candidate algebra check, not a state search or ordinary-seed enumeration. All final exact checks are recorded in STATIC_CHECKS.json.
