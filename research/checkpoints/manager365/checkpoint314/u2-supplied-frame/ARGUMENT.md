# Supplied seven-step frame: six-column refinement

Status: SOURCE_ONLY_UNCOMPILED. No Lean invocation, kernel replay, axiom-audit execution, provider reproof, host process, or branch/ref mutation occurred in this increment.

## Exact statement and retained scope

The only new public theorem is
Actual196TwoFourteenSuppliedSixColumns.seven_step_six_columns_refinement.
Its 28 arguments are the 26 literal frame parameters, the complete supplied SevenStepFrame, and the six-prefix equation for the same d/L:
[2,14,11,17,9,11].

The conclusion first returns that entire SevenStepFrame on the identical t,L,d,e1,...,e7,J1,...,J7,p,z,r,n0,n4,a,b,c,n7, then returns the same six-prefix equation. It appends L >= 14, three six-prefix equations on the existing e1/e2/e3, n0 = 1, and thirteen actual carry equalities. It chooses no new predecessor or canonical representation and imposes no age or width hypothesis beyond the supplied frame.

The original frame's later e4/e5/e6/e7 rows and all p,z,r,n4,a,b,c,n7 conditions are retained literally; none is refined or discarded. The theorem does not construct a SevenStepFrame from the Original9 caller. It is a specialization of a supplied complete frame, not a branch exclusion.

## Actual rows, widths, and rooms

Write X = columnSum e1 J1, Y = columnSum e2 J2, and Z = columnSum e3 J3. For a row Q of width K, write c_Q(i) = DecimalDigits.carry Q i and beta_Q(i) = DecimalDigits.carry Q (K-i).

The first three frame records provide, without a new existential choice:

| Source | Same destination | Mode | Width relation |
| --- | --- | --- | --- |
| X/e1/J1 | columnSum d L | nongrowing, c_X(J1)=0 | J1=L |
| Y/e2/J2 | X/e1/J1 | growing, c_Y(J2)=1 | J2+1=J1 |
| Z/e3/J3 | Y/e2/J2 | nongrowing, c_Z(J3)=0 | J3=J2 |

Each PreviousColumnRow includes its own canonical source at its literal predecessor clock and its full pointwise nextColumns map. NormalizationBridge.canonical_admissible is applied separately to those three canonical sources. The original frame gives 8 <= L and 7 <= J2,J3, so every source/destination index 4 and 5, and every carry cut through 6, is valid before any improved width bound is proved.

The true inlet ports used are:
- X: c_X(4)=1, beta_X(4)=1.
- Y: c_Y(4)=0, beta_Y(3)=0, and n0=beta_Y(4).
- Z: c_Z(4)=1, beta_Z(4)=0.

These are literal fields of TwoFourteenNongrowingPorts, OneSevenFiveGrowingPorts, and FiveSevenNineNongrowingPorts. In particular n0 is not reinterpreted as an independently chosen bit.

## Exact nongrowing and growing cells

The copied private adapters use the accepted forward and reflected recurrences on the same row. Their Nat indices are normalized explicitly:
K-1-i = K-(i+1), and K-i+1 = K-(i-1) when 0<i<K.

For a nongrowing cell with x=Q(i), y=nextColumns Q K i, l=c_Q(i), h=beta_Q(i), lo=c_Q(i+1), bi=beta_Q(i+1), the full Cell predicate states
x<=18, all four ports<=1,
lo=(x+l)/10, h=(x+bi)/10,
y+10(lo+h)=2x+l+bi.

For a growing cell, previous=Q(i-1), outer=beta_Q(i-1), b=beta_Q(i), with the other variables as above, GCell states all corresponding bounds and
lo=(x+l)/10, b=(x+bi)/10,
y+10(lo+outer)=x+previous+l+b.

No port is replaced by an independent bounded scalar in the public proof: every Cell/GCell instance contains the actual carry functions of the supplied e1/e2/e3 word and width.

## First row: X[4]=14 and X[5]=5

The supplied destination values are dColumn[4]=9 and dColumn[5]=11.

At index4 the true map and inlet fields instantiate Cell X4 9 1 1 cX5 betaX5. Its quotient and emission equations force:
X4=14, cX5=1, betaX5=0.

The SAME successor cuts feed index5, which instantiates Cell X5 11 1 0 cX6 betaX6. This forces:
X5=5, cX6=0, betaX6=0.

Together with the original frame prefix [1,7,5,18], the same e1 row has six-prefix [1,7,5,18,14,5].

## Growing row: Y[4]=15, Y[5]=9, and n0=1

The two growing cells are used jointly. Put x=Y4, y=Y5, lo=cY5, b=betaY4, bi=betaY5, nextLow=cY6, nextBack=betaY6. They are exactly:
GCell x 8 14 0 0 lo b bi,
GCell y x 5 lo b nextLow bi nextBack.

The first cell gives x+b=6+10lo. If lo=0, the quotient constraints force x=6 and b=0; the next cell then requires a quotient/carry inconsistent with y+bi=10 nextLow-1. Hence lo=1. Its first-cell constraints force b=1 and x=15.

The second cell then gives y+bi=10 nextLow-1. Its true forward quotient forces nextLow=1, y=9, and bi=0. Its true reflected quotient forces nextBack=0.

Thus Y4=15, Y5=9, cY5=1, betaY4=1, cY6=1, betaY5=0, betaY6=0. The literal port equality n0=betaY4 now gives n0=1. With the unchanged [10,15,9,8] prefix, e2 has six-prefix [10,15,9,8,15,9].

## Third row: Z[4]=7 and Z[5]=4

At index4 the supplied nongrowing map Z -> Y and original Z inlets instantiate Cell Z4 15 1 0 cZ5 betaZ5. This forces Z4=7,cZ5=0,betaZ5=0.

At index5 the same map and just-derived cuts instantiate Cell Z5 9 0 0 cZ6 betaZ6. This forces Z5=4,cZ6=0,betaZ6=1.

With the original [5,7,9,14] prefix, e3 has six-prefix [5,7,9,14,7,4].

## Width improvement after every prefix and cut

Only after all three six-prefixes and their cuts are established does the public proof derive new width bounds.

First the supplied d/L six-prefix and original L>=8 imply L>=12:
- L=8 would identify the symmetric coefficients3 and4, but they are17 and9.
- L=9 would identify coefficients3 and5, but they are17 and11.
- L=10 would identify coefficients4 and5, but they are9 and11.
- L=11 makes coefficient5 the true paired center, which is even; its supplied value11 is odd.

If 14<=L failed, J1=L and J2+1=J1 would leave J2=11 or J2=12:
- At J2=11, Y5 is the true center. Admissible supplies evenness, contradicting Y5=9.
- At J2=12, J2-6=6. The derived equalities cY6=1 and betaY6=0 would assign different values to the identical carry term.

Therefore L>=14. Neither L>=12 nor L>=14 is used to derive any earlier Cell/GCell instance, inlet, coefficient, or carry.

## Exact appended cuts

| Same row | Forward cuts | Reflected cuts |
| --- | --- | --- |
| X/e1/J1 | cX5=1, cX6=0 | betaX5=0, betaX6=0 |
| Y/e2/J2 | cY5=1, cY6=1 | betaY4=1, betaY5=0, betaY6=0 |
| Z/e3/J3 | cZ5=0, cZ6=0 | betaZ5=0, betaZ6=1 |

## API, audit, and residual

The source has one public theorem and twelve private declarations. The complete public audit has1 assertion/28 explicit inputs. The imported audit has20 assertions/89 explicit inputs and14 complete definition-body checks. The combined audit has21 assertions/117 inputs/21 axiom queries/14 body checks. It includes the full PreviousColumnRow and SevenStepFrame bodies, all three used original port predicates, exact canonical/admissible/transition interfaces, and the recursive carry/segment equations. The assertions are source-ready obligations; no actual axiom output is claimed.

Five private adapters are literal copies from selected source7a2804d4; this is source reuse, not a new claim of native admission for that donor. No existing source, public contract, frozen audit, or provider object was edited.

This result rules out supplied-frame realizations at widths8 through13 and determines the displayed three rows and cuts. It does not exclude the u2 arm, force a later p/z/r alternative, or show that the full frame cannot exist at larger widths. The deeper residual and Original9-to-frame supply remain with the existing owners.
