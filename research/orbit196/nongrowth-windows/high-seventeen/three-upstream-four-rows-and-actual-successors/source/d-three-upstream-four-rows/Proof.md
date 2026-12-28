# D3 upstream four-row intersection

SOURCE_ONLY_UNCOMPILED. One source build 和 one source comparison pass254 checks/11 findings without corrections. Full arities23/13, ten helper calls56 operands 和 all36 audit operands are retained.

For four SAME nongrowing maps K→J→C→B→F, take current lower carries1001, reflected carries0001, 和 F∈{5,6,14,15}. Reflected-zero J/C force following lower0/0. Reflected-one B plus current lower1 force following lower1. If following K lower were1, the equations would force K9,J9,C18, contradicting reflectedCzero. Thus the following lower frame is0001.

Let x,y,z,w be the following K/J/C/B reflected bits. The balances become J=2K+1+x,C=2J+y,B=2C+z,F+20=2B+1+w. Consequently F+11=16K+8x+4y+2z+w. Since the bit sum lies in0..15 和5≤F≤15, exact integer bounds force K1.

The four rows are:
F5: K1,J3,C6,B12; following reflected0000.
F6: K1,J3,C6,B12; following reflected0001.
F14: K1,J4,C8,B16; following reflected1001.
F15: K1,J4,C8,B17; following reflected1010.

The companion mixed-growing theorem retains previous M9,current lowerM0,previous reflectedM1,current reflectedM1. Its balance is M=K+10n, with M≥9. For K≤8, integrality forces n1, yielding M=K+10 和 following lowerM1. The following reflectedM remains free. This weakens the older K5-or6 premise; the matched-one-eleven theorem has a different phase 和 is not invoked.

The source comparison verifies19 quotient certificates,17 affine identities, the complete input/output types, every helper argument, each constructor 和 both fully qualified axiom queries. Four private helpers are byte-identical to08606, whose independent362/18 review is reused. No old scalar suite or orbit search is rerun. Native compilation, independent review 和 actual original24 attachment remain separate.
