# Task50: incoming classification of [9,7,3,4]

Status: SOURCE_ONLY_UNCOMPILED. The Lean source has no placeholder proofs or new axioms. Native compilation, official same-object replay, full imported-type audit 和 independent source review remain pending.

## Exact mathematical claim

For an actual canonical decimal orbit state at time k, width W≥5, with its first four symmetric column sums [9,7,3,4], the source proves W≥9, k>0, 和 k−1<k. It selects one actual canonical predecessor p at the same width W. This SAME p is Admissible, has terminal carry0, exact next width W, 和 transports every column to the given current state. Its four outer column sums are [4,13,11,1]; the five low carries are [0,0,1,1,0] 和 the five high carries are [0,1,1,0,1].

This is a necessary predecessor classification, without an occurrence assertion. Uniqueness concerns the displayed four-column pattern, not the full predecessor number.

## Excluding growth

The actual predecessor exists because the established canonical width bound gives positive k. Its width lies between W−1 和 W, so it has at least four columns.

Assume its terminal carry is1. The first current column sum9 forces predecessor outer column18 和 low carry1. The growing emission formula for current column1 then reads
7 = (p1+1) mod10 + (18+h) mod10,
where h is the actual high carry,0≤h≤1. The second summand is8 or9, contradicting7. Thus the predecessor has terminal carry0 和 the same width W.

## Four correlated nongrowing cells

The nongrowing cell relation is
y + 10(a+hi) = 2x + lo + b,
with a=floor((x+lo)/10), hi=floor((x+b)/10),0≤x≤18, 和 a,b≤1.

| Cell | Current y | Incoming low/high | Forced x | Outgoing low/high |
|---|---:|---|---:|---|
|0|9|0,0|4|0,1|
|1|7|0,1|13|1,1|
|2|3|1,1|11|1,0|
|3|4|1,0|1|0,1|

The source invokes the same actual carry function at all four cells; the bits are not independently selected witnesses. Three new bounded scalar diagnostics preserve their exact single satisfying rows in SCALAR_DIAGNOSTICS.json. These diagnostics are computational evidence only 和 are not the Lean proof.

## Exact short-width exclusions

At W=5, predecessor columns1 和3 must coincide by reflection, contradicting13 versus1. At W=6, columns2 和3 coincide, contradicting11 versus1. At W=7, column3 is twice its central digit, contradicting its odd value1. At W=8, low carry4 和 high carry(W−4) are the same carry, but the profile sets them to0 和1. Hence W≥9.

## Connection to the current research frontier

Task48's exceptional Task45 port [18,5+9u,6,9] has an incoming row [9,7,3,4] when u=1,v=0. Task50 fixes the next predecessor row 和 excludes its growing alternative. Task48 already excludes width8 for that selected branch; the new substantive information here is the fixed nongrowing predecessor [4,13,11,1] with complete correlated carries 和 actual clock transport. That next row remains an open continuation. P196 remains UNDECIDED.

## Formalization boundary

Eleven private utility declarations are literal from Task48 source756d 和 repaired Task33 source945. The only imported modules are the established Foundation 和 Prefix modules. All nine public binders, all four full/raw type maps 和 the exact imported application are recorded in API_INVENTORY.json. No pending Task48 or Task33 theorem is imported or treated as accepted.
