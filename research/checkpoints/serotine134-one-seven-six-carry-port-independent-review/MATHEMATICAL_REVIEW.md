# Independent OneSevenSix carry-port review

Current source/audit pair: 459faa47062958bdecb4e0a981b0a9ba2c7cd331.

The complete source/API review passes with native acceptance pending. The current proposition has eleven callers, including the supplied low and reflected carry lists. The reviewer found one static compatibility concern in the historical fc996 pair; the current pair resolves it with the exact +32-byte core-tactic replacement and leaves every public type/audit byte unchanged.

## 1. same-canonical-row

One predecessor r at k-1 is selected with its actual digits, width, admissibility and full column join. Every later cut and emission uses that same witness.

## 2. nongrowing-first-one

Nongrowing output outer1 is impossible from positive old outer column and zero outgoing carry. No Global theorem or additional orbit assumption is used.

## 3. growing-outer

Growth and outer1 force old outer10 and low1=1; the actual reflected-first bit b remains free.

## 4. second-cell

The second emission and reflected transition force old second6+9b, and the quotient identity gives low2=b.

## 5. third-cell

The third emission and reflected transition force old third9c, low3=c, c<=b and c<=h. All (b,c) pairs (0,0),(1,0),(1,1) remain; c=1 forces h=1.

## 6. essential-current-guards

Current low0000 and high0001 cuts are explicit public hypotheses. Width>=8 is not asserted from the three-digit prefix alone.

## 7. width-seven-same-cuts

At W=7, growth gives L=6. Reflection identifies old columns2/3 and the third reflected carry equals low3=c. Old growing output column3 becomes twice (10c)%10=0.

## 8. current-width-contradiction

The whole-column join gives current column3=0. Current low3=0 gives carry4=0, while supplied reflected3 at W-3=4 equals1. Thus W>=8 and L>=7.

## 9. full-api

All eleven public arguments, including both current-cut lists, are reproduced in the literal audit and supplied in the same order.

## 10. imports

The only direct import is Foundation. TwoNine is contextual and is not an imported proof or unstated premise.

## 11. width-variables

The new public proof uses L+1=W arithmetically and does not eliminate either width through subst.

## 12. compatibility-correction

The current pair changes only by_contra hnot to explicit Decidable.byContradiction plus intro. The original pair and static finding remain preserved; no native failure or mathematical correction is claimed.

## 13. eight-donor-authentication

All eight complete private declarations match their actual immutable donor sources. The full donor-module records copied by the author also match the independently read saved 518-check OuterOne and 739-check NineFourteen intake reports. These saved reports were read as text; no intake or accepted proof was rerun.

## 14. reviewer-independence

R134 authored the earlier accepted NineFourteen donor source that supplies five literal structural helpers. That pre-existing accepted reuse is disclosed. R126 authored the current new scalar/profile/width proof; R134 supplied only the reported one-line compatibility finding and independently reviewed the complete current source.

## Verification boundaries

The 136 executed static checks authenticate source, literal audit, full types, paired origins, complete inverse, eight donor texts and actual saved acceptance records. They are distinct from the 14 mathematical review findings and from the author's 103 checks. No scalar census, original endpoint, binary read, production intake, Lean run, accepted proof replay or ref mutation occurred. The source remains pending native compilation and imported-audit verification.
