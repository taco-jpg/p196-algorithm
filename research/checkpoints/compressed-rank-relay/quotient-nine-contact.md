# Quotient-nine exact front-contact relay (finite)
Let h≥5, X=10^h. Use original f(n)=n+reverse10(n). The following sparse polynomial rows all have their true decimal widths and are nonpalindromes.

|row|literal integer|literal reversal|width|
|---|---|---|---|
|n0|270X²−70X+61|160X²+40X−38|2h+3|
|n1|430X²−30X+23|320X²+80X−76|2h+3|
|n2|750X²+50X−53|750X²−60X+57|2h+3|
|n3|1500X²−10X+4|4000X²+1000X−59|2h+4|
|n4|5500X²+990X−55|5500X²−110X+55|2h+4|
|n5|11000X²+880X|8800X+11|2h+5|
|n6|11000X²+9680X+11|11000X²+8690X+11|2h+5|

Each row adds to its literal reversal to produce the following row, so original calendar F,F,G,F,G,F. The final two rows have different reversal despite matching outer digit(s). Let P=1000X²+880X+1, literal palindrome "1", h zeros, "88", h zeros, "1". Then 10P=10000X²+8800X+10 is nonpal and f(10P)=11P=n6. Thus n0 and the width+2 Pal1 source 10P are in the same safe component. This is a finite role change only, not a Lychrel proof. The Pal1 source itself need not be a literal forward image; its safe edge is to the same already reached n6.

Original Lean `QuotientNineContact.lean` constructs each word with two h-digit padded lower blocks and its exact true-width high cap. It evaluates each reversal using exact padded reverse of a small cap or its complement and then the original reverse10. The row formula proof avoids any symbolic carry assumption. Exact source blob fb05b245a71d1042e22720cf24372c0d53c794c9 independently passed strict Lean 4.19 and official lean4checker for all five printed endpoints, using only standard axioms. Exact BigInt checker passed 10 h values, 70 original clocks including the Pal1 alias, and 2,958 digit columns. 

Motivation: n0=9U with U digits 2/9 using anti-pal mask bits 1 0^h 1^h 0 low-first. Its first two quotient palettes convert 2/9→4/7→3/8. A reflected borrow at the outer singleton produces a true width gain, then a lag2 derivative transfer; first-run cancellation produces the Pal1 contact. This broader nonuniform mechanism is not included as a general Lean theorem here. For arbitrary internal runs it produces marker defects rather than a closed palette. No regenerative extension is claimed.

Related scope: n0's true folded raw [3,12]9^(h−1),c6 is an odd-centered sibling, not identical to the even N75 ancestor. n6=11K(h+2,h+1)+1089·10^(h+1), but these have different folded raws ([2,2]0^(h−1)[17],c12 vs [2,1]9^(h−1)[17],c14), so no multiplication or defect-removal edge is inferred.
