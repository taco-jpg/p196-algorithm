# Independent source review: ZeroSevenFifth3

Status: SOURCE_ONLY PASS for original 49342f19f8262dc3afa6d373ee0faa668bafc8cd. Native compilation, same-object official replay 和 imported type/axiom acceptance remain pending. This review launches 0 native commands 和 changes 0 source bytes.

Reviewed source: OuterElevenZeroSevenFifth.lean.txt, Git blob 476a4702a8262625cc1ffb31c70ad6903bfd9a93, 8603 bytes, SHA256 0a9b61bfd2a9c8f0d12c49e3fadc34b5653134bb6725dec0f59ab8c18ef26237.
Reviewed full audit: ImportedAudit.lean.txt, Git blob d9f6c8d66ccd735dfcad5bf47843d44859f05a2b, 2725 bytes, SHA256 0127e42ef0851997a3c20d17d5aa08bafdd2b8034531bb3ae813f6b58e5e424c.

Reviewers: /root/runtime_and_verification inspected the scalar arithmetic, actual fifth-column carry transport, aliases, reflected indices 和 original Foundation APIs. /root/runtime_and_verification/controller_review independently inspected the three full public types, expanded imported examples, width exclusions, complete width8 arithmetic 和 time transport.

## Fifth scalar argument

From the two zero quotients, y+kn<=9 和 v+jn<=9. Thus both residues in heR normalize without a quotient: v=2*y+kn, giving y<=4. The incoming quotient1 和 hn<=1 force x>=9. Under the negation of x<=11, the explicit bounds12<=x<=18 和 hn<=1 put both x+1 和 x+hn inside[10,19]. Their residues normalize to x+1-10 和 x+hn-10; the emitted y is at least5, contradicting y<=4. This yields exactly9<=x<=11. Additional kn/jn upper bounds are unnecessary.

The proof uses by_cases for the upper bound 和 explicit residue normalizations. Its conclusion requires the displayed natural-number hypotheses only; the scalar argument introduces neither a finite experimental premise nor an additional future-state condition.

## Same-word physical transport

The accepted ZeroSevenFourth endpoint supplies the original U-prefix(1,7,10,9), width>=5, Q3=0, 和 reflected cut4(U,T,R)=(1,0,0), with the complete original clock 和 seventh-palindrome hypotheses.

The original folded_carry_transition API has high equation
carry q (L-i)=(q i+carry q (L-1-i))/10.
At index4, hindex4 rewrites L-1-4 to L-5, while the accepted cut4 values rewrite the left sides at L-4. These are precisely the three scalar quotient premises, for the same actual U,T,R.

The low carries computed from U0123 are U1=0,U2=0,U3=1,U4=1. At index3 the actual no-overflow emission gives T3=(9+1)%10+(9+1)%10=0. Bounded T3 carry then gives lowT4=0. The two index4 emissions therefore have exactly the scalar forms y=(x+1)%10+(x+hn)%10 和 v=y%10+(y+kn)%10.

The actual Admissible structures provide the coefficient bound18, the carry bound1, 和 the symmetry premises required by the original Foundation APIs. T 和 R aliases are definitionally the corresponding nextColumns expressions; no new representation, predecessor, or independent realization is selected.

## Width8 和 ordinary decimal transport

Widths5 和6 contradict folded symmetry at positions1/3 和2/3. At width7, the central coefficient9 is definitionally d3+d3, contradicting parity. Thus the first endpoint proves width>=8.

At width8, symmetry determines the complete paired word(1,7,10,9,9,10,7,1). Its least-significant-first value is18100071. The original FoldedDecimal.step_eq_word_value API takes the canonical input plus its exact columnSum representation; supplying U:=columnSum d8 和 the reflexive representation proof is correct. Coefficient10 is treated as a column sum, rather than a decimal digit.

The fixed successor-relative chain is18100071,35100252,60300405,110700711,227707722,455415444,899929998. Hence its fourth 和 sixth successors are palindromes. The calls orbit_add n1 4 和 orbit_add n1 6 bind these to the original n-relative times5 和7. The two ordinary decide goals state exactly these palindromes; native evaluation remains pending.

## Complete interfaces

The three public statement headers match their three expanded imported examples exactly after whitespace normalization. The audit contains the three corresponding axiom-print commands. The parent namespace resolves the unqualified theorem calls correctly.

1. canonical_0001000_zero_seven_fifth retains the original complete clock/seventh-palindrome/Q1=0/Q2=7 hypotheses 和 concludes8<=L with U4 in[9,10,11].
2. canonical_eight_prefix_17109 assumes only the complete canonical width8 row 和 U0123=(1,7,10,9), concluding the fixed successor 和 palindromes at times5/7.
3. canonical_0001000_zero_seven_first_hit_width explicitly adds hbefore: every s<7 is nonpalindromic. Its width8 case contradicts the palindrome at5, so it concludes9<=L.

The first-hit premise occurs only in endpoint3. Neither endpoint1 nor endpoint2 silently assumes minimality. Concrete source/API/specification defects found: 0. P196 remains unresolved.
