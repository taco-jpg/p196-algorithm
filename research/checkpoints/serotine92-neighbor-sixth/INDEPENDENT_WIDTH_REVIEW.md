# Independent source review: whole-word sixth widths

Status: SOURCE_ONLY_REVIEW_PASS for exact source commit cfc2b1c7456cb5c376312714d851aa29a0ed1190. Native verification remains pending. No incoming, inverse, or physical coverage proof was repeated.

## Frozen identities

- OuterElevenNeighborSixthWidth.lean.txt: blob 1db8b1f758a2e159c8b7f99eed16554801bd6d75; 4614 bytes; SHA256 e78d7f6412291e59ca00f77fb335aec8716e9af2d3276e391e00a133be0d4442.
- ImportedAudit.lean.txt: blob ad432ddebb6ced5021046448244114b03e798279; 2453 bytes; SHA256 da417f8df9815998bd6d81ba9f304ec628422d355fb5964fd8b39b84a3c0a856.

Both producer public headers were read at the same commit: ElevenFour blob f5119e5080a174018b30fe6ebe71e622d8ad83b5, TenNine blob 411a6f10b9e7c45d2d2c288b5daafbe84895bf44. Final producer sources at18aab388ae2d8583ea006f475ada3dc98f320a42 were subsequently read: ElevenFour blob514a1f4d09c3d6ded130ff3a97ee259b39dd0944 和 TenNine blob213be4691251443adc7d554dd1787b647d17bf34. Both public header lists are byte-identical to the reviewed contracts; only private remainder normalization changed.

## Complete type 和 API check

Namespace: P196.Actual196NongrowthAdjacency.OuterElevenNeighborSixthWidth.

The two endpoints are canonical_successor_two_eleven_four_width 和 canonical_successor_two_ten_nine_width. Both conclude 11≤L. Their complete public binder lists 和 conclusions match their ordinary imported audits after whitespace normalization.

Both preserve the identical predecessor n,d,W, target step n,e,L, initial 3≤L, three nongrowth carries, Q0=11, the literal1000 future clock, Q1=2, 和 the palindrome after exactly eight steps from n. The extra coefficient pairs are respectively U3=11,U4=4 和 U3=10,U4=9, where U=columnSum e L. No replacement predecessor, row, or time shift occurs.

The producer calls have identical full argument order. ElevenFour returns U5∈[5,6,7] 和 actual low/high carry ports0/0. TenNine returns U5∈[0,1,2,3,4,6,8,9] 和 actual low/high ports1/0. The ports are exactly carry U 5 和 carry U (L-5). Existing Neighbor supplies 8≤L through the appropriate original fourth-coefficient disjunct.

## Exhaustive remaining width cases

Paired symmetry is taken from canonical admissibility of the same target.

| Width | ElevenFour contradiction | TenNine contradiction |
|---|---|---|
|8|Index3 symmetry: U3=U4, contradicting11 和4.|Index3 symmetry contradicts10 和9.|
|9|Index3 symmetry: U3=U5, contradicting11 和 support5..7.|Index3 symmetry contradicts10 和 the exact support, whose members are all≤9.|
|10|Index4 symmetry: U4=U5, contradicting4 和 support5..7.|The reflected cut L-5 becomes5, so the same carry is both1 和0.|

The width8/9/10 split follows from 8≤L 和 the negation of 11≤L. All symmetry indices satisfy their closed bounds. After subst L, the source's change commands compute natural-number indices definitionally. List membership unfolds to the stated finite disjunctions; the remaining omega obligations are linear arithmetic.

The TenNine width10 exclusion requires the common-word port: coefficient support alone allows U5=9. ElevenFour needs only support; its unused ports have underscore-prefixed names.

No concrete type, clock, canonical binding, symmetry-index, port-identity, or Std syntax defect was found. The source uses by_cases, without unsupported by_contra. Sources 和 audits are unchanged. Compiler/replay/audit success is not asserted here. This is a conditional width exclusion, with no actual196 membership or P196 verdict.
