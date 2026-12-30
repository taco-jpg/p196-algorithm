# Frontier Native38 pre-entry syntax repair

Status: SOURCE_ONLY_UNINVOKED. Root retains sole native ownership.

The bounded sweep covers the29 current owned pending modules. It changes14 Actual sources:34 record-field alignment sites 和 four surplus standalone `rfl` commands. All217 declaration headers,180 other declaration blocks, imports, namespace/open lines, options 和80 ordered audit commands remain exact.

## Concrete findings

Lean4.19 `structInstFields` invokes `sepByIndent`. Its item parser enforces `checkColGe` after explicit commas as well as newline separators. Each repaired record now starts its first field on a new line at the existing continuation indentation. The held71 comma-only intermediate `e3b4cb16162c6cf23f4dc47b57d1f8f59dca80f0` is retired without invocation; the direct original71→current inverse begins at `cfdd552dbd51da5b29a9c2c13d33c979efb84e53`.

The four deleted `rfl` commands follow `rw` commands that already close literal high-digit equalities in Y, AA 和 AB. No other proof tactic, proposition, scalar carry identification, row, crop, width condition or original caller premise is changed.

## Exact replacements

| Module suffix | Original Git blob | Current Git blob | Audits |
| --- | --- | --- | --- |
| Terminal29ThirteenSixteenRefinedActual | cfdd552dbd51da5b29a9c2c13d33c979efb84e53 | 34a2dd0bda26f923aab5e7d3eb2e5fa5cf1aecc3 | 7 |
| Terminal29ThirteenSixteenFifthActual | bc14d327f94e1756a9197def6dc7890faa54a606 | 06bfae37eaaaa3e9e509672e6103af6ebcdeb4ea | 6 |
| Terminal13SevenTenThirteenNineHighSixthActual | 4620967fac385f7e3d68b014aa264049251aafd9 | 3ffc584bb6cdf7db101b11892691a63b94a1ce5c | 4 |
| Terminal13SevenTenThirteenNineHighEarlyActual | fa67542e6b22f7d422f2a8ba0abb4e16b548aeda | 273445d44db5f5d378664f8540c18444ec557281 | 4 |
| Terminal13SevenTenThirteenNinthTwelveClosedActual | caa73997874565a69bad652e9e381593c7695038 | 972cfdcb9c5b809cd2fb0e328d113b6215bb9497 | 7 |
| Terminal13SevenTenThirteenNinthTenClosedActual | 1dea86edd995c6c6cdb6de6b2e0174c509de905a | 560477a886951e31f72d46a82af35fa24b2e99be | 10 |
| Terminal13SevenTenThirteenFifteenLateClosedActual | d93a4f283a95074a1fe910ed18862dde2608166f | d9f0f742f8f9f9d419f1d1d03b8fe2446389a1d2 | 7 |
| Terminal13SevenTenThirteenFourteenNinthActual | f927abc8aea8c51b695b53f1d661ffbcab80abd8 | 772904db5871dc776dd5c061e31917f1c0e15255 | 6 |
| Terminal13SevenTenThirteenFourFiveReturnActual | da196cd832d7c386ceccfe835e0eabffc4f17d19 | 2f5ef56ab56b9bfd7a7fb65ce523e76dc74f5769 | 4 |
| Terminal13SevenTenThirteenTwentyOneFourClosedActual | d8e002e600d0056f0728c0087f4a23b2e674d53c | ebc9e76f9e8beae0b961e5ec4aabcf340ee8fa0d | 7 |
| Terminal13SevenTenThirteenFiveTenthActual | 6f5a39b0880176feefebf356c652eec5bed570a6 | 2093f5c9b67ef4468b8305a9efc557f348c21114 | 8 |
| Terminal33SevenTwelveEightSmallFifthActual | 26b0868a8fcd6c047a849992c6ffd4289aba31d7 | 1e660baaccfab9848e77d50b3250c8316aa336e6 | 2 |
| Terminal13SevenTenThirteenFiveZeroReturnActual | 7bd8ce82d007038d99a60e60f6558aad0f38518d | 37c25c9292a3af4095faee3da1bb08d2abdcb081 | 5 |
| Terminal33SevenTwelveEightFiveFutureActual | fba2d63ed73569900b221806feaff2f7943eaee1 | fd09d7e76316cd66c5f3738a10f6a64dbd7e6f16 | 3 |

## Complete packet

- REPLACEMENTS.json: 4ea32b52124462813e4c6310c06072821e397ccc.
- EXACT_INVERSE.json: c369843f9a1465d35a76b17cb22e5b0cd85e080c.
- COMPLETE_API.json: ac0170d2961e785e23f36ec7fb175193d00e0511.
- SYNTAX_BASIS.json: 0b202a19acd5f7e6f59655f71658412f110835e8.

Every original-to-current inverse is direct; no intermediate is required by the controller. The packet retains old/new full source bytes, exact forward/reverse operations, every own declaration,851 called declarations,63 whole dependency sources, complete current subjects 和 source/type/body hashes. All source blobs 和 complete API/inverse were independently fetched byte-for-byte.

The direct-import scan covers63 import statements across the29-module scope. No missing module, unresolved qualified project name or unqualified ActualPrefixForward helper was found in that bounded scan. The corrected sources have no remaining instances of the two reviewed patterns.

Native37 classifications remain separate:71 was rejected; T Actual 和 U Actual were uninvoked for missing accepted suppliers; the other11 changed sources were not selected in Native37. Accepted789 is unchanged. Measured43 PURE54e9e0fed08a6c9daf9c0015b5cc52b01b4d1a3a is unchanged by this sweep.

Compiler calls, numerical queries, accepted-provider replays 和 branch/ref writes:0. This packet makes no native acceptance claim.
