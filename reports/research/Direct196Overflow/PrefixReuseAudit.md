# Pinned digit-prefix consumer audit: 1111 and 1210

Source readback: `48aaf16d3595e5cc262c6d53e906f4fd78814932`.
The new Boundary and DigitBoundary consumers are accepted in Gate4 source
`de08810b772a64bbcb624002c605e3832b0c9cc4` (run51554952176).
This audit reused existing Lean statements and published entry literals. It ran
no certificate checker, trajectory, census, Lean build, or kernel replay.

## Finding

No applicable older ancestry exclusion for palindromic outputs1111 or1210
was found in the audited LeadOne/PrefixL interfaces or their published target
families. The blocking premises are explicit; the output digits cannot be
silently substituted for the overflowing source's pair sums.

## Applicable existing constraint

`Agent124.LeadOne.overflow_palindrome_digits_le_two` proves that every
digit of an actual overflowing palindromic successor is at most2. It retains
canonical source and target, the exact ordinary step, actual carry1, and the
palindrome premise. For the actual196 event, `canonical_next_overflow`
supplies the exact successor digits and widthL+1, so this result is usable
without an extra realization assumption. Its conclusion is compatible with
both1111 and1210; it gives no ancestry bound for those families.

Source: [Agent124LeadOne.lean](https://github.com/taco-jpg/p196-algorithm/blob/48aaf16d3595e5cc262c6d53e906f4fd78814932/lean/P196/Agent117P2641/Agent124LeadOne.lean),
blob `a4124680dba7cca16a68fee3c91d84381c9a7237`.

## Exact consumer obstruction

The three-digit `canonical_last_step_initialK'`,
`ancestry_bound_of_R'`, and `no_196_of_R'` require
`2≤a ∨ 3≤b ∨ 3≤c`. The heads111 and121 do not supply this premise.

For arbitrary leading lists, `Agent124.PrefixL.noOverflowPre pre` is
`Nat.ble 2 (pre.getD 0 0) || pre.any (fun d => Nat.ble 3 d)`.
The prefixes1111 and1210 begin with1 and contain no digit above2.
Thus neither supplies the `noOverflowPre pre=true` premise retained by
`canonical_last_step_initialL` and `ancestry_bound_of_RL`.
The list-based `entryOK` also includes this same guard.

The lower-level `target_project_mem_initialWordsL` additionally requires
`∀ i, i<L → q i≤9`. The exact overflow-palindrome criterion gives
`q 0=11` at positive source width, so this premise cannot hold in the branch
under investigation. Dropping only the named no-overflow guard would not
repair that interface.

The old bridge identifies target digits with source pair sums only after
proving final carry0. The actual overflowing source alternatives are instead
`[11,0,11,0]` and `[11,11,0,0]`; their normalized low digits are1111 and1210.
The accepted Gate4 DigitBoundary consumer retains this distinction.

Source: [Agent124PrefixL.lean](https://github.com/taco-jpg/p196-algorithm/blob/48aaf16d3595e5cc262c6d53e906f4fd78814932/lean/P196/Agent117P2641/Agent124PrefixL.lean),
blob `17fc2a9f8d1c60db1e86e4edeca3e4ef02470b50`.

## Published families checked by source readback

The33-class `Agent124.PrefixSummary.classes` contains only one leading1
class:119, with ancestry bound8. Its `ancestry_119` and `no_196_119`
proofs use the third target digit9>2 to eliminate a final overflow.
They are not assertions about all targets beginning11.

The published F4 and F5 four-digit entry lists contain1267 and463 literal
entries respectively. Neither lists1111 or1210. Their successful
`entriesXX_ok` checks certify `entryOK`, already containing the
no-overflow guard. These counts are an inventory of existing source literals,
not a new certificate computation.

| Source | Exact Git blob |
|---|---|
| `Agent124PrefixFiveSix/A124K5Final119.lean` | `cc0ce68605cead167ecb9f1da745d3b85db74e15` |
| `Agent124PrefixFiveSix/Agent124PrefixSummary.lean` | `99372aec4ebb0bb3c2ef21bc8c8f191a8fd43f29` |
| `Agent124FourDigit/A124F4Final.lean` | `63a9c8df92e81afb2bab902406883cc0136a9871` |
| `Agent124FourDigit/A124F5Final.lean` | `e2e7fe218470b106f7fde9e8ea0cc80dff3bde33` |
| `Agent124FourDigit/A124F4Entries.lean` | `bd2f5838361a105700f2ab946fcd87db2af0648a` |
| `Agent124FourDigit/A124F5Entries.lean` | `ae77040d4d41526d012ad6c85868de201b7c8d2c` |

Frontier's separate current-main observation audit found no specific1111/1210
consumer in that packet. Its602 paired-column obstruction is a non-overflow
case; the105 and Parikh10 comparisons do not certify these overflow-output
prefixes. That investigation remains frontier's lane.

This audit supplies no new bounded-ancestry theorem for the surviving
overflowing source families, no claim of unbounded actual ancestry, and no
resolution of P196.
