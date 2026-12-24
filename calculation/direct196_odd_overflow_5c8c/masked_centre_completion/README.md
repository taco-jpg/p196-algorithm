# Retained ten-layer masks and physical centres

Status: computational evidence only; Lean certificate draft pending.

The calculation propagates all eight possible high-coefficient masks through the saved edges. Bit1 records a coefficient at least10 in K, bit2 in I, and bit4 in G. No new transition or trajectory search was performed. The original first twelve m6 layers and their depth16 extension match exactly.

| Case | Saved boundary depths inspected | Physical closures | Final masks |
|---|---|---:|---|
| m5,b0 | 10–12 | 2, both at depth11 and odd R width23 | 3 |
| m5,b11 | 10–12 | 0 | none |
| m6,b0 | 11–16 | 2 at each depth, all odd R | 2 |

There is no mask7 completion in these finite ranges. Mask3 lacks a high G coefficient; its F row is palindromic. Mask2 lacks high K and G coefficients; both J and F are palindromic. These are applications of the existing no-overflow palindrome criterion, not a new general theorem.

## Centre calculation

At a boundary of depthk, choose an empty R middle for even width2k, or one coefficient2d for odd width2k+1 with a decimal digit d. Normalize the middle using that row's saved low carry, require the resulting carry to equal its saved high carry, and append the saved delayed output digit precisely for an overflowing row. Pair those digits with their reversal to obtain the next row's middle. Repeat through all ten maps, retaining all middle high coefficients in the mask. The final D middle must contain only0 and11.

All fixed prefixes have already been consumed because k is at least m+5. All retained centre/path-mask joins were checked by constructing one ordinary representative, performing its ten exact reverse-and-add steps, checking all eleven complete paired words and widths, and then checking the palindrome after D. There were fourteen successful joins and no fullmask7 join. This is arithmetic validation of retained completions, not an orbit search.

## Preserved evidence

The three result files retain each state-mask set, every propagated saved-edge/mask triple, witness predecessor pointers, all successful centre words, and ordinary representative traces. Every witness can be reconstructed from the pinned original DAG and these pointers. A trace is retained for every distinct depth/parity/final-mask combination. The script authenticates all original input hashes and the m6 extension identity before reading the saved edges.

The calculation does not certify that the saved unmasked DAG lists contain every original Agent107 transition. That broader semantic closure belongs to a subsequent formal certificate. It also does not address widths beyond these retained depths, or membership in the orbit of196.

No Lean process, replay ledger mutation, CI job, branch write, or cap change was performed.
