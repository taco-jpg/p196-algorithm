# Four-column overflow branch [11,11,0,11]

## Status and source identity

This is a new sixteen-row finite inverse certificate, submitted as a Lean draft.
It is not an accepted theorem until the parent-owned canonical compile and axiom audit pass.

- Repository source pin: `a71788e79d6aa706fc2efcad792f0a039883b454`.
- Lean destination: `lean/P196/Direct196Overflow/Prefix11011.lean`.
- Lean blob: `085a86eff75bbd18807770be658814d3b741b576`.
- Sole direct import: `P196.Agent117P2641.Agent124PrefixR`.
- Namespace: `Direct196Overflow.Prefix11011`.
- Endpoints: `certificate_checked`, `iterated_prefix_ancestry`,
  `ordinary_prefix_ancestry`, `no_196_palindrome_after_prefix`.

## Exact mathematical statement

For any positive ordinary seed n and any actual canonical representation of
`Lychrel196.orbit n t`, if its projected four-column word is
`[11,11,0,11]`, then t <= 7. Projection is the existing
`Agent124.PrefixK.projectK 4`; it retains the source width, including widths
below four. There is no assertion about arbitrary out-of-range values of a
canonical digit function.

Consequently, a hypothetical palindrome at `Lychrel196.orbit 196 (t+1)`
cannot have that projected column word at time t: the ancestry certificate gives
t <= 7 and the already accepted no-palindrome-through-100 theorem excludes the
next state. The result does not resolve the 196 conjecture.

For the overflowing-palindrome branch, the existing criterion restricts every
current column sum to 0 or 11. Thus this eliminates the fourth-cell-11
refinement of the surviving three-column prefix [11,11,0]. It does not eliminate
[11,11,0,0] or the separately assigned [11,0,11,x] branches.

## Complete inverse rows

| Current projected word | Complete predecessors | Rank |
|---|---|---:|
| `[1,5,17,3]` | none | 0 |
| `[1,5,18,8]` | none | 0 |
| `[1,8,17,3]` | `[10,7,9,13]` | 4 |
| `[2,11,14,7]` | `[1,5,17,3]`, `[11,18,5,2]`, `[11,18,5,11]`, `[11,18,14,2]`, `[11,18,14,11]` | 1 |
| `[2,11,16,17]` | `[1,5,18,8]`, `[11,18,7,9]` | 1 |
| `[2,17,14,7]` | `[1,8,17,3]` | 5 |
| `[5,3,9,16]` | `[2,11,14,7]` | 2 |
| `[5,3,14,16]` | `[2,11,16,17]` | 2 |
| `[5,15,9,15]` | `[2,17,14,7]` | 6 |
| `[10,7,9,13]` | `[5,3,9,16]`, `[5,3,14,16]` | 3 |
| `[11,11,0,11]` | `[5,15,9,15]` | 7 |
| `[11,18,5,2]` | none | 0 |
| `[11,18,5,11]` | none | 0 |
| `[11,18,7,9]` | none | 0 |
| `[11,18,14,2]` | none | 0 |
| `[11,18,14,11]` | none | 0 |

The complete repository inverse is evaluated inside `certificate_checked`.
The certificate does not trust this saved edge list. The same theorem checks
every `shortWordsK 4` source and establishes that its exact `nextWord` is
absent from the ranked tree. This supplies every short-to-prefix boundary case
required by the accepted `actual_iterPairs_rank_R` theorem.

## A corrected failed argument

The first informal chain omitted the wrap predecessor [5,3,9,16] of
[10,7,9,13]. The source coefficient 9 can normalize through the 9-to-0 carry
wrap, so keeping only [5,3,14,16] was incomplete. The complete fixed-row inverse
readback found the omission. The added branch passes through [2,11,14,7] and
its five predecessor leaves, all of which have no predecessor. The repaired
sixteen-row tree retains target rank 7. The omitted-branch argument is not used
by the Lean draft.

## Ordinary-time and source bridge

The numeric endpoint obtains canonical digits of the actual initial positive
integer, invokes the accepted `iterPairs_representation`, and uses canonical
digit uniqueness at the actual time t. It then applies `projectK_congr` to
transfer the target statement to the exact iterated folded columns. No saved
state, synthetic carry sequence, numerical pair-word injectivity shortcut, or
fixed-width assumption is introduced.

## Reproduction and remaining obligations

From the repository root, after placing these checkpoint files together:

```sh
python research/checkpoints/direct196-overflow-e764/verify_prefix11011.py
```

The script reads `prefix11011_certificate.json` beside itself by default.
Alternatively supply `--data PATH`. It re-evaluates only these sixteen recorded
rows and their rank edges; it does not run a new prefix census. Its successful
run is computational evidence only. The Lean source independently evaluates
the complete accepted inverse and all short inputs.

The pending obligation is compilation and the canonical endpoint/axiom audit.
The other remaining binary-eleven branches are outside this file.
