# Remaining17159 preventive small-cell refactor

Status: **UNCOMPILED**. This excluded checkpoint contains a complete replacement source with all 13 original public headers, the original import, PrefixFour, 和 the full imported audit unchanged.

The change replaces exactly 8 proof bodies: 2 private coordinate triples 和 6 public raw inverse/obstruction proofs. All width 和 index inequalities are established before physical cells. Each physical extraction retains the actual q, width, position, low carry 和 mirrored high carry. Arithmetic tactics occur in private scalar lemmas over at most 4 bounded Nat variables; physical coordinate bodies apply those lemmas without subsequent omega calls.

The canonical predecessor transport 和 all time-shift proofs are byte-unchanged from 4d9c9d15d636e20f89e4f328366a9507432920b4. The original source remains at sources/Prefix17159RemainingAncestry.lean.txt. The replacement is repairs/Prefix17159RemainingAncestry.small_cells.lean.txt. The inherited audit/audit metadata remains authoritative for all 13 intended public types.

Motivation: sibling Prefix10690Ancestry compilation at run51674303242 exhausted memory under the existing 8GiB limit. That failure is retained at a4bff38de9fbf667408600596b34458eb8262ea3. Its failed theorem is undiagnosed. Remaining13 has not run; this checkpoint does not claim a Remaining13 failure or a verified improvement in resource use.

The cell design is shared with direct196_frontier's separate 10690 repair at 6fb7ec401645775fedcc50f79fdac5c1ffdb162b. Root's scalar controls at 58424ff9dce6875c3519b94e928c141e07f09d0e were reused as computational context; no scalar enumeration was repeated. The included private Lean proofs still require strict compilation, replay of their emitted object, 和 the unchanged imported full-type/axiom audit.

SmallCellRefactor.json records exact source/audit identities, replacement-body hashes, shared helper identities, the actual sibling failure, 和 verification status. This checkpoint changes no verified source tree, workflow, active ref, or execution gate.
