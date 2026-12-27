# Prefix one, three, eight excludes a fourth label of six

Status: SOURCE_ONLY_NOT_RUN. This is a new isolated product-path donor, outside the frozen next18 cohort. It has one public endpoint and seven explicit caller arguments. No original proof, compiler, official checker, or axiom-audit process was run for this source.

## Exact statement

`product_one_three_eight_fourth_not_six` takes the same coefficient function `e`, its width `L`, `4 <= L`, the original `TerminalProductPath e L`, and the equalities `e 0 = 1`, `e 1 = 3`, `e 2 = 8`. It concludes only `e 3 != 6`.

The full path predicate retains its original start and terminal states, every label, and every shared adjacent product state. The proof needs only its first four edges. It does not require symmetry or an actual orbit, and it does not construct such a realization.

## Original product equations

For a single edge from product state p to q and label x, let A, B, C be the high bits of the three target component states. Every high bit is zero or one. Each track uses the exact original output
`(input + low(source)) % 10 + (input + high(target)) % 10`.
The corresponding forward quotient is
`(input + low(source)) / 10 = low(target)`.
All three tracks use the same intermediate outputs. The final third output must be at most nine.

The accepted public theorem `TripleProduct.one_target` gives state one equal to zero or sixteen after the initial label one. Both states have forward low bits (0,0,0). The unchanged small prefix helper then gives (0,0,1) after label three.

## Label eight fixes the next forward bits

Start the eight edge with forward lows (0,0,1). Its first two outputs are exactly:

| Track | Output |
| --- | --- |
| First | 16 + A |
| Second | 12 + 2*A + B |

The forward quotient guards give, in order:

- floor(8/10) = 0;
- floor((16+A)/10) = 1;
- floor((13+2*A+B)/10) = 1.

The last numerator is between 13 and 16. Thus the SAME state at index three has forward lows (0,1,1). No classification of its high bits or of its encoded state number is needed.

## A following six is impossible

Assume the fourth label is six. Write D, E, F for the high bits of the target of this fourth edge. Its source is the exact state just obtained, with lows (0,1,1). The three outputs are:

| Track | Exact output | Bound needed to remove remainders |
| --- | --- | --- |
| First | 12 + D | 6+D is at most 7 |
| Second | 5 + 2*D + E | 13+D and 12+D+E are below 20 |
| Third | 11 + 4*D + 2*E + F | 6+2*D+E and 5+2*D+E+F are at most 9 |

The third output is at least eleven. This contradicts the unchanged product-edge bound of nine. The contradiction proves that the caller's fourth coefficient cannot be six.

All carry variables in these equations are projections of the actual shared states from the one path witness. No independently selected state or replaced path is used.

## Source and supplier fidelity

The source imports only the accepted `FiveGrowingTerminalProduct` module, which supplies the original `TerminalProductPath` predicate and the transitive public product APIs. The contract embeds the complete original path-owner, TripleProduct, two-track Basic, and InverseFibers texts with their exact hashes.

Three small private helper declarations are copied byte-for-byte from the earlier source-reviewed `OneThreeElevenProductFourth`: `high_le_one`, `edge_data`, and `three_forward_lows`. That earlier module is not imported. Its source review is reused as provenance; it is not recounted as independent review of this new donor. The new work consists of the eight-edge low-bit lemma, the six-edge contradiction, and their same-path assembly.

Six ordered unique construction spans transform the earlier source into this distinct module and invert exactly. The two files remain separate. Deleting those complete spans gives the same 1,709 outside bytes with SHA256 35f0be64c430c86bca3c014fd894c1174c396cd5b82403dcf2b30535bf44621d.

The new proof uses natural-number remainder arithmetic and small local `omega` goals. The only closed `decide` calls are the reused positivity and root-state facts. It introduces no finite census, large aggregate decision, private-name lookup, environment mutation, resource option, new axiom, placeholder, or native tactic.

## Limits and integration

This donor is conditional on the whole original terminal-product path. It is not an actual-history or first-hit statement. It makes no fourth-label bound by nine, no claim about prefix (1,3,10), and no claim about the symmetric (1,3,7,14) counterexample. BP's separate consumer owns the fitted physical maps and the original clock hypotheses.

The exact full7 audit retains all seven inputs and the fully qualified application in order. Independent review and original compilation remain pending. Current18 controls, targets, resources, accepted rows, and original contexts are unchanged.

Source Git blob: 4a82da6ff45f8b489f20e06cc4ec5fef96da06b3; 5818 bytes; SHA256 1c3819a052a5a413e6237fcd5210e1e89f9c35bb0ba46e33c2e1b5174935362c.
Audit Git blob: b1a1e768c27f31d6368b14a1b3ffbc97823d0d05; 540 bytes; SHA256 e96931e8e96338a9776ec5f8602d2a669a5efc1be504f6b1c7cdf905aebb4437.
