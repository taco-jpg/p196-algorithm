# Nine ancestors 和 a nine-step terminal window

## Exact claim

The canonical seed is6493499143999954074010003600300, width31, residue0 modulo11, residue4 modulo9. The first palindrome is at step19, with exact value8803990359319998968698999139530993088.

This is another earlier-growth branch. Its last seven incoming clocks match accepted Seven, but its last eight differ from accepted Eight at their first bit. No additional preimage of the old Eight seed, accepted numeric-tail join, minimal-width theorem, or original196 membership is asserted.

## Four public endpoints

The canonical endpoint certifies the numeral, all31 initial folded columns, 和 both residues. The window endpoint certifies admissibility, nine incoming clocks, the entire width34 distinguished row, retained11-column prefix, SAME upper-sixth carry, nine future clocks, seven head pairs, 和 terminal-low time18 width37. The first-palindrome endpoint certifies the exact time19 numeral, palindrome at19, 和 nonpalindrome at every time0..18. The final endpoint refutes the universal claim that these canonical/residue/incoming/forward conditions exclude a terminal-low row.

Incoming clocks are [0,1,0,0,1,0,0,1,0]. The distinguished row at9 is
[7,4,9,9,9,1,9,9,9,17,9,8,1,10,10,12,16,16,12,10,10,1,8,9,17,9,9,9,1,9,9,9,4,7].
Its upper cut is carry(row9,34-6)=1. Future clocks are [0,1,0,1,0,0,1,0,0]. The seven head pairs are (7,4),(14,8),(5,13),(11,7),(2,9),(5,9),(11,9). Every statement uses the SAME iterPairs initialColumns31 history.

## Direct formal construction

Only P196.Foundations.LychrelDigitSums is imported. The asColumns definition 和 three generic helpers next_state_congr, advance, carry_of_state are copied byte-for-byte from accepted Seven57f92. REUSE_RECORD.json preserves their exact bodies.

Private row0..row18 come from root's immutable EXACT_ORBIT.json. Eighteen closed theorems certify both next width 和 all next columns. The accepted-pattern advance helper transports those certificates to the SAME iterPairs history. Carries 和 heads are then derived from those states.

Nineteen separate closed numeric step identities support explicit orbit induction for times0..19. The first-palindrome proof rewrites each time to its closed numeral, then checks the palindrome predicate or its negation. No tail join is assumed.

The public window additionally exposes the full34-column Q. The first-palindrome theorem additionally exposes the exact final numeral. Neither strengthening introduces a hypothesis.

## Full audit 和 provenance

Each public theorem has zero explicit arguments; the universal conditional in the fourth theorem is internal to its proposition. The imported audit repeats all four complete types, including leading colons, 和 applies the exact FQNs. Source 和 audit print those same four FQNs in order.

Resource options remain autoImplicit=false, Elab.async=false, maxRecDepth100000, maxHeartbeats4000000. There are no holes, new axioms, unsafe declarations, native_decide, extra project imports, or disabled linters.

Root347a specification 和 orbit are pinned. The author executed110 direct fixed-data checks covering reversal addition, digits, folded rows, carries, growth, residues, complete Q, cut, heads, terminal low, 和 every palindrome status. No inverse search or central-width census was repeated. Seventy-seven static checks cover actual source/API/audit bindings, literal rows, transitions, exact helper reuse, command order, resources, 和 scope. Generator inputs 和 exact output identities are retained.

This is source-level formalization with author checks. Native elaboration, official replay, imported audit execution, 和 acceptance remain pending. The separate central-state criterion remains preliminary; it is neither imported nor used as an axiom. Root owns native activation.
