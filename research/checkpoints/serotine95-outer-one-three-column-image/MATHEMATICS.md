# Outer-one three-column image

Status: SOURCE_ONLY_NATIVE_PENDING. Original decimal196 remains unresolved.

For an emitted folded prefix `[1,j,k]` from an admissible predecessor of width≥3, the proposed exact tail language is
`j≤10 ∧ k≤18 ∧ (j=0 → 9≤k) ∧ (0<j → j≤k+2 ∧ k≤j+9)`.

Nongrowth cannot emit outer1 because the positive symmetric outer source coefficient contributes at least2. Growth forces source outer10 和 first low carry1. Writing the next source coefficients as x,y 和 successive reflected carries as b,c,d gives
`b=floor((x+c)/10)`, `c=floor((y+d)/10)`,
`j=(x+1)%10+b`, 和
`k=(y+floor((x+1)/10))%10+(x+c)%10`.
The bounded scalar equations yield the inequalities. The symbolic Lean proof is presently uncompiled.

The converse constructs `[10,x,y,z,z,y,x,10]`, z∈{0,18}, using the piecewise witnessParameters in the Lean source. A finite certificate over Fin19×Fin19 checks bounds, symmetry, successor width9 和 all three output columns. Accepted Foundation valid_word_realizable 和 representation_next supply a positive canonical numeric predecessor 和 successor. No actual196 occurrence is inferred.

All722 displayed predecessor assignments produce exactly128 pairs, matching the formula with zero discrepancies. All722 consistent scalar assignments satisfy the inequalities, 和 every128 piecewise construction passes. REPRODUCE.js is assembled from the executed loops/functions; it was not separately rerun as a standalone script. Computation does not replace native verification.

The actual196 wrapper retains the supplied canonical representation of SAME orbit196 time t 和 width≥4. The t=0 case uses the accepted width bound; the successor case uses representation_next 和 canonical uniqueness. Its [1,10] corollary forces the third coefficient≥8, excluding all0..7.

Full4 endpoints are outer_one_tail_constraints, allowed_tail_numeric_realization, actual196_outer_one_tail_constraints, 和 actual196_one_ten_third_at_least_eight. Imported audit expands every AllowedTail conclusion/premise 和 retains every canonicality/width/column conjunct.

Duplicate review: default-branch searches outer_one/one_ten 和 current505 assignments found no matching language claim. R11 OverflowEntryPrefix.overflow_one_zero_gap_source at9efee64bcc5b7ff22183df860cf2d1847d2c70f4 assumes a fourth-column zero 和 forces third10, a distinct stronger-premise result. The stable Short/Nine/Ten cohort remains3new/10full/9stages.

Proof provenance: short nongrowth scalar, growth outer scalar, nongrowth contradiction 和 canonical-column helpers are reused exactly from source2e464caa2d0debe24d3801b88db904936a84ba54. Their native acceptance is not presumed. This module imports only accepted Foundation, whose actual source218799B/Git8a865176625283648a8a20dd2411ed77670eb0a2/SHAca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57 was read in full. No accepted proof is rerun. No proof hole, custom axiom, native_decide or additional dependency is introduced.
