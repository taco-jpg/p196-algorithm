# Anchored FourEdge certificates — source-only author unit

The new module is P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates. It imports the existing source-reviewed FourEdge module. Neither module gains compilation credit from this unit.

## Exact finite interface

A state contains a2, l2, h2, a3, l3, h3next, l4, h4, l5, h5. The coefficients lie in0..18; the remaining coordinates are bits. Encoding uses weights4864,2432,1216,64,32,16,8,4,2,1. The state-code bound is92416; a parity-product key is2*code+parity with bound184832. The decoder is byte-equivalent in its expression to the imported FourEdge decoder.

The seed is(14,1,1,4,0,1,1,0,0,1), code72025, initial product key144050. The RIGHT predicate fixes h3next=l5=h5=0 和 preserves the three exact proposed alternatives from the saved RIGHT note. This predicate is a local specification; its occurrence at an actual full-cap boundary remains an explicit hypothesis.

## Coverage without an all-target enumeration

The successor constructor derives low2, low3 和 low4 from the source state. It enumerates h2, a2, a3, h3next, h4 和 h5 in the saved JavaScript nesting order. Each reverse-carry or output equation is rejected immediately when its inputs become available. The phase5 expression determines low5; the final residue guard selects the requested label.

The symbolic coverage theorem assumes the complete imported FourEdgeStep 和 a bounded target. It rewrites the four derived forward coordinates using their equations, chooses the six remaining target coordinates in the bounded lists, then discharges each guard using the corresponding original equation. The shifted high3 equation is s.h3next=(t.a3+t.h3next)/10. It uses the next coefficient, preserving the original scan-coordinate interpretation.

Coverage is the direction required for an exclusion certificate. No new search, state census, graph exploration or execution of the saved JavaScript occurred during authoring.

## Checked-table proof design

The d4 table contains the exact81 retained keys; the d5 table contains the exact292 retained keys. Both arrays are copied from root result aeaa8d0c1df0d5ed90b6c34c12d44b6c17d751a7.

closedTable checks seed membership, every product-code bound, absence of terminalState, 和 membership of every generated successor. The two concrete certificates use ordinary decide. Their successful elaboration 和 kernel checking remain pending; the source audit does not substitute for those checks.

The generic induction begins at key144050. At index i, coverage maps2*encode(fi)+i%2 to2*encode(f(i+1))+(1-i%2). The parity identity(i+1)%2=1-i%2 preserves the product-state invariant. At the final index, bounded decode/encode identity transports the table's terminal exclusion to the actual supplied state. The argument imposes no finite upper width bound.

A separate arithmetic implication uses a positive path length 和 final alternating residue4. It gives d4 with odd length or d5 with even length. No larger parameter census is repeated.

## Conditional actual-history adapter

The final theorem calls the existing returning_phase_six_four_edge_steps with r=0 和 n=width. Its non-strict margin0+width<=width supplies all actual bounded states 和 local edges from the SAME positive304*k return.

The adapter additionally assumes the actual LEFT seed, the actual RIGHT predicate, alternating residues at EVERY full-cap index, 和 actual phase6 last coefficient4 or13. It does not prove those assumptions. In particular, the reviewed nine-interval theorem requires r+n<width; that strict-margin theorem cannot supply the entire-cap premise used here.

The newer RIGHT source reported by root is not imported or silently composed. The retained LEFT draft 和 RIGHT proposal are provenance references only. No actual closed-walk witness, arbitrary interval occurrence, unanchored acyclicity, global return exclusion, or P196 conclusion follows from this unit alone.

## Dependencies 和 validation boundary

All100 complete original accepted records are preserved exactly, including their full provenance dictionaries. Recursive closure from LocalColumns is exactly that100-record set. FourEdge is one explicit pending source provider; the new target gives a logical closure size102. No new accepted-input map, source freeze, object, result intake or native run is created.

The source retains maxHeartbeats4000000, maxRecDepth1000, autoImplicit false 和 Elab.async false. There is no native_decide, admitted proof, custom axiom, limit increase or private-name bridge in the new module.

Static author checks bind31 complete declaration spans, twelve public theorem types 和 their exact print commands, eight complete provider spans, nine reversible draft corrections, both literal tables, the original100 records 和 the complete candidate overlay. The earlier draft versions remain immutable. The correction from Bool.and_eq_true.mp to Bool.and_eq_true_iff.mp follows the complete official Lean4.19 source; two small proof-hygiene corrections explicitly construct the ten boundedness conjuncts 和 underscore the unused a2 upper-bound name.

No compilation, runtime, original archive/log/object access, ref action, new mathematical acceptance or performance measurement occurred.
