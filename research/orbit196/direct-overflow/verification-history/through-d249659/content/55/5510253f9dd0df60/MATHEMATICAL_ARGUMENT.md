# SAME u0 four-map physical bridge

Status: SOURCE_ONLY_UNCOMPILED. This packet creates no native acceptance.

## Statement and witness scope

The bridge takes the five already selected column functions w,z,y,d,x with own widths W,W+1,W+1,W+1,W+2. It retains all four full nextColumns maps in the order growing, nongrowing, nongrowing, growing. It assumes W>=8, the fifth columns w4=1 and d4=5, the four actual low fifth carries0,1,0,0, and the original reflected fifth carry of X equal to1. For w5 in{4,13} and w6 in{8,17}, it proves x5=9,x6=14,x7=8.

These are the sixth, seventh, and eighth columns in ordinary one-based language. The theorem does not select a new history, add a clock premise, or infer the X reflected carry from a prefix alone. The intended actual-history consumer must supply that original carry explicitly from the existing selected caller.

## Physical derivation

Every reflected carry bound comes from the admissibility hypothesis of its own row. The accepted folded carry transition is specialized at the sixth and seventh positions, including the new D seventh recurrence and D eighth carry bound. Reverse carries therefore remain related to the same row.

For W→Z, the accepted growing-emission theorem gives the sixth and seventh scalar equations. At the eighth output its second remainder is (w6+farW7)%10. The four legal inputs (8,0),(8,1),(17,0),(17,1) yield8,9,7,8, so the eighth output of Z is at least7. This is a closed four-case residue calculation, not a new inverse search.

Both nongrowing maps give their sixth, seventh, and eighth equations directly from folded_emission_no_overflow. The final growing map gives all three X equations; its low fifth carry is0, and explicit Nat.add_zero normalization is retained. The proof also retains (x5+farX6)/10=1 from the original X reflected fifth carry.

Root's unchanged scalar theorem receives exactly63 arguments. It forces Z6=5,Z7=12; Y6=12; D6=4; X6=9. Its reverse constraints force D7=9,Y7=4,farY7=0,farZ7=0. The eighth lower bound yields Y8=9,D8=18,farD7=farD6=1, and finally X7=14,X8=8. No selected future is used.

## Existing suppliers and attribution

The accepted private growing_emission theorem is referenced through Lean.mkPrivateNameCore for its exact defining module and namespace in BTenEighteenZeroNineReturn. Its proof is not copied. All folded carry and nongrowing emission formulas are existing foundation APIs. Their original qualifications are retained through the literal124-provider table from plan6f672be6df376831c4ee6ae2ecd457e7f2c14d16.

Root authored scalar0c48ca6f and the earlier u1 physical pattern ed4e9b41. issue_frontier authored the new u0 physical bridge and both modules' complete audits. Scalar source bytes remain exact. The u1 pattern is attribution and review context only, not a new import.

The physical minimal source graph has124 inherited providers, one pending scalar provider, and one physical target:126 nodes and194 project import edges. Lean and Std remain allowed standard roots. The scalar's separate minimal graph is its one target plus Lean. Full literal-type audits and separate imported axiom audits are supplied for both modules.

## Remaining work

A distinct whole source/API review and native Lean gates remain outstanding. The sibling future contradiction for X=[4,9,15,5,11,9,14,8] is separate. Once its endpoint is frozen, an actual consumer can retain the entire old case100 history and apply both results to the same W and X witnesses. This packet proves the physical triple, not a complete case100 exclusion.
