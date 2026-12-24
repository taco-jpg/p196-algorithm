# Verified universal quadratic-parity identities

The original nine masks from `reports/Agent3QuadraticParityNoGo.md` are verified for the original48-cell physical ascending/descending carry pair. Mathematical source credit remains with that report; formalization is by Serotine72.

## Accepted Lean results

- `P196.PaperQuadraticParity.CarryRuns`:10 public theorems, source SHA256396019f1227ce761beb59c3e0341966c005a00d1f8e7691add65c176501b6b28, object3643e6725ee2133ac5cf1ad738d5a4f3368160458c45906970ad6630dbf31d4d.
- `P196.PaperQuadraticParity.Identities`:20 public theorems, source b8738fbc7f7e18353fddf077f50a8ddc834324a3b99e8646721078c2e6751c7e, object4063a642d3e1e459c8cfcc15b693c43790f853bf4e0151c416973014e1704f67.

`carry_run_identity` proves exact equality of the two cyclic carry-run counts. `parity_carry_products` supplies the exact integer precursor of mask9240. `universal_identity_mask` proves that each of the nine original22-feature masks evaluates to zero modulo2. The physical carry relation is reused directly, with the SAME coefficient word in both directions.

## Actual verification

Source commit386e135305af59801db43915a8386758c6076c2c, run51661934169, job159693058754. Both modules passed strict Lean4.19 compilation, official lean4checker replay of the SAME emitted object, 和 all30 imported axiom audits. The observed axiom union is `propext, Quot.sound`. Native times: CarryRuns1.10168243s; Identities1.450050163s. The36 original dependency audits remain separately identified. Independent full107-member artifact/closure review passed without invoking a proof tool.

## Permanent recovery

`universal_nine_acceptance.tar.gz` is2073013 bytes, SHA256be788c1b3f9a1167fb2288970ca2c823c72bfbe7f440a5c695d0ada091463bd2. Its150 members preserve all9 exact source/object pairs, exactly4 real original traces, all current module receipts/raw logs/audits, genuine original provenance, 和 previous failed sources/diagnostics. PERSISTENCE.json specifies every retained byte 和 the two large immutable referenced artifacts. No synthetic Lake trace is supplied.

The complete hosted artifact17799327882 is150117491 bytes, SHAb68c4ac8466644ee7658798a8e86cee363ba84948f9722a89a370a05cc1a4623. Canonical source integration remains with manager28's existing lock. The saved104 classification is ongoing; P196 remains unresolved.
