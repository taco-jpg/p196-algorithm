# P196 stored steady-carry checkpoint

Status: complete proposed proof bodies; native compilation, canonical replay, 和 actual axiom evaluation pending the root-owned gate.

Ownership: root68, `p196-k1-steady-carry-complement-glides-formalization/fence1`.

## Frozen files

| File | Bytes | SHA-256 | Endpoints |
| --- | ---: | --- | ---: |
| `work/P196/K1Finite/PeriodicComplementCarries.lean` | 9372 | `1910fe9f1653048846cbbfc962cf3d7b9f0615877fe7edf9cf2ceb2379ade2c3` | 8 |
| `work/P196/K1Finite/StoredComplementCarries.lean` | 7758 | `cb9ce728fe55069d9957cccea04198ffd3965a604619e08abcc6558108d13c30` | 10 |
| `gate/AuditPeriodicComplementCarries.lean` | 2936 | `7493819bed0874633d61270dcc5de24a36493f72829aadf5164e1a52943adf47` | 8 contracts plus abbreviation check |
| `gate/AuditStoredComplementCarries.lean` | 3860 | `5d1cb4c7d322003967a11217f139aa83d462388a90430c70f435aed38b5fef33` | 10 contracts |

## Preserved source specification

Original source: `calculation/decimal_frontier/lattice_kinks/code/agent14_parity_flip.py`, `classify`.

`twoPassCarry w j` composes existing `IncomingCarry.carryIn`: a complete first pass from zero, then a prefix scan from that outgoing carry. The quotient/threshold adapter retains coefficient bound `18` 和 incoming-carry bound `1`. The cycle theorem reuses `carryIn_transfer_trichotomy`, including empty 和 all-9 rows.

`SteadyComplement L t d s` retains the original coefficient sums `18`, incoming-carry sums `1`, 和 overflow-word preservation. Target phase is `t+d`; target index is `(j+s)%L.m`.

Complementarity explicitly requires one non-9 reset per period; other neutral coefficients remain allowed. Four tiny head-non9 checks supply stored reset witnesses. Existing shape, row bounds, row semantics, 和 coefficient classifications are reused.

The final endpoints retain arbitrary natural `n,t,d`, positive advance, displacement `((n+L.G t d+1)/2)-((n+1)/2)`, 和 no odd-overflow input premise. rec0/rec1 yield the accepted `18/62 mod 80` parity classes; rec2/p12m9 exclude the complete conjunction.

## Public endpoints

Generic: `decimal_threshold_eq_quotient`, `shifted_complementary_left_fields`, `twoPassCarry_bit`, `twoPassCarry_threshold_step`, `twoPassCarry_cycle`, `twoPassCarry_eq_left`, `periodic_left_nat_mod`, `twoPassCarry_complement_of_pointwise`.

Stored: `rec0_row_reset`, `rec1_row_reset`, `rec2_row_reset`, `p12m9_row_reset`, `rec0_even_advance_preserves_overflow`, `rec1_even_advance_preserves_overflow`, `rec0_centre_steadyComplement_all_d_iff`, `rec1_centre_steadyComplement_all_d_iff`, `rec2_no_centre_steadyComplement_all_d`, `p12m9_no_centre_steadyComplement_all_d`.

## Dependencies 和 review

Direct existing imports: `P196.PaperCarryCentralizer.Words`, `P196.PaperPeriodicCarry.Formulas`, `P196.PaperBulkExamples.Bridge`, 和 accepted `P196.K1Finite.CentreDisplacement`.

`gate/carry_import_closure.json` records exact source paths, sizes, SHA-256 values, imports, 和 topological order for 51 P196 modules including the two new sources. No source is missing. External imports: `Std`, `Init.Data.List.Nat.TakeDrop`. `gate/carry_import_modules.txt` supplies the ordered module names.

Independent read-only review by `/root/formalization_intake/rows_source_review` passed the 8+10 source contracts 和 both explicit-type audits. Every endpoint has a `#print axioms` command. Unused proof binders are underscore-prefixed; lint remains enabled. No native verification was performed by this subagent.

Accepted 36-endpoint sources remain untouched. No physical-centre witness, physical alignment implication, digit-only classification, pair-sum bridge, or lattice/carry census is asserted.

Transient workspace saturation interrupted the first audit write. Complete audits were staged under `/tmp`, then copied into `gate` after root reclaimed owned redundant products. The interrupted zero-byte audit was replaced. No peer files were deleted.
