# Full-row alternating charge for the original W20 T240 cap

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source 7672a15e0cf938f42ab035e22fa623b770ed004a. P196 remains unresolved.

## Original physical edge

Write A=alternatingSum(src), sigma=paritySign(width), L=leftLow(t,cut(t)), H=leftHigh(t,cut(t)), c=scalarCarry(t), d=scalarDigit(t), and p=leftHighDigit(t,cut(t)+19). All arithmetic below is in Int modulo11. The accepted original edge supplies both normalization exits.

The established Agent2Exterior.normalize_alternating_mod11 and append/reverse/zip algebra give:
- Clock0: A_next=2A+L+H-2*sigma*c.
- Clock1: R=L-H+p+sigma*d.
- Clock1 moving crop: A_next=b-R, where b is the next exterior row at the OLD cut index, exactly as edgeB specifies.
- Clock1 fixed crop: A_next=R-sigma*scalar((t+1)%240).

Charge.lean only binds those existing laws to the exact W20 normalizer and complete rawWindow. Its moving branch reconstructs raw=b::dst; its fixed branch reconstructs raw=dst++[scalar_next]. The width+1 zip identity retains both terminal cells. Width1 is included; no inward carry is guessed or replaced.

## All240 actual rows

caps_phase_charge now supplies the exact physical affine recurrence to13b's established EvenPeriodAffineReset.scalar_reset. The same concrete formula uses the actual preceding even edge when the target time is odd, and the preceding two physical edges when it is even. At0 this is238-to239-to0. Its complete240-row recurrence is checked for both width parities, with no new temporal-reset proof. Both edges use the common original cap width. No cap row, carry or charge is identified across80-step laps.

phase_charge_table_verified checks all480 literal table entries against the physical phase formula. caps_phase_charge_table binds those tables to any accepted original capsB width rows. The complete row residues are therefore usable as necessary full-row cuts; the checker still requires every original equation.

The exact closing ports give A239=1-2*sigma and A0=2-4*sigma modulo11. Thus caps_root_charge_even gives9 and caps_root_charge_odd gives6. At times0,80,160, the even-width table gives9,6,1; the odd-width table gives6,9,3. The scalar phase has not been collapsed.

These residues are compatible. They do not prove that a cap exists or that a return is impossible. In particular they must not be promoted to a P196 conclusion or used to replace the complete actual cap predicate.

## Reuse, verification and recovery

Canonical sources:
- lean/P196/W20ScalarT240/Charge.lean
- lean/P196/W20ScalarT240/PhaseCharge.lean

Existing normalization charge and word algebra are imported unchanged. The original computational moving_scalar_seam.py already contains the mod9 moving-window law and its full-period compatibility gate; those are credited and not reproved. The generic arbitrary-even-period scalar reset is imported byte-for-byte from13b's checked publication481/8023934659;4363 retains inner-column and scalar-gauge transport work.

Independent source review checked both physical exits, crops, zip lengths, actual old-cut coefficient and wraparound. All480 phase values were recomputed from the original ports and agreed. A deterministic control checks99159 synthetic accepted individual edges of widths1..6; it is not a closed-cap search or a Lean theorem of implementation correspondence.

Actual intermediate drafts and controls are remotely preserved at056341ea0202a9c9dc7b0d6bc47ccbf7c1d9baa0, with later source corrections in branch history. Current archived source copies use .lean.txt so they are not duplicate active modules. The corresponding canonical modules above receive the actual compiler/replay gate. No sorry, admit, custom axiom or native_decide is used.

Coordination: issue481/8023528585. The complete constructor remains4363-owned; no second search was started.

## Literal table export

The unchanged literal tables are checked by phase_charge_table_verified and bound by caps_phase_charge_table. The canonical gate runs the exact preserved ExportPhaseCharges.lean.txt in a temporary Lean source and saves reports/boundaries/scalar-240/full-row-alternating-charge/evidence/phase_charges.json. That export is generated only after the source compiler/replay gate passes.
