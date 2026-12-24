# Three native units from actual phase49 low carries

Status: PENDING. Source review passed; canonical compilation, official replay 和 endpoint audit remain pending.

## Mathematical statement

Under the original `capsB 23 rows = true`, the already accepted theorem gives actual lowCarry3=0 at rows49,129,209. The new consumer keeps two semantic agreements explicit: `SavedFiveCarry.LowAssignmentAgrees` binds actual rows to original CSP values, 和 `LowCarryUnits.OriginalBitAssignmentAgrees` binds the three retained one-bit variables to those CSP values.

The retained source maps CSP17739/19659/21579 to positive native variables64595/66155/67713. Consequently the three bits are false 和 the three negative unit clauses are satisfied.

## Source 和 verification

Module: `P196.W20ScalarT240.LowCarryUnits`.

Endpoints: `W20ScalarT240.LowCarryUnits.caps_unit_bits_false` 和 `W20ScalarT240.LowCarryUnits.caps_unit_payloadB`.

Source SHA256:595e14818fa513415a42e84f9a0957572de3358e3715ef1ac322c5bd4bbd4632. Independent source-review blob:e78c7e9bd404f626e6ec36a4f2f3125ac3b83092.

The original cap theorem is accepted source206313a85d4767fc65b4a8ffddc606aaa9f228fc, receipt9d3abb0ab89f5ca88b57d07e4562769aa259aaaf. The exact optional payload, model/mapping/CNF digests, allocator evidence 和 recovery sources are under `research/checkpoints/494839-lowcarry-units`, remotely saved ataa25782745dc8243b3c23b19de1dfa1e7e3c3030.

## Scope

The42-byte payload contains exactly three negative units with original variable bound306606. It is inactive optional input for a later constructor epoch. The current Generation3/Fourth1240 input is unchanged.

The explicit agreement premises are essential. This module does not prove the full serializer, any native solver outcome, cap existence, or P196.
