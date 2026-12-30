# Exact Boolean arithmetic for decimal cap construction

Label: LEAN-VERIFIED.
The five-bit bound circuit accepts exactly0..18.
The decimal normalization circuit returns exact quotient and remainder for the38 coefficient/carry inputs.
The four-bit adder returns ordinary sums, including its fifth carry bit, for every pair of four-bit inputs.
These certify local arithmetic used by the Boolean cap constructor, without bit-vector wraparound.
No SAT result, cap existence, original First228 witness, decimal Lychrel number, or196 claim is made.
Source: `lean/P196/Certificates/Encoding/BooleanCapCircuit/TruthTable.lean`.
Registry: `lean/registry.d/certificates/encoding/boolean-cap-circuit/BooleanCapCircuit.json`.
