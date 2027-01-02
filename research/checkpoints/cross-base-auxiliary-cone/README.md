# A scoped cross-base shared-carry cone obstruction

This is a negative result for one proposed encoding, not an impossibility theorem for decimal Lychrel numbers or all cross-base simulations.

The base-6 x/y two-run families of Hughes, *Two Infinite Families of Base-6 Lychrel Numbers: Carry Proofs and Six-Orbit Counts* (https://hexagonmath.org/2612.02859v1), supply exact 12-clock alternate flat/growing laps with six genuine growths. Assume a decimal center shares these local incoming and outgoing carry bits at each of the twelve clocks, and that the corresponding digit positions remain aligned. Let a signed auxiliary digit difference be base-6 digit minus decimal digit; no bound or positivity of the auxiliary itself is imposed.

For a physical column, when carry bits agree, the output difference is the sum of the two input differences plus four times the outgoing carry. In the folded ordinary columns, a flat clock therefore has the linear part twice the current pair difference, and a growing clock adds two neighboring differences. Each of the six flats contributes a factor of 2. The exact backward cone ending 52 columns before the new midpoint has seven arbitrary initial signed folded differences.

The checked carry forcing tables give terminal folded differences
[
64(a+6b+15c+20d+15e+6f+g)+16396
]
in x and the same polynomial with constant 16364 in y. The corresponding base-6 terminal raw is 5. A decimal raw value in 0 through 18 is impossible: it would have residue 57 or 25 modulo 64, respectively. This applies to arbitrary integer auxiliary inputs, not just an initially periodic or stationary offset.

The file includes pure-kernel exact data checks of the local carry cone for the x/y templates with run lengths 12 and 40. The conditional algebraic obstruction is unrestricted over its seven integer inputs. The run-length-independence extension uses the ordinary neutral-run carry conveyor in the base-6 source, but is not a separate all-parameter Lean theorem in this module.

`CrossBaseAuxiliaryCone.lean` exact blob `b75a2fbe9dbd0b9359eecd32cc37ddf7376333a1` passed independent strict Lean 4.19 and official kernel replay: the four exact data endpoints are axiom-free, and the two conditional impossibilities use only propext and Quot.sound. No sorry/admit/native_decide.

Two subsequent **analytic diagnostics, not kernel claims**: permitting a global shared/complemented local carry choice independently at all twelve base-6 phases gives no residue-compatible center; permitting a fixed variable-clock F→FF, G→FG mapping with independent global copied/complemented subclock carries likewise fails at the first nonneutral center boundary. Neither excludes arbitrary local carry choices, variable block lengths, nor other calendar mappings.
