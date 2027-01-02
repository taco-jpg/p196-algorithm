# Original scalar growth debt — Native29 measured repair

Status: SOURCE_ONLY_UNCOMPILED. No source or imported-type invocation occurred in this repair lane.

The original Native29 source 80b31d6872bf63886e3de39403cc718832f55894 was consumed and rejected. Its exact immutable diagnostic is 0036731f105fac71eb2b4f37ff02fb3e838e0225 and receipt is 1c379f8001859b1368beabd5391f38415e2b89a2. The imported-type driver did not enter. No error-generated proof is qualified.

Fresh source dad09b674cc4c9ebd9b60251b871879f899015b6 changes only the two reported branches inside growth_charge_input. The original coefficient bound r <= 18 and both carry-bit bounds establish all needed quotients explicitly: 0 when r < 9, and 1 in the remaining 10 <= r <= 17 branch. The existing r = 9 and r = 18 proofs are literal. Nat.mod_def then rewrites both remainders before linear arithmetic.

All 22 declaration headers, 21 other declaration bodies, both complete public theorem types, both ordered audits, imports and the complete driver remain literal. No hypothesis or conclusion is weakened. The two extra SDK contracts are exact official Lean4.19 Nat.div_eq_of_lt_le and Nat.mod_def in the already retained whole Init.Data.Nat.Div.Basic source.

The full API contains 12 exact project contracts / five whole suppliers, 29 SDK contracts / eight whole SDK sources, and a complete 17-module import graph. Its 16 imported identities are qualified in actual173/current1099. Later Native29 passes await Root adoption; none is promoted by this packet.

Pure static verification: 744 comparisons plus 19 final API joins, zero findings. The saved checker and inputs reproduce those finite byte/type/source/API checks without Lean execution. Ten whole metadata before/after inverses preserve every prior document. The complete source inverse preserves both full sources, unchanged driver and the exact two replacement regions.

This repair retains the exact original growth debt and returned-path endpoint. It does not prove a scalar full-return exclusion, bound alias charges, or establish an actual196 witness.
