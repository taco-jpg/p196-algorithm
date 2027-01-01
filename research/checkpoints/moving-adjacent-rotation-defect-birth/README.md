# Moving adjacent-rotation defect birth

**Lean 4.19.0 verified finite physical relay; no Lychrel existence claim.**

For arbitrary `n : Nat`, original raw folded rows and true centers are:
- `[14,15] ++ [11,9,14,15]^n, some 10`
- `[5,11] ++ [8,2,5,11]^n ++ [7], none` after genuine G
- `[11,2] ++ [17,4,11,2]^n ++ [15], none` after genuine F
- `[2,4] ++ [10,12,6,4]^n ++ [8], some 12` after genuine G.

The first G starts with matched-high ordinary cuts after its head mismatch. At the second G, the entire repeated stock has alternating opposite cuts: normalized digit payload `[7,5,1,3]` and nonconstant actual high-producing next row. The physical `Trace` endpoints distinguish both normalized digit lanes before the original G delay. The explicit ordinary-lane right-rotation mismatch moves from high position 1 to wrap position 0. Both defect identities are proved as list equations; actual boundary digits follow the displayed real terminal and G delay.

Native and independent root strict Lean 4.19 warnings-as-error PASS11; independent official lean4checker exit 0. All eleven audited endpoints depend only on `propext`. Exact source blob `8a8790ee64139d233a4163759ae0fbf6baa0726a`. Dependencies: [SingletonRelay](../centered-stock-relay/SingletonRelay.lean) and [ControlledCapRadix](../renewal-closure-and-scalar-wall/ControlledCapRadix.lean), unchanged original physical semantics. [Physical/numeric receipt](birth-packet.json) includes actual finite checks and scoped negative reciprocal fixed/±1 spatial-body recurrence for the tested short calendars.

The selected family does **not** maintain the rotation-defect restriction at its following growth checkpoint; no indefinite regeneration or actual Lychrel seed is established. The finite relay is useful because a single defect can move across arbitrarily many real columns without becoming a one-cell local marker. Earlier scalar-collapse example included in the packet, not claimed as a safe infinite family.
