# AgentY12NeutralNineIrreversibility
- **PAPER PROOF:** for ANY fixed finite cycle length T and arbitrarily long symmetric decimal 9-bands, homogeneous conversion to 0/18 (or any even coefficient) prevents restoration of 9 in that same bounded-displacement symbolic sector.
- Exact carry law: 9 -> 18,9,0 according to the two carry bits; every even coefficient follows a closed even-only map.
- Thus a hybrid p8/m20 + neutral9 growing-band certificate cannot use a temporarily absorbing homogeneous 9-run as a regenerating nine reservoir; it must maintain carry opposition at every phase or use a different nonuniform repair.
- **COMPUTED controls:** 44 local carry cases and 960 independently checked true-bigint vs schoolbook decimal reverse-add steps over 120 p8/m20 hybrid instances.
- Code: `calculation/new_structures/obstructions/band-renewal/neutral-nine-sector/verify.py`; run `python3 calculation/new_structures/obstructions/band-renewal/neutral-nine-sector/verify.py`.
- Proof, tracked-interior hypothesis and precise limits: [neutral nine sector no return](../../../reports/obstructions/band-renewal/neutral-nine-sector-no-return.md).
- Not Lean-verified; no decimal infinite Lychrel certificate, no exclusion of carry-opposed bands, no all-Q/L first-conversion-time claim.
