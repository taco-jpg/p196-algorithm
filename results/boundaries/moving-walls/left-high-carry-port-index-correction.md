# Moving-wall left high-carry correction

Label: **LEAN-VERIFIED**.
`B(c)=floor((P(c)+B(c+1))/10)` is reset at a non9 coefficient c.
With sg trailing9s before L, source-only certainty covers `c<L-sg`.
The old `mw_sat5` mask included one additional incoming carry.
The correction releases that carry; existing next-row equations remain.
Lean proves the safe range for actual mirrored normalization carries and checks
two ordinary positive numbers with equal source/next prefixes but different ports.
Code: `calculation/boundaries/moving-wall/carry-corridors/mw_sat5.cpp`, `check_left_port.cpp`.
Lean: `P196.MovingWallLeftPort.Reset`, `OrdinaryControl`.
Scope: a verified boundary correction, with no full-encoder equivalence claim.
Non-rooted fixed-left modes are affected; rooted mode uses a separate branch.
No decimal Lychrel witness or unrestricted moving-seam exclusion is claimed.
Details and reproducible control: `reports/boundaries/moving-walls/left-high-carry-port-index-correction.md`.
