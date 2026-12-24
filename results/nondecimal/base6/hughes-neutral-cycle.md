# Base6HughesNeutralCycle
**LEAN-VERIFIED** (`Base6Hughes.exists_lychrel6`, standard axioms): base 6 has a Lychrel number, via a 12-edge neutral-band cycle
accepted by the repository checker `cycleOK 6` and `lychrel_of_cycle`. The family is T. B. Hughes's (2026,
https://mathdiscoveries.org/results/lychrel-base-6-families, x(m) = 133535 5^m M 0^m 003443, T^12 x(m) = x(m+3)); here it is
re-derived with the repository mirror and checked with the repository's own Lean checker. Base 6 was missing from the list of
certified bases (2, 4, 8, 9, 11, 13, 16, 17, 20, 26, 32, ...).

**Source and generator.** The active formalization is [P196.Base6HughesNeutralCycle.Base6](../../../lean/P196/Nondecimal/Base6/NeutralCycle/Base6.lean), with its six exact endpoints in [the registry](../../../lean/registry.d/nondecimal/base6/neutral-cycle/Base6HughesNeutralCycle.json). [Base6.lean.in](../../../calculation/nondecimal/neutral-band/controls-and-open-bases/Base6.lean.in) is its generation template, not another unfinished proof: its seven named substitution fields contain the coefficient definitions, cycle edges, initial exterior/centre, overflow sum, gain and gap bound. All text outside those fields, including imports, namespace and proofs, matches the active module exactly. [hughes6.py](../../../calculation/nondecimal/neutral-band/controls-and-open-bases/hughes6.py) with `--lean` expands this template and reproduces the committed module byte for byte. The raw `.lean.in` is not independently compilable; the registered `.lean` contains the completed certificate and the theorem `Base6Hughes.exists_lychrel6`. The tool controls below remain separate computational observations.

**Why it matters for base 10 (COMPUTED controls):** exterior period 4 (g = e = 0101), but the centre has width 98 and period 12 =
**6 periods of the stream**; centre searches with 1-3 laps cannot see such a centre (the all-period edge relaxation does cover
it). The decimal tools pass on it:
`bauto` finds the exterior, `cauto_fast` finds the centre (m0 = 98, pattern 000000101010, 18 s), and the base-generic port of the
all-period edge relaxation (`kink6b.cpp`, identical output on the decimal control) never excludes it (31..18829 accepting states,
K = 3..9), whereas every decimal census stream dies at K = 6.
Open bases 3, 5, 7, 14: relaxation survivors and the exact centre runs done so far are in `calculation/nondecimal/neutral-band/controls-and-open-bases/README.md`.
Not claimed: anything about base 10, 196, or other bases. Reproduce: `python3 calculation/nondecimal/neutral-band/controls-and-open-bases/hughes6.py`.
