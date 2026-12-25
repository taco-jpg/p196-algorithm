# Strict-compile repair

The isolated exact center core failed strict compilation with two
`unnecessarySimpa` warnings promoted to errors, at diagnostic lines118 and128.
Its original source, log and receipt are preserved under
research_cache/local_native_recovery/original-center-failure/.

Only the two closed numeric quotient proof lines changed from
`simpa only [hTC,hTL] using (by decide : ...)` to `simp only [hTC,hTL]`.
No linter is disabled. Every theorem statement, public proof and complete
imported audit remains unchanged. The original full source packet is58e527c9.
This repair does not itself confer full-module native acceptance.
