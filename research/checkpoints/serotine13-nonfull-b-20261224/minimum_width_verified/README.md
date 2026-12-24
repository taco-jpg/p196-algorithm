# Verified nonfull B minimum-width exclusion

`P196Research13.BNonfullMinimumWidth` passed strict Lean 4.19 compilation, official replay of that exact compiled object, and independent imported audits of all four public endpoints.

For `t ≥ 105` and `m ≥ 4`, a complete canonical row of the ordinary `orbit 196 t` with B target prefix (`b = 0` or `b = 11`) cannot have width `2*m+8`. If its width is at least `2*m+8`, it is strictly greater. The first-hit coverage corollary retains the original actual predecessor, carry, and A-branch conditions while strengthening the B branch to `2*m+9 ≤ L`.

The proof retains the same physical three-row history, both overflow centres, the nongrowth centre, and the exact suffix emissions. The actual196 wrapper uses accepted predecessor theorems on the original clock.

Source commit: `336567d5bc2b41b1e0b95be20cd4320870e3ec4a`. Run `51649740926`; job `159652463207`; artifact `17793901664`. Original artifact ZIP SHA256: `94a5871679977ad76d6d3822af3e34e6f3e89157ea3776cc26173a97963b4b5d`.

| Stage | Exit | Wall seconds |
|---|---:|---:|
| Strict compile | 0 | 3.548558659 |
| Same-object official replay | 0 | 1.505786556 |
| Four-endpoint imported audit | 0 | 0.858753519 |

The raw receipt records exact commands, actual UTC times, working directories, Lean environment, PIDs, limits, hashes, and sampled memory. Raw logs are unchanged. All 145 imported modules were reused from accepted objects, with no dependency compilation or replay.

Source SHA256: `f25fa407da48103ab1a97f0543082c73f0c626fca0a870f55f9380601f30126f`. Object SHA256 throughout replay/audit: `0cd9c75c149a272aa523cdfcf6d6db61adc6fc1e9636d730573167aa7c140956`.

`three_step_minimum_impossible` uses `[propext, Quot.sound]`. The three actual196 endpoints use `[propext, Classical.choice, Quot.sound]`. No custom or unchecked axiom occurs in those audited dependencies.

The archive contains verified source/object plus genuine receipt, logs, audit source, pins, and intake record. Source remains outside the canonical project catalog. This isolated acceptance does not claim a whole-project gate pass or resolution of P196.
