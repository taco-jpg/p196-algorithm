> **English reading copy.** Original: [original-cofinal-cap-orbit--65d761952c2d.md](original-cofinal-cap-orbit--65d761952c2d.md). Original Git blob: `65d761952c2d973f841b655f3256a5b1cbeb8e13`; SHA-256: `c91bc0ea7432bf5a7b6e2e254b36fd278d5433d5d10e2b9e37ac718908ed4321`. Historical claims, commands and qualifications remain those of the preserved source; no new execution or acceptance is asserted.

# Cofinal returns to a fixed finite-cap family

## Result

`actual_cofinal_cap_orbit_repeats` replaces eventual cap persistence with the explicit weaker return condition

```lean
∀ K : Nat, ∃ j : Nat, K ≤ j ∧
  FiniteRunCap (iterate profileSuccessor j d) k v
```

Original admissibility, the bounded low-switch count, actuality of every profile iterate, stable rank, and maximal actual rank within that same cap family remain premises. The conclusion is a positive full-Candidate period after a finite offset. It is profile periodicity, not equality of original numeric rows.

## Exact positive-time correspondence

The separate public `cofinal_cap_return_orbit` produces a deterministic return map G, an initial original index a, and absolute times satisfying:

- `times 0 = a`;
- every G step is some strictly positive original `profileSuccessor` iterate;
- `r < s → times r < times s`;
- `iterate G s (iterate profileSuccessor a d) = iterate profileSuccessor (times s) d`;
- every selected G iterate lies in the same finite run-slot/value family.

The selector chooses a positive return when one exists. Its off-orbit fallback is an actual one-step successor, never a zero-time identity. Minimality of the chosen return is unnecessary. Cofinal returns on the original orbit guarantee that the fallback is unused on the selected orbit.

The public OrbitCluster alternative applies to G because these identities transfer actual realization and stable rank. The private finite-cap transfer declaration is copied literally from the closed PersistentCapOrbit source, with complete credit. Cap-family maximality excludes strict rank increase. If G repeats at b and b+p with p>0, the original period is `times (b+p) - times b > 0`; the public `iterate_add` identity gives the complete original periodic tail.

## Explicit boundary

The source does not derive cofinal returns from ContactWindow, from two independent cofinal families, or from mask extension. The original finite cap at n+t is still distinct from cap recurrence at a later n+t+j. No infinite actual safe tail, unrestricted renewal, or P196 conclusion follows here.

## Source status

SOURCE `4cb0b4b1d63f14eee3c85871a19c5bd2f5a5f06f`; full DRIVER `cda62eccb6cfdf0afa56ce576a308420f100c7ab`. Two full public types and two audits; 47-module cone =44 qualified original providers + two peer-closed but uncompiled parents + own source. Both OrbitCluster and PersistentCapOrbit final peers are bound additively; their historical pending API fields remain immutable.

Ordinary Lean source, not compiled or elaborated. Independent subject review remains pending. Fixed Guard37 and all original native/endpoint controls are unchanged. Coordination remains in [Issue506 comment8276504903](https://github.com/taco-jpg/p196-algorithm/issues/506#issuecomment-8276504903).
