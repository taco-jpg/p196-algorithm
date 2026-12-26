# decimal_frontier — base-10 certificate searches (2026-10-27)

This survey links the code and write-ups behind
[reports/overview/decimal-band-frontier-2026-10-27.md](../../reports/overview/decimal-band-frontier-2026-10-27.md). All of it is computation or paper
argument; none of it is a Lean result. It contains no decimal certificate.

| Current subject paths | Contents | Main write-up |
| --- | --- | --- |
| `decimal-exteriors/census/` | `bx` exact exterior engine (`src/bx.cpp`), first-coordinate NFA enumerator (`src/fc_enum.cpp`), census drivers, Studio package | [EXTERIOR.md](decimal-exteriors/census/EXTERIOR.md), [STUDIO_JOBS.md](decimal-exteriors/census/STUDIO_JOBS.md) |
| `../bands/neutral-template-theory/` | density theorem, mod (b−1) charge law, independent checks of PRs #411/#404/#399 | [THEORY.md](../bands/neutral-template-theory/THEORY.md) |
| `lattice-search/` and `lattice-formats/` | generalized (lattice / absorbing band) exterior engines `bauto3`, backward cones, BDD engine, multi-band step `gt.py`; base-9 candidate JSON; decimal p=8 lattice data | [FORMATS.md](lattice-formats/FORMATS.md) |
| `../boundaries/periodic-lattice-centres/` | exact window map and SAT search for centres of the decimal p=8 lattice; fixed-centre and edge-relaxation variants are in adjacent subject packages | [KINK.md](../boundaries/periodic-lattice-centres/KINK.md), [STUDIO_JOBS.md](../boundaries/periodic-lattice-centres/STUDIO_JOBS.md) |
| `../bands/hybrid-centres/` | neutral exterior + absorbing core: exact step, transfer/SAT searches | [HYBRID.md](../bands/hybrid-centres/HYBRID.md) |
| `../dynamics/orbit-regularity/` | orbit regularity census, base-10 statistics vs null models, template lifetimes | [ORBITS.md](../dynamics/orbit-regularity/ORBITS.md) |

Scripts were written on a 2-core research machine, so many contain absolute paths under `/home/claude/research/`
and expect sibling files that are not committed (raw databases, logs). The `STUDIO_JOBS.md` files explain how to
rebuild the inputs. In particular, `decimal-exteriors/census/STUDIO_JOBS.md` expects the per-word database
(`out/db/b10_p*.jsonl`, about 33 MB). It was not committed because it is a computation record; the owner has a
copy.
