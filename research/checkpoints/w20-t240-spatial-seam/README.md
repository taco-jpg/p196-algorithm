# A synchronized spatial path for the W20/scalar 240-step cap

**Checked conditional correspondence.** This research checkpoint is outside the active Lake library. The reference is main `24312e308a8bac32b6d3105f1531c98e688690c3`. No witness, exclusion, 196 entry or P196 verdict is claimed.

A column is a function of all 240 times. At time i its source is x(i) and its target is x((i+1) mod 240) in that very same column. A cut carries one port per time. Each port holds both directional carry bits and one digit. On an odd edge the digit is zero. At stationary overflow it is the preceding reflected high digit. On a moving edge the previous target coefficient d and high digit h must satisfy h+b=d, where b is the next normalized low digit, including the terminal scalar. This equation rejects an impossible negative difference. It also avoids guessing separate output words for successive times.

## Exact statements

- `W20Spatial/Port.lean.in` proves `bind_iff` and `aligned_cons`. These justify the compressed delay for arbitrary bounded low digits.
- `W20Spatial/Edge.lean.in` proves `word_cons`, `word_nil` and `edge_iff`. One link consumes exactly one source and successor coefficient. The original edge is equivalent to its width checks and the residual word relation at a physically anchored left port. Termination checks both right carries and the remaining scalar or cropped digit.
- `W20Spatial/Trace.lean.in` proves `trace_iff`, `caps_table_iff`, `table_columns`, `caps_iff` and `construction_iff`. This is an exact correspondence with the original `W20ScalarT240.capsB`, including the 239 to 0 link and all 240 independent rows. The original `Construction` keeps width at least 23. The ordinary decimal consequence can be consumed via the existing `W20ScalarT240` assembly at its original hypotheses. No ordinary starting value is supplied here.

## Reproduction and custody

Use Lean 4.19.0 and the official lean4checker v4.19.0 at e11f65c651edd58d68ba260015d2bfde5102cd7f. From this directory set ROOT to the repository root and LEAN4CHECKER to that executable. The restoration script checks the source and object bytes against the main archive. Its seven inputs were imported unchanged, without compiling or replaying them. Build and replay only the new modules in order, then run their complete imported type and axiom audits.

```sh
work=$(mktemp -d)
export LEAN_PATH="$work/build:$work/provider"
mkdir -p "$work/build/W20Spatial"
python3 restore.py "$ROOT" "$work/provider"
mkdir -p "$work/src/W20Spatial"
for src in W20Spatial/*.lean.in Audit*.lean.in; do
  cp "$src" "$work/src/${src%.in}"
done
cd "$work/src"
for name in Port Edge Trace Code Shorten Width Inverse Graph; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The provider hashes are in `evidence/provider.log`. The exact invocations, elapsed times, source, log and object hashes are in `evidence/attempts/*/receipt.json`. Compiler, checker and imported audits succeeded for p02/p03/p04, e02/e03/e04, t04/t05/t06. The audit logs give the individual axiom lists. Their union is propext, Classical.choice and Quot.sound. Earlier elaboration failures p01, e01, t01 and t02 retain their exact source and output. No failed source is imported.

## Checked width reduction

For every actual accepted cap of width w, choose nonnegative margins m and n with 0 < m+n ≤ w. `W20Spatial.compress_caps` in `W20Spatial/Width.lean.in` produces another original accepted cap of width v with m+n ≤ v ≤ w and v < m+n+160^120. Both margins of every row are literally unchanged. The new table is built by deleting the same columns from all 240 rows. Taking m=23 and n=0 gives `bounded_construction_iff`, a finite upper bound for the original existence problem. This bound is far beyond direct enumeration.

At a legal cut an even row has four carry pairs and ten possible delays. The following odd row has four pairs and zero delay. `W20Spatial/Code.lean.in` proves that the 120 consecutive even/odd pairs have an injective encoding below 160^120. `W20Spatial/Shorten.lean.in` chooses a shortest accepted sublist of an interior interval before a fixed suffix. Each step of this minimal interval consumes a fresh code, including a distinct final cut. The smaller `shorten_with_cover` theorem can use a supplied list covering just the profiles of sublists feeding that suffix.

Successful compile, checker and imported audits are c04/c05/c06, s02/s03/s04 and w07/w08/w09. The nine additional audited endpoints use only propext, Classical.choice and Quot.sound. Original elaboration failures c01, s01, w01 and w04 are preserved with their source bytes. The physical result is existential. It makes no assertion that a particular local edge or path occurs in an actual orbit starting at 196.

## Unique reconstruction and executable graph checker

Two adjacent physical profiles determine at most one entire column. At each moving time t the low digit equals the delay in the left profile. With the left low input and right low output, this fixes the source coefficient directly. Between moving times invert the stationary or aligned equation from its known successor. At most three inverse steps are needed, even across 239 to 0. `W20Spatial/Inverse.lean.in` proves `rebuild_eq`, `link_unique` and `labelled_iff`. The algorithm rechecks every local equation after reconstruction. Invalid candidate profiles cannot force acceptance by truncated subtraction or division.

`W20Spatial/Graph.lean.in` supplies `checkB`, a Boolean checker taking only the further port profiles after a fixed left boundary. `original_iff` recovers exactly the submitted row table via `rowsOf` and `check_sound` supplies the original `capsB` implication. `bounded_profiles_iff` keeps both the original lower bound and the finite upper bound above. The endpoints do not assert feasibility.

The successful compile, checker and imported audits are i04/i05/i06 and g01/g02/g03. These 13 additional endpoints use only the three standard axioms. The original i01 elaboration failure is preserved. All 34 public theorems through this checkpoint have complete imported type and axiom audits.
