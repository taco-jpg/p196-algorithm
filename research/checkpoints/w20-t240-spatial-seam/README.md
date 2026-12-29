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
for name in Port Edge Trace; do
  lean -j1 -DwarningAsError=true -o "$work/build/W20Spatial/$name.olean" "W20Spatial/$name.lean" &&
  "$LEAN4CHECKER" "W20Spatial.$name" &&
  lean -j1 -DwarningAsError=true "Audit$name.lean" || exit 1
done
```

The provider hashes are in `evidence/provider.log`. The exact invocations, elapsed times, source, log and object hashes are in `evidence/attempts/*/receipt.json`. Compiler, checker and imported audits succeeded for p02/p03/p04, e02/e03/e04, t04/t05/t06. The audit logs give the individual axiom lists. Their union is propext, Classical.choice and Quot.sound. Earlier elaboration failures p01, e01, t01 and t02 retain their exact source and output. No failed source is imported.
