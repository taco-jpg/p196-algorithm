# FourEight arithmetic: isolated proof contexts

Status: complete excluded proof repair; independent review 和 native validation pending.

## Original observation

The original FourEight source at `27f4841e2a4b7aa45379864816b60e7f0daab5b7` was the third target of run51733244140/job159926905153. Its compile ended after70.695295637seconds with `INTERNAL PANIC: out of memory`. No FourEight object existed before or after that stage. The preceding NineNine 和 NineFourSix targets each passed all three native stages; their results are preserved 和 must not be rerun.

The complete original92645-byte UTF-8 log has SHA256 `92d811a912137785979efb5ca6906d4f2654e16ab0e668e89152b843682a1074`. The log gives no Lean source line. Attributing the memory pressure to the broad arithmetic tactic context is an inference. This repair tests that inference by reducing proof context sizes without changing the statement or any resource allowance.

## Exact contract preservation

The module, endpoint, complete1191-byte public type including framing, all56 explicit argument names, 和 complete1848-byte audit are unchanged. The public declaration retains24 Nat parameters 和32 premises. The Foundation import, options, public comment, qualified axiom query 和 namespace ending are identical.

The actual forward 和 inverse replacements are saved in `PROOF_DELTA.json`: one replacement for private helpers, one for the public proof body. Applying the inverse yields every byte of the original source. There is no public binder rename or new assumption.

## Local profiles

A high-cut helper handles `(x+c)/10=1` with `c≤1`. Except for output9, the two residues have sum `2*x+c-20`. This isolates the final fifth-coordinate profile:

- output6 or7 forces `y5=13` 和 `y6=6+c5`;
- output13 forces `y5=16,c5=1`.

A zero-cut helper handles `(x+c)/10=0`. Except for output9, the next pair is `2*x+1+c`. Consequently:

- `y5=13` forces `y4=6,c4=0`;
- `y5=16` forces `y4=7,c4=1`.

The growth helper with literal preceding fourth16 then gives:

- `y4=6` forces `y3=9,c3=0`;
- `y4=7` gives `y3=0` or `y3=9,c3=1`.

Each calculation is a separate Lean theorem with at most three Nat parameters. Quotient windows 和 explicit modulus identities are localized inside those helpers.

## Outputs6/7

The source uses the SAME original `hzc3`, `he3`, `hz4` 和 zero fourth cut. They force `z3=9`, hence `z4=9,e4=0`. The next actual sixth emission gives `z5=18`, so its cut gives `c5=1`. Therefore the alleged output must be7.

The following actual sixth emission gives `z6=17+e5`, so its positive cut with the supplied bit bound gives `c6=1`. Then `y7=17`; the next actual sixth output is at least15, so `c7=1`. This yields `y8=15`, whose terminal pair is at least10 for either allowed `c8`, contradicting `y9≤9`.

## Output13

The growth profile gives `z4≤10`. The SAME positive cuts at rows4 和5, together with their actual incoming bit bounds, leave `z4=9,e4=1,z5=9,e5=1`. The possibility `z4=10` would produce `z5≤1` 和 contradict its positive cut.

The next actual sixth emission gives `z6=0`; its incoming bit bound yields `c6=0`. The following growth emission gives `z7=4`, whose incoming bit bound yields `c7=0`. Consequently `y7=4,y8=8`; its terminal pair is at least16, again contradicting `y9≤9`.

## Remaining validation

The public proof contains zero `omega` calls. The24 private helpers have at most four Nat parameters each. All original public assumptions occur in actual proof applications; no dummy premise, table membership, computational enumeration or new axiom is introduced. The33 author checks verify source, audit, actual failure identities, complete forward/inverse reconstruction, argument binding 和 context sizes. They do not constitute Lean compilation or independent review.
