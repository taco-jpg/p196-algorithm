# Proof-only repair of incoming two-column correlations

## Original evidence and exact scope

The retained original `fc62dd9d1193453f4311249b62f03ebe32123223` contains one public theorem and one axiom-print command. Its original stdout `6411f73e7ef5ff4aa401a93ede4359b9c0614016` reports that the final `omega` invocation could not prove the combined goal; the subsequent print contains `sorryAx`. The recovered diagnostic is preserved byte-for-byte. The original final process record is unavailable in that recovered log, so no process exit code, total cost, or original object acceptance is inferred.

The successor changes only that theorem's proof body. Its complete public type, original six nested lets, imports, namespace, options, and print are unchanged. It introduces no new assumption, declaration, case table, import, or query result. The successor remains `NOT_INVOKED` and awaits independent source review and any separately authorized native check.

## Structured proof

The original single tactic was asked to establish all fourteen components at once after expanding every nested quotient. The successor first records the four carry bounds and two output bounds. It then proves the eight remaining correlation groups separately and assembles the unchanged conjunction.

The parity proof explicitly splits the two already bounded ports `ell` and `h` into their zero/one cases. This is a proof decomposition of two bits, not a source-preimage enumeration. The identity follows because subtracting the two multiples of ten preserves parity:

```text
x = (a+ell) % 10 + (a+h) % 10,
(x+ell) % 2 = h,       ell,h in {0,1}.
```

The unequal-quotient condition uses the same source `a` in `(a+ell)/10` and `(a+h)/10`. Their difference can occur only at `a = 9`; then `x = 9`, `u = ell`, and `K = h`.

For a zero second output, both of its residues vanish, which gives `u <= h`. For an output of eighteen, both residues are nine, which gives `h <= u`. These inequalities are proved as explicit local lemmas before the final endpoint implications. If `K = 1` and the second output is zero, `h = 0` would force `u = 0`, contradicting the first source quotient; hence `h = 1`. Conversely, `K = 0` and a second output of eighteen force `h = 0`. The already established parity equation then supplies the final two stated implications.

The proof preserves the same `V,a,d,c` throughout. There is no replacement witness and no cap-extendibility claim. No previous successful finite group, model, source enumeration, or native proof was rerun while preparing this repair.
