# Incoming rows for the paired middle

Use the row R from [the realized family](FAMILY.md), of width 2j+2 with a pair of 16s surrounded by nines. Let V be a hypothetical immediately previous row. Every Lean theorem here uses the namespace prefix `P196.Direct196Nongrowth`.

## Transport on an initial run of nines

`GrowingTenParent.nine_prefix` applies to any admissible V of width M that grows and emits j initial nines. For i<j it gives carry(V,i+1)=carry(V,M−i), and at the cut j it gives

```text
extended(V,M,M−j) + carry(V,j) = carry(V,M−j) + 9·(j mod 2).
```

This is an ordinary equality of natural numbers. It uses the actual two carries and the delayed digit. The proof uses folded_carry_transition, folded_delay_update and folded_emission_overflow from the unchanged LychrelDigitSums provider. The [existing flux_nines](https://github.com/taco-jpg/p196-algorithm/blob/fd858db6bb1e09275652fbd5d8eac1a529422160/research/checkpoints/direct196-global-overflow-carry/P196/Direct196Overflow/NineTransport.lean.txt) takes a Growing parameter with a nongrowing target and an overflow mask via Profile. Our R itself grows. Those hypotheses would be inconsistent with this use.

`GrowingTenParent.even_center_transport` treats M=2j+1. If the next coefficient at j is even, the old central coefficient is identical to it and the exiting central carry equals j mod 2. In particular, `growing_necessary` forces j odd, V[j]=16, both central carries 1 and the actual delayed digit 9 for a growing edge into the paired-middle R. The width 2j+2 is then a multiple of four.

For a nongrowing edge at width 2j+2, `flat_necessary` proves an exact equivalence at the center. The emission at j is 16 if and only if (carry(V,j),V[j]) is (0,8) or (1,17). No outer target is needed for this local equivalence.

## Verification

Use the isolated Lean 4.19.0 and official checker setup in [README](README.md), with GrowingTenFamily available. Exact argv, inputs, output and resource measurements are in logs/GrowingTenParent.*.02.json.

```sh
python3 run.py GrowingTenParent compile 02
python3 run.py GrowingTenParent replay 02
python3 run.py GrowingTenParent audit 02
```

The three checks passed in 5.997, 3.195 and 0.521 seconds. The imported checks apply all 7, 6, 5 and 4 inputs. The first two theorems and flat_necessary use propext and Quot.sound. Growing_necessary also uses Classical.choice. The first rejected source omitted input bounds from a private arithmetic helper and left a nested quotient unresolved. Both the rejected source and the original log are retained.

## Additional candidates under review

GrowingTenPreimages has passed compilation and same-object replay. The imported audit was outstanding at this checkpoint. The proposed parent_flags statement would give both directions, using a growing parent at odd j and a nongrowing parent for every j≥3. GrowingTenParentOrbit is a draft to transport this result to actual positive numerals and a conditional supplied 196 parent. Do not count these two modules as fully verified yet. The status of the decimal 196 conjecture is unchanged.
