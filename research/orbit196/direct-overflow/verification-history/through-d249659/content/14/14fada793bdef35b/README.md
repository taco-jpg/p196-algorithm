# Independent local growing666 classification

All seven proposed necessary claims hold. The complete new local search retains96 full carry profiles,48 distinct source prefixes and24 profiles for each(q3,u) in{9,14}x{0,1}. A separately ordered far-bits-first search returns exactly the same tuples. Seven primary assertions and14 additional completeness/equation/parameterization assertions passed.

## Exact computational parameterization

Let k,u,a,b,c,d,e be bits with a<=b. Then the entire local solution set is:

- q3 = 9+5*k.
- source = [15,9*a,6+9*b,3+5*k+9*c,7-5*k+u+9*d].
- far[f1..f5] = [a,b,c,d,e].
- forward[c1..c5] = [1,a,b,c,d].

Both values of e=f5 remain in every source-prefix family. The first two source columns are exactly (0,6),(0,15),(9,15). The other bits are independent within this bounded local system.

For q3=9, p3 is3/12 and p4 is7+u/16+u. For q3=14, p3 is8/17 and p4 is2+u/11+u. The additional explicit carry identities are c2=f1,c3=f2,c4=f3,c5=f4, and f1<=f2.

## Completeness and limits

For every p1..p4 in0..18 and f5 in0..1, reverse recurrence determines f4..f1 uniquely. enumerate.js visits all19^4*2=260642 assignments. validate.js independently starts from all32 far-bit tuples and checks the original equations column by column. It also constructs every parameterized tuple and verifies every original equation.

These are finite local necessary conditions only. No physical common word, width/reflection lift, actual196 occurrence, incoming-G exclusion, native Lean result, old graph replay or orbit experiment is claimed. Root owns the forthcoming Lean scalar source; this packet contains only independent validation tooling and actual outputs.

## Reproduction

Save the payloads by their relative names and run:

```sh
node reproduce.cjs .
```

Actual calculations were executed in functions.exec V8. The reproduction wrapper is provided but was not separately executed here.
