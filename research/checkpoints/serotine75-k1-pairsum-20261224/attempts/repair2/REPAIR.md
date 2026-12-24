# Exact PairSum compiler repair

Original source edb22cccaaa82fa638b4a15a3a58c889af10758367f08f2f7b9e0935597a3275; actual run51659046443 logs retained above. Repair058e7e022d132e55f5f9dde63b8fc82e0d83679de20148ed5ca94b892feec479 renames only the unused dependent-if proof binders in pairSum and pairSumAcc to _ha (termination proofs still consume them), and makes the equation d+y-d=y explicit with omega in has_shift_iff. No statement, assumption, algorithm, endpoint, or linter setting is changed. This repair is not yet compiled.
