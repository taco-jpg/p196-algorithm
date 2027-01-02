# Folded finite feasibility diagnostic (not a Lean exclusion)

Exact generator: p53-folded-sat.py in this checkpoint. It calls the locally installed standard Z3 C API through libz3.so.4, version 4.13.3.0, without installing packages. One QF_BV solve with timeout 120000 ms was run.

Observed result:
```
folded variables 714 binary carries 1380 SMT length 480171
status: unsat
```

This is **external solver output only**, not a checked UNSAT certificate and not a theorem of Lean. In particular it is not a proof that no ScalarWitness exists, not an exclusion of broader P53 constructions, and not a proof about Lychrel existence. No satisfying candidate was found.

The generator eliminates the arbitrary initial digit split: each p_t,i is the actual mirrored sum of two scalar V_t digits, in 0..18, with the true center doubled when the precision is odd. At every original scalar clock, a Boolean carry is forced by the exact decimal threshold; flip clocks use 8 at units and 9 elsewhere, nonflip clocks use 9 throughout. Resulting digits are constrained 0..9 and are paired across the true next physical precision (one newly padded high zero on a growth of the cap precision). The terminal equation is the same-next fold: three outer pairs of 9 followed by the original folded pair sums. A satisfying model would be reconstructed as an ordinary decimal scalar and independently replayed by literal integer reversal, then submitted to the separately kernel-verified conditional QuadraticCoalescent module.

The earlier MILP timeouts and this diagnostic do not close any general proof direction. No further solver runtime or palette/period expansion was performed for this fixed case.
