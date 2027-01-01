# Full raw spatial period growth barrier

An unconditional all-time structural exclusion for the original positive decimal reverse-add orbits, independent of temporal period, carry profile, or DFA.

For any p>0 and positive n, the entire symmetric raw column-sum word `pairs (digits 10 (orbit 10 n t))` cannot eventually satisfy fixed spatial period p. Even allowing the period to change every clock within an arbitrary fixed bound B is impossible (use a common multiple of the allowed periods).

The local proof is at a genuine growth G from width L divisible by p, L>p. Symmetry and periodicity imply old raw columns 0,p−1,p all equal x, and true growth requires x≥9. The actual new head coefficient is 1+x%10. At the interior cut p, the new raw coefficient is
`(x+carryAt P p)%10 + (x+beAt P p)%10`.
For x>9 both carries are 1, so the interior value is twice the positive head value; for x=9 it belongs to {0,9,18}, whereas the head is10. Thus the successor has no spatial period p. Actual positive orbits have unbounded width, advancing by zero or one each step, so eventually cross a width multiple p after any prescribed start.

Lean theorem `Fusion196.FullPeriodicGrowthBarrier.no_eventual_period` and stronger `no_eventual_bounded_period`. The source imports unchanged NineWireCore (exact af823627531cd044b79d26c44ab7074d20fc57dc in the original repository). It uses original base10 reverse-add arithmetic and canonical digits.

Independent strict Lean4.19.0 and official lean4checker PASS3, standard axioms. Scope **full** raw word only: periodic interior with nonperiodic caps is not excluded, and neither a Lychrel witness nor a nonexistence theorem follows.
