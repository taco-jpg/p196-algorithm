# Moving-wall left high-carry mask

## The correction

The high carry uses the index convention

\[
B(c)=\left\lfloor\frac{P(c)+B(c+1)}{10}\right\rfloor.
\]

If the fixed source row ends at cut L and has sg consecutive 9s immediately
before that cut, its last preceding non9 is at j=L-sg-1. This coefficient
determines B(j) for either incoming Boolean carry. The source therefore
determines carries at c<=j, equivalently c<L-sg. It does not by itself
determine the next incoming carry B(j+1).

`encode_strip_dp` previously fixed the inclusive range c<=L-sg. The change
releases that one extra endpoint, leaving all existing transition equations,
boundary pruning, and row propagation intact. Those equations can recover
stronger phase-specific forcing when justified. The low-carry range through
A(L) is unchanged: A(L) leaves the known coefficients strictly before L.

## Lean statements and actual ordinary control

`Reset.lean` imports the existing `AbsorbingBand.div_absorb` theorem. It proves
agreement of two high-carry streams through a shared non9, then connects the
statement to the existing `MovingWall.NineWire.beAt` actual mirrored carry
definition. `actual_left_mask_range` assumes bounded symmetric coefficients,
matching fixed source entries, the reference carry recurrence, and a non9 at
L-sg-1; it concludes actual carry agreement for every c<L-sg. Its proof uses
only the standard axioms `propext` and `Quot.sound`.

`OrdinaryControl.lean` computes canonical decimal digits and ordinary
reverse-and-add steps for positive integers 8004009799 and 8004899799. Their
source pair prefixes are both `[17,9,7,13]`; their next pair prefixes are both
`[8,7,17,11]`; both normalization overflows are one. Both low carries at cut4
are one and both high carries at cut3 are one. Their high carries at cut4
are respectively zero and one. This endpoint uses no axioms.

This is a concrete failure of source-prefix port freezing even when the next
fixed prefix is supplied. It is a one-step control, not a closed moving-seam
counterexample. A separate full-cycle theorem could impose an additional
port condition; none is proved here.

## Regression command

From the repository root:

```sh
g++ -O2 -std=c++17 calculation/boundaries/moving-wall/carry-corridors/check_left_port.cpp -o /tmp/p196_left_port_control
/tmp/p196_left_port_control
python3 tools/verify.py --changed
```

The C++ fixture passes the first ordinary transition to the real encoder,
using the other completion's high-carry reference on the fixed prefix. It
does not enumerate boundary graphs or launch an external solver. The old
inclusive mask rejected the fixture in propagation. The corrected mask
retains it; all assignments of its two remaining Boolean auxiliaries are
checked directly.

## Scope of affected computations

The correction affects the non-rooted, fixed-left branch used by `comoving`,
`corridor`, and `twosided` modes. `rooted` mode initializes its root carries in
a separate branch and is unchanged. Existing Lean-certified positive witnesses
are also unchanged. Independently proved boundary-SCC and wire no-go theorems
retain their own statements; this correction does not invalidate them.

Old solver negatives using the extra fixed port establish, at most, the
encoded additional-port subclass. They should not be cited as exclusions of
all physical seams without an independent coverage proof or a corrected run.
This patch does not prove full equivalence of the C++ encoder to ordinary
orbits, certify a historical solver UNSAT, or produce a decimal Lychrel
witness. Its result is the justified carry range, the ordinary countercontrol,
and the corresponding implementation correction.
